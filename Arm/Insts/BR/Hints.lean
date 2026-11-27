/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Yan Peng
-/
-- NOP and BTI landing hints in the feature-absent projection

import Arm.Decode
import Arm.Insts.Common
import Arm.Insts.CosimM

----------------------------------------------------------------------

namespace BR

open BitVec

/-- Architectural BTI hint encodings: CRm=0100, op2=xx0. The low bit
separates the four target kinds from neighboring hint encodings. -/
def is_bti_hint (inst : Hints_cls) : Bool :=
  inst.CRm == 4#4 && (inst.op2 &&& 1#3) == 0#3

/-- Plain feature projection, matching the branch-register model: FEAT_BTI
is absent, so all four BTI landing hints decode to NOP. Arm's HINT decode
specifies this behavior before checking PSTATE.BTYPE compatibility:
https://support.arm.com/documentation/111108/2026-09/Base-Instructions/HINT--Hint-instruction-?lang=en
The projection has ordinary architectural fields; a feature-present guarded
execution also carries its branch-type and guarded-region state. -/
@[state_simp_rules]
def exec_hints (inst : Hints_cls) (s : ArmState) : ArmState :=
  if (inst.CRm = 0b0000#4 ∧ inst.op2 = 0b000#3) ∨ is_bti_hint inst = true then
    write_pc ((read_pc s) + 4#64) s
  else
    write_err (StateError.Unimplemented s!"Unsupported {inst} encountered!") s

/-- Preserve the entire input state apart from the architectural PC,
including pre-existing error, memory profiles and effect histories. -/
theorem exec_hints_bti (inst : Hints_cls) (s : ArmState) (hint : is_bti_hint inst = true) :
    exec_hints inst s = write_pc (read_pc s + 4#64) s := by
  simp only [exec_hints,hint,or_true,ite_true]

def Hints_cls.nop.rand : Cosim.CosimM (Option (BitVec 32)) := do
  let inst : Hints_cls :=
    { CRm := 0b0000#4,
      op2 := 0b000#3
    }
  pure (some (inst.toBitVec32))

/-- Generate random instructions of Hints_cls class. -/
def Hints_cls.rand : Cosim.CosimM (Option (BitVec 32)) :=
  Hints_cls.nop.rand

end BR
