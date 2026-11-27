/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.Exec

/-! Actual BTI encodings distinguish all four targets and adjacent hints.
The general execution equalities retain arbitrary input state and wrapping PC. -/
namespace HintTest
open BR

example : decode_raw_inst (0xd503241f#32) = some (.BR (.Hints {CRm := 4,op2 := 0})) ∧
    decode_raw_inst (0xd503245f#32) = some (.BR (.Hints {CRm := 4,op2 := 2})) ∧
    decode_raw_inst (0xd503249f#32) = some (.BR (.Hints {CRm := 4,op2 := 4})) ∧
    decode_raw_inst (0xd50324df#32) = some (.BR (.Hints {CRm := 4,op2 := 6})) := by decide +kernel

example (s : ArmState) :
    exec_hints {CRm := 4,op2 := 0} s = write_pc (read_pc s+4#64) s ∧
    exec_hints {CRm := 4,op2 := 2} s = write_pc (read_pc s+4#64) s ∧
    exec_hints {CRm := 4,op2 := 4} s = write_pc (read_pc s+4#64) s ∧
    exec_hints {CRm := 4,op2 := 6} s = write_pc (read_pc s+4#64) s := by
  exact ⟨exec_hints_bti _ s (by decide +kernel),exec_hints_bti _ s (by decide +kernel),
    exec_hints_bti _ s (by decide +kernel),exec_hints_bti _ s (by decide +kernel)⟩

example (s : ArmState) : exec_hints {CRm := 0,op2 := 0} s = write_pc (read_pc s+4#64) s := by
  simp +decide [exec_hints]

-- These adjacent encodings keep their genuine error result and original PC.
example (s : ArmState) (odd : BitVec 3) (low : (odd &&& 1#3) = 1#3) :
    exec_hints {CRm := 4,op2 := odd} s =
      write_err (.Unimplemented s!"Unsupported {({CRm := 4,op2 := odd} : Hints_cls)} encountered!") s := by
  simp +decide [exec_hints,is_bti_hint,low]

end HintTest
