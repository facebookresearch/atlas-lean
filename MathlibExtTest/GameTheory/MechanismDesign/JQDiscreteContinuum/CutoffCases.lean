/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.CutoffCases
import Mathlib.Tactic.NormNum

/-! # Tests for the outer SUBROUTINE loop, state sequences, and cutoff cases

Checks concrete algebraic updates (`nextLam_of_pos`, `nextUU_of_pos`) and verifies standard axioms
across `OuterLoop`, `Sequence`, `SequenceTop`, `PrepAdapter`, and `CutoffCases`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.CutoffCases

open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

private theorem nextUU_updates_positive :
    nextUU (fun _ => (2 : ℝ)) (fun _ => (1 : ℝ)) 5 0 = 5 :=
  nextUU_of_pos (by norm_num)

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.sharesOK_exists
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.sharesOKT_exists
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.nextLam_of_pos
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.nextUU_of_pos

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.CutoffCases
