/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQCompact.Curves
import Mathlib.Tactic.NormNum

/-! # Tests for compact parameter sets and lexicographic maximizers

Verifies `isClosed_setOf_concaveOn`, `isClosed_setOf_forall_nonneg`, `exists_lexMax`,
and standard axioms on all six public theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQCompact.Curves

open Set
open MathlibExt.GameTheory.MechanismDesign.JQCompact

private theorem lexMax_unit_interval :
    ∃ x ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1, id y < id x ∨ id y = id x ∧ -y ≤ -x :=
  exists_lexMax (K := Icc (0 : ℝ) 1) isCompact_Icc ⟨(0 : ℝ), by norm_num, by norm_num⟩
    continuousOn_id continuousOn_neg

private theorem closed_nonneg_linear :
    IsClosed {x : ℝ | ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ x * (1 - q)} :=
  isClosed_setOf_forall_nonneg fun _ _ => continuous_id.mul continuous_const

private theorem closed_concave_linear :
    IsClosed {x : ℝ | ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun q => x * (1 - q))} :=
  isClosed_setOf_concaveOn fun _ _ => continuous_id.mul continuous_const

#print axioms MathlibExt.GameTheory.MechanismDesign.JQCompact.isCompact_inter_feasible
#print axioms MathlibExt.GameTheory.MechanismDesign.JQCompact.exists_isGreatest_feasible
#print axioms MathlibExt.GameTheory.MechanismDesign.JQCompact.isClosed_setOf_concaveOn
#print axioms MathlibExt.GameTheory.MechanismDesign.JQCompact.isClosed_setOf_forall_nonneg
#print axioms MathlibExt.GameTheory.MechanismDesign.JQCompact.aemeasurable_of_continuousOn_Ioo
#print axioms MathlibExt.GameTheory.MechanismDesign.JQCompact.exists_lexMax

end MathlibExtTest.GameTheory.MechanismDesign.JQCompact.Curves
