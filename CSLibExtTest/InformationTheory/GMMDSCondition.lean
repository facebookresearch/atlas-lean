/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationTheory.GMMDSCondition

/-!
# Tests of the zero-pattern criterion

The admissible two-row, three-column pattern gives a generic code of dimension two
and distance two. A row with two prescribed zeros prevents an MDS generator.
-/

namespace CSLibExtTest.InformationTheory.GMMDSCondition

open Cslib.CodingTheory.GMMDS

private def admissiblePattern : Fin 2 → Finset (Fin 3) := ![{1}, {0}]

example : IsMDSGenerator (genericMatrix ℚ admissiblePattern) := by
  apply (zero_pattern_criterion ℚ (by decide) (by decide) admissiblePattern).2
  unfold IsAdmissible admissiblePattern
  decide

example (G : Matrix (Fin 2) (Fin 3) ℚ) (hzero : G 0 0 = 0 ∧ G 0 1 = 0) :
    ¬IsMDSGenerator G := by
  intro hG
  let Z : Fin 2 → Finset (Fin 3) := ![{0, 1}, ∅]
  have hz : ∀ i, ∀ j ∈ Z i, G i j = 0 := by
    intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [Z]
  have ha := (zero_pattern_criterion ℚ (by decide) (by decide) Z).1 G hz hG
  have hbound := ha {0} (by simp)
  have hcard : (Finset.univ.filter fun j : Fin 3 ↦ j = 0 ∨ j = 1).card = 2 := by
    decide
  simp [Z, hcard] at hbound

end CSLibExtTest.InformationTheory.GMMDSCondition
