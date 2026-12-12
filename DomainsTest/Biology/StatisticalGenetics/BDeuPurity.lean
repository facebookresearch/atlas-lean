/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BDeuPurity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for purity maximizing the BDeu local score

On two parent instantiations with totals `2` and `1` and two states, the pure
count array attains the pure-rows value, while the mixed array, impure in its
first row, scores strictly below it.

Sources: X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic
interactions from high-dimensional datasets: ameliorating the curse of
dimensionality", PLoS ONE 7 (2012), e46771,
`https://doi.org/10.1371/journal.pone.0046771`, Eq. (2) and Theorem 1,
a result of A. P. Singh and A. W. Moore (2005).
-/

namespace DomainsTest.Biology.BDeuPurity

open WantedExt.Biology.BDeuPurityWanted

/-- Row totals `M = (2, 1)` for the test instances. -/
private def testM : Fin 2 → ℕ := ![2, 1]

/-- A pure count array: row `0` holds `(2, 0)` and row `1` holds `(0, 1)`. -/
private def testPure : Fin 2 → Fin 2 → ℕ := ![![2, 0], ![0, 1]]

/-- A mixed count array: row `0` holds `(1, 1)` and row `1` holds `(0, 1)`. -/
private def testMixed : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![0, 1]]

/-- The pure array has the test row totals. -/
private theorem testPure_rows : ∀ j, ∑ k, testPure j k = testM j := by decide

/-- The mixed array has the test row totals. -/
private theorem testMixed_rows : ∀ j, ∑ k, testMixed j k = testM j := by decide

/-- Every row of the pure array is pure. -/
private theorem testPure_pure : ∀ j, IsPureRow testM testPure j := by
  simp only [IsPureRow]
  decide

/-- Row `0` of the mixed array is not pure. -/
private theorem testMixed_row0 : ¬ IsPureRow testM testMixed 0 := by
  simp only [IsPureRow]
  decide

/-- Row `1` of the mixed array is pure. -/
private theorem testMixed_row1 : IsPureRow testM testMixed 1 := by
  simp only [IsPureRow]
  decide

/-- The pure array scores at most the pure-rows value. -/
example : bdeuLocalScore (1 : ℝ) testM testPure ≤ bdeuPureScore 2 1 testM :=
  (bdeuLocalScore_max_iff_pure (by norm_num) (by norm_num) 1 (by norm_num)
    testM testPure testPure_rows).1

/-- The pure array attains the pure-rows value. -/
example : bdeuLocalScore (1 : ℝ) testM testPure = bdeuPureScore 2 1 testM :=
  (bdeuLocalScore_max_iff_pure (by norm_num) (by norm_num) 1 (by norm_num)
    testM testPure testPure_rows).2.mpr testPure_pure

/-- The mixed array scores strictly below the pure-rows value. -/
example : bdeuLocalScore (1 : ℝ) testM testMixed < bdeuPureScore 2 1 testM := by
  have h := bdeuLocalScore_max_iff_pure (by norm_num) (by norm_num) (1 : ℝ)
    (by norm_num) testM testMixed testMixed_rows
  have hne : bdeuLocalScore 1 testM testMixed ≠ bdeuPureScore 2 1 testM := by
    intro heq
    exact testMixed_row0 ((h.2.mp heq) 0)
  exact lt_of_le_of_ne h.1 hne

end DomainsTest.Biology.BDeuPurity
