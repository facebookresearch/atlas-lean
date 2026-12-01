/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Marginals of the memory-one outcome matrix

For simultaneous play in outcome order `CC, CD, DC, DD`, the Press–Dyson matrix is
row-stochastic when both memory-one vectors have entries in `[0, 1]`. Summing the
columns in which a player cooperates gives that player's one-step marginal.

## References

* William H. Press and Freeman J. Dyson, "Iterated Prisoner's Dilemma contains strategies that
  dominate any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012), 10409–10413,
  equation (1). https://doi.org/10.1073/pnas.1206569109
-/

public section

namespace Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

open Matrix WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/-- **The memory-one outcome matrix is row-stochastic.** If every entry of both real
memory-one strategy vectors `p` and `q` lies in `[0, 1]`, then `markovMatrix p q` has
nonnegative entries and each of its four rows sums to `1`. -/
theorem markovMatrix_mem_rowStochastic_of_mem_Icc {p q : Fin 4 → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    markovMatrix p q ∈ rowStochastic ℝ (Fin 4) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro i j
    have hy : yView q i ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases i <;> simpa [yView] using hq _
    unfold markovMatrix
    simp only [of_apply]
    apply mul_nonneg
    · split
      · exact (hp i).1
      · exact sub_nonneg.mpr (hp i).2
    · split
      · exact hy.1
      · exact sub_nonneg.mpr hy.2
  · intro i
    norm_num [Fin.sum_univ_four, markovMatrix]
    ring

/-- **One-step cooperation marginals.** For real vectors `p`, `q` and row weights `v`, the
sum of columns `CC, CD` of `v ᵥ* markovMatrix p q` is `v ⬝ᵥ p`, and the sum of columns
`CC, DC` is `v ⬝ᵥ ![q 0, q 2, q 1, q 3]`, with player 2's vector reindexed to player 1's
outcome order. These identities do not require nonnegative or normalized weights. -/
theorem vecMul_markovMatrix_marginals (p q v : Fin 4 → ℝ) :
    (v ᵥ* markovMatrix p q) 0 + (v ᵥ* markovMatrix p q) 1 = v ⬝ᵥ p ∧
    (v ᵥ* markovMatrix p q) 0 + (v ᵥ* markovMatrix p q) 2 = v ⬝ᵥ ![q 0, q 2, q 1, q 3] := by
  constructor <;> norm_num [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView] <;> ring

end Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
