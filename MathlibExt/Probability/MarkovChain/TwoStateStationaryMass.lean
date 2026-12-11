/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The stationary mass of the second state of a two-state chain -/

@[expose] public section

open Filter Topology

namespace StochasticMatrix

/-- Let `P` be a stochastic matrix on `n+1` states, `i` one state, and `u` a probability vector.
If the `i`-th row of `P^t` tends coordinatewise to `u` as `t → ∞`, then `u P = u`. Neither
irreducibility nor positivity of every coordinate is required.

Sources: Derived here by taking the limit in `P^(t+1) = P^t P`; see Su, McAvoy, Wang and Nowak,
*Evolutionary dynamics with game transitions*, SI Appendix §3B,
https://doi.org/10.1073/pnas.1908936116. -/
theorem isStationary_of_tendsto_row {n : ℕ} (P : StochasticMatrix n) {i : Fin (n + 1)}
    {u : Distribution n} (h : ∀ j, Tendsto (fun t => P.matPow t i j) atTop (𝓝 (u.val j))) :
    P.IsStationary u := by
  intro j
  have hs := tendsto_finsetSum Finset.univ fun z _ => (h z).mul_const (P.prob z j)
  have hrow (t : ℕ) : (∑ z, P.matPow t i z * P.prob z j) = P.matPow (t + 1) i j := by
    simp only [matPow_eq_pow]
    calc
      _ = (P.toMatrix ^ t * P.toMatrix) i j := Matrix.mul_apply.symm
      _ = _ := by rw [pow_succ]
  simp only [hrow] at hs
  exact tendsto_nhds_unique hs ((h j).comp (tendsto_add_atTop_nat 1))

/-- If all rows of the powers of a two-state stochastic matrix `P` tend to the probability
vector `u`, then `P₀₁ + P₁₀ > 0` and `u₁ = P₀₁ / (P₀₁ + P₁₀)`. One of the two cross-transition
probabilities may vanish; a chain with two absorbing states cannot meet the common-limit condition.

Sources: Su, McAvoy, Wang and Nowak, *Evolutionary dynamics with game transitions*, Materials
and Methods, “Calculation of ξᵢ”, https://doi.org/10.1073/pnas.1908936116. -/
theorem second_mass_of_tendsto_rows (P : StochasticMatrix 1) {u : Distribution 1}
    (h : ∀ i j, Tendsto (fun t => P.matPow t i j) atTop (𝓝 (u.val j))) :
    0 < P.prob 0 1 + P.prob 1 0 ∧ u.val 1 = P.prob 0 1 / (P.prob 0 1 + P.prob 1 0) := by
  have hr₀ : P.prob 0 0 + P.prob 0 1 = 1 := (Fin.sum_univ_two (P.prob 0)).symm.trans (P.row_sum 0)
  have hr₁ : P.prob 1 0 + P.prob 1 1 = 1 := (Fin.sum_univ_two (P.prob 1)).symm.trans (P.row_sum 1)
  have hd : 0 < P.prob 0 1 + P.prob 1 0 := by
    by_contra! hn
    have hp : P.prob 0 1 = 0 := by linarith [P.nonneg 0 1, P.nonneg 1 0]
    have hq : P.prob 1 0 = 0 := by linarith [P.nonneg 0 1, P.nonneg 1 0]
    have hP : P.toMatrix = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.one_apply, hp, hq] at * <;> linarith
    have h₀ := h 0 1
    have h₁ := h 1 1
    simp only [matPow_eq_pow, hP, one_pow, Matrix.one_apply, Fin.zero_ne_one, if_false,
      if_true] at h₀ h₁
    have e₀ : u.val 1 = 0 := tendsto_nhds_unique h₀ tendsto_const_nhds
    have e₁ : u.val 1 = 1 := tendsto_nhds_unique h₁ tendsto_const_nhds
    linarith
  refine ⟨hd, (eq_div_iff hd.ne').2 ?_⟩
  have he : u.val 0 * P.prob 0 1 + u.val 1 * P.prob 1 1 = u.val 1 :=
    (Fin.sum_univ_two _).symm.trans (P.isStationary_of_tendsto_row (h 0) 1)
  have hu : u.val 0 + u.val 1 = 1 := (Fin.sum_univ_two u.val).symm.trans u.sum_one
  rw [show P.prob 1 1 = 1 - P.prob 1 0 by linarith] at he
  rw [show u.val 0 = 1 - u.val 1 by linarith] at he
  nlinarith only [he]

end StochasticMatrix
