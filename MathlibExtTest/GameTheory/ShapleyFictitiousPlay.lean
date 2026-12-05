/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyFictitiousPlay

open MathlibExt.GameTheory.ShapleyFictitiousPlay Filter Topology Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash)

/-! ## Computed prefix of the least-index fictitious-play path

Round `3` has a row tie (`rowScore = (4, 1, 4)`), broken to row `0`; the row switches to `2` at
round `4`, as in Shapley's cycle `(0,0) → (0,2) → (2,2) → …`. -/

example : (List.range 7).map (fun t => (fpRow t, fpCol t)) =
    [(0, 0), (0, 2), (0, 2), (0, 2), (2, 2), (2, 2), (2, 2)] := by
  decide +kernel

example : (fpState 4).1 = ![4, 0, 0] ∧ (fpState 4).2 = ![1, 0, 3] := by
  decide +kernel

example : rowScore (fpState 3).2 0 = 4 ∧ rowScore (fpState 3).2 1 = 1 ∧
    rowScore (fpState 3).2 2 = 4 := by
  decide +kernel

/-- The empirical marginals at `t = 4`. -/
theorem empirical_fp_four :
    empirical fpRow 4 = ![1, 0, 0] ∧ empirical fpCol 4 = ![1 / 4, 0, 3 / 4] := by
  have h : (fpState 4).1 = ![4, 0, 0] ∧ (fpState 4).2 = ![1, 0, 3] := by decide +kernel
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;>
    fin_cases i <;> simp [empirical, (counts_fp 4).1, (counts_fp 4).2, h.1, h.2]

/-- Their sup-distance from the uniform pair is `|1 - 1/3| = 2/3`. -/
example : dist (empirical fpRow 4, empirical fpCol 4) (uniform, uniform) = 2 / 3 := by
  rw [empirical_fp_four.1, empirical_fp_four.2, Prod.dist_eq]
  have hr : dist (![1, 0, 0] : Fin 3 → ℝ) uniform = 2 / 3 := by
    refine le_antisymm ((dist_pi_le_iff (by norm_num)).2 fun i => ?_) ?_
    · fin_cases i <;> norm_num [uniform, Real.dist_eq, abs_of_nonneg, abs_of_nonpos]
    · have := dist_le_pi_dist (![1, 0, 0] : Fin 3 → ℝ) uniform 0
      norm_num [uniform, Real.dist_eq] at this
      linarith
  have hc : dist (![1 / 4, 0, 3 / 4] : Fin 3 → ℝ) uniform ≤ 2 / 3 := by
    refine (dist_pi_le_iff (by norm_num)).2 fun i => ?_
    fin_cases i <;> norm_num [uniform, Real.dist_eq, abs_le]
  rw [hr]
  exact max_eq_left hc

example : 1 / 18 < dist (productEmpirical fpRow fpCol 7) (fun _ => 1 / 9) :=
  one_eighteenth_lt_dist_product isFictitiousPlay_fp (by norm_num)

/-- At the round-3 tie, the other maximizing row `2` also keeps the phase invariant. -/
example : CycleInvariant (bump (fpState 3).1 2) (bump (fpState 3).2 2) := by
  unfold CycleInvariant PhaseInvariant
  decide +kernel

/-- After the opening the product of the marginals is the point mass at `(0, 0)`. -/
example :
    productEmpirical fpRow fpCol 1 (0, 0) = 1 ∧ productEmpirical fpRow fpCol 1 (0, 1) = 0 := by
  have h : (fpState 1).1 = ![1, 0, 0] ∧ (fpState 1).2 = ![1, 0, 0] := by decide +kernel
  simp [productEmpirical, empirical, (counts_fp 1).1, (counts_fp 1).2, h.1, h.2]

example : ¬ ∃ k, ∀ i j, rowPay i j + colPay i j = k := not_constantSum

/-! ## The theorems on the concrete path -/

example : 1 / 6 < dist (empirical fpRow 1000, empirical fpCol 1000) (uniform, uniform) :=
  one_sixth_lt_dist isFictitiousPlay_fp (by norm_num)

example : 1 / 6 < Metric.infDist (empirical fpRow 1, empirical fpCol 1) nashSet :=
  one_sixth_lt_infDist_nashSet isFictitiousPlay_fp le_rfl

example (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ¬ Tendsto (fun t => (empirical fpRow t, empirical fpCol t)) atTop (𝓝 p) :=
  not_tendsto_empirical isFictitiousPlay_fp p

example : jointCount fpRow fpCol 12345 0 1 = 0 :=
  jointCount_eq_zero_of_outcome_eq_C isFictitiousPlay_fp rfl _

/-- The theorems hold for every tie-breaking rule, not only the least-index one. -/
example (r c : ℕ → Fin 3) (h : IsFictitiousPlay r c) :
    ¬ Tendsto (fun t => Metric.infDist (empirical r t, empirical c t) nashSet) atTop (𝓝 0) :=
  not_tendsto_infDist_nashSet h

/-! ## Equilibrium checks and negative controls -/

example : nashSet = {(uniform, uniform)} := nashSet_eq

/-- The pure profile `(0, 0)`, the opening of fictitious play, is not an equilibrium. -/
example : ¬ IsBimatrixNash rowPayR colPayR (StdSimplex.single 0) (StdSimplex.single 0) := by
  rw [isBimatrixNash_iff]
  rintro ⟨h, -⟩
  have := congrFun h 0
  norm_num [uniform] at this

/-- Week-1 bridge: at the uniform pair each pure row earns `1`, so the normalized best payoffs sum
to `2`, while along fictitious play their sum exceeds `3`. -/
example (i : Fin 3) : rowVal uniform i = 1 ∧ colVal uniform i = 1 := by
  fin_cases i <;> norm_num [uniform]

example : 3 * 50 + 1 ≤
    rowScore (counts fpCol 50) (fpRow 50) + colScore (counts fpRow 50) (fpCol 50) :=
  (cycleInvariant_counts_and_bestScoreSum_ge isFictitiousPlay_fp 50 (by norm_num)).2

/-! ## Quiz: cycling actions with a stationary empirical limit

The alternating sequence `0, 1, 0, 1, …` has no limiting action, yet its empirical frequency of
`0` equals `1/2` at every positive even time and `(n + 1)/(2n + 1)` at time `2n + 1`, so it tends
to `1/2`. Cyclic actions alone do not show that the empirical
marginals fail to converge. -/

namespace ShapleyFictitiousPlayQuiz

/-- Alternate actions `0` and `1`. -/
def alt (t : ℕ) : Fin 3 := if t % 2 = 0 then 0 else 1

theorem counts_alt (n : ℕ) : counts alt (2 * n) 0 = n ∧ counts alt (2 * n) 1 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, counts_succ, counts_succ]
    have a0 : alt (2 * n) = 0 := by simp [alt]
    have a1 : alt (2 * n + 1) = 1 := by simp [alt, Nat.add_mod]
    rw [a1, a0]
    simp [bump, ih.1, ih.2]

theorem counts_alt_odd (n : ℕ) : counts alt (2 * n + 1) 0 = n + 1 := by
  have a0 : alt (2 * n) = 0 := by simp [alt]
  rw [counts_succ, a0]
  simp [bump, (counts_alt n).1]

example (n : ℕ) : empirical alt (2 * n + 1) 0 = (n + 1) / (2 * n + 1) := by
  rw [empirical, counts_alt_odd]
  push_cast
  ring

example (n : ℕ) (hn : 1 ≤ n) : empirical alt (2 * n) 0 = 1 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [empirical, (counts_alt n).1]
  push_cast
  field_simp

example (n : ℕ) : alt (2 * n) ≠ alt (2 * n + 1) := by
  simp [alt, Nat.add_mod]

end ShapleyFictitiousPlayQuiz

/-! ## Axiom receipt -/

#print axioms isBimatrixNash_iff
#print axioms nashSet_eq
#print axioms one_sixth_lt_dist
#print axioms one_sixth_lt_infDist_nashSet
#print axioms not_tendsto_infDist_nashSet
#print axioms not_tendsto_empirical
#print axioms one_eighteenth_lt_dist_product
#print axioms jointCount_eq_zero_of_outcome_eq_C
#print axioms exists_isFictitiousPlay
#print axioms cycleInvariant_counts_and_bestScoreSum_ge
#print axioms cycleInvariant_bump_and_paySum_eq_three
