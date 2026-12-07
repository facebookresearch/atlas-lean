/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights

@[expose] public section

/-! # Shapley's counterexample: discrete fictitious play need not approach equilibrium

L. S. Shapley, *Some Topics in Two-Person Games*, Advances in Game Theory, Annals of Mathematics
Studies 52 (1964), 1–28. In the Introduction Shapley gives the outcome matrix
`A C B / B A C / C B A`, with player I ranking the outcomes `A > B > C` and player II ranking
them `B > A > C`, and states that fictitious play, "rather than converging to the unique
equilibrium point (at which all probabilities are equal)", oscillates around it "keeping a finite
distance away". §5.2 proves non-convergence for the order-equivalent class of such games, for
simultaneous choices, first choice pair `11`, and any tie-breaking rule.

We take the order-preserving payoffs `A, B, C ↦ 2, 1, 0` (player I) and `B, A, C ↦ 2, 1, 0`
(player II). All results, the constants `1/6` and `1/18` included, are for this scoring: positive
affine rescalings preserve best responses, but an arbitrary order-preserving rescoring need not.
Rows and columns are numbered `0, 1, 2`, so Shapley's opening `11` is `(0, 0)`.
The game is not constant-sum (`not_constantSum`).

**The nonconvergent object** is the pair of *empirical marginal frequencies*
`(empirical r t, empirical c t) ∈ ℝ³ × ℝ³` of the first `t` rounds, not the sequence of pure
actions. The process (`IsFictitiousPlay`): round `0` is `(0, 0)`; at every round `t ≥ 1` each
player plays *some* pure best response to the opponent's counts over rounds `0, …, t - 1`; ties
are broken arbitrarily (any rule, possibly time-dependent). Maximizing the unnormalized
cumulative score is the same as best responding to the empirical frequency since `t > 0`.
`exists_isFictitiousPlay` shows that such paths exist.

## Main results

* `isBimatrixNash_iff`, `nashSet_eq`: the unique mixed Nash equilibrium (in the canonical
  `IsBimatrixNash` sense) is the uniform pair.
* `one_sixth_lt_dist`, `one_sixth_lt_infDist_nashSet`: along every fictitious-play path and at
  every time `t ≥ 1`, the empirical marginal pair is at sup-distance more than `1/6` from the
  Nash set. Shapley states only that play keeps "a finite distance away"; the constant `1/6` is
  derived here for this scoring. `not_tendsto_infDist_nashSet`: so the empirical marginals do not
  converge to the Nash set; the general-sum analogue of J. Robinson's zero-sum theorem
  (*An Iterative Method of Solving a Game*, Ann. of Math. (2) 54 (1951), 296–301) fails.
* `not_tendsto_empirical`: the empirical marginal pair has no limit at all (any limit of
  fictitious play is a Nash equilibrium, `complementary_of_tendsto_*`).
* `one_eighteenth_lt_dist_product`: the product of the empirical marginals stays more than
  `1/18` away from the equilibrium product law.
* `jointCount_eq_zero_of_outcome_eq_C`: the realized *joint* law never charges an
  outcome-`C` cell, while the equilibrium product law gives each such cell mass `1/9`.

## Proof

Not Shapley's run-length estimate but a discrete Lyapunov argument. After the forced opening (from
`t = 1` on; at `t = 0` all scores are zero), `cycleInvariant_bump_and_paySum_eq_three` shows by a
finite case analysis that the counts stay in the region `CycleInvariant` describing the six phases
`(0,0) → (0,2) → (2,2) → (2,1) → (1,1) → (1,0)` of Shapley's cycle, ties included, and that every
round realizes outcome `A` or `B`, whose payoffs sum to `3`. Hence the sum of the two players'
best cumulative scores grows by at least `3` per round
(`cycleInvariant_counts_and_bestScoreSum_ge`), so the normalized best payoffs sum to more than `3`;
near the uniform pair they sum to at most `2 + 6δ`.
-/

namespace MathlibExt.GameTheory.ShapleyFictitiousPlay

open Finset Filter Topology Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash bilinPayoff)

/-! ### The game -/

/-- Shapley's three outcomes. -/
inductive Outcome
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- Shapley's outcome matrix (Introduction): rows `A C B`, `B A C`, `C B A`. -/
def outcome : Fin 3 → Fin 3 → Outcome
  | 0, 0 => .A
  | 0, 1 => .C
  | 0, 2 => .B
  | 1, 0 => .B
  | 1, 1 => .A
  | 1, 2 => .C
  | 2, 0 => .C
  | 2, 1 => .B
  | 2, 2 => .A

/-- Player I ranks `A > B > C`. -/
def rowUtil : Outcome → ℕ
  | .A => 2
  | .B => 1
  | .C => 0

/-- Player II ranks `B > A > C`. -/
def colUtil : Outcome → ℕ
  | .A => 1
  | .B => 2
  | .C => 0

/-- Player I's payoff matrix. -/
def rowPay (i j : Fin 3) : ℕ := rowUtil (outcome i j)

/-- Player II's payoff matrix. -/
def colPay (i j : Fin 3) : ℕ := colUtil (outcome i j)

/-- Player I's payoff matrix over `ℝ`. -/
def rowPayR (i j : Fin 3) : ℝ := rowPay i j

/-- Player II's payoff matrix over `ℝ`. -/
def colPayR (i j : Fin 3) : ℝ := colPay i j

theorem rowUtil_order : rowUtil .C < rowUtil .B ∧ rowUtil .B < rowUtil .A := by decide

theorem colUtil_order : colUtil .C < colUtil .A ∧ colUtil .A < colUtil .B := by decide

/-- The game is not constant-sum: no `k` is the payoff sum of every cell. -/
theorem not_constantSum : ¬ ∃ k, ∀ i j, rowPay i j + colPay i j = k := by
  rintro ⟨k, hk⟩
  have h1 := hk 0 0
  have h2 := hk 0 1
  simp [rowPay, colPay, outcome, rowUtil, colUtil] at h1 h2
  omega

/-- A cell has outcome `C` exactly when its payoff sum is not `3`. -/
theorem outcome_ne_C_iff (i j : Fin 3) :
    outcome i j ≠ .C ↔ rowPay i j + colPay i j = 3 := by
  fin_cases i <;> fin_cases j <;> decide

/-! ### Cumulative scores and counts -/

/-- Player I's cumulative score of row `i` against column counts `Y`. -/
def rowScore (Y : Fin 3 → ℕ) (i : Fin 3) : ℕ := ∑ j, rowPay i j * Y j

/-- Player II's cumulative score of column `j` against row counts `X`. -/
def colScore (X : Fin 3 → ℕ) (j : Fin 3) : ℕ := ∑ i, X i * colPay i j

@[simp] theorem rowScore_zero (Y : Fin 3 → ℕ) : rowScore Y 0 = 2 * Y 0 + Y 2 := by
  simp [rowScore, Fin.sum_univ_three, rowPay, outcome, rowUtil]

@[simp] theorem rowScore_one (Y : Fin 3 → ℕ) : rowScore Y 1 = Y 0 + 2 * Y 1 := by
  simp [rowScore, Fin.sum_univ_three, rowPay, outcome, rowUtil]

@[simp] theorem rowScore_two (Y : Fin 3 → ℕ) : rowScore Y 2 = Y 1 + 2 * Y 2 := by
  simp [rowScore, Fin.sum_univ_three, rowPay, outcome, rowUtil]

@[simp] theorem colScore_zero (X : Fin 3 → ℕ) : colScore X 0 = X 0 + 2 * X 1 := by
  simp [colScore, Fin.sum_univ_three, colPay, outcome, colUtil]; ring

@[simp] theorem colScore_one (X : Fin 3 → ℕ) : colScore X 1 = X 1 + 2 * X 2 := by
  simp [colScore, Fin.sum_univ_three, colPay, outcome, colUtil]; ring

@[simp] theorem colScore_two (X : Fin 3 → ℕ) : colScore X 2 = 2 * X 0 + X 2 := by
  simp [colScore, Fin.sum_univ_three, colPay, outcome, colUtil]; ring

/-- Add one play of action `i` to the counts `X`. -/
def bump (X : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ := fun k => X k + if i = k then 1 else 0

theorem rowScore_bump (Y : Fin 3 → ℕ) (j k : Fin 3) :
    rowScore (bump Y j) k = rowScore Y k + rowPay k j := by
  simp [rowScore, bump, mul_add, Finset.sum_add_distrib]

theorem colScore_bump (X : Fin 3 → ℕ) (i k : Fin 3) :
    colScore (bump X i) k = colScore X k + colPay i k := by
  simp [colScore, bump, add_mul, Finset.sum_add_distrib]

/-- Number of rounds `s < t` at which the action sequence `a` played `i`. -/
def counts (a : ℕ → Fin 3) (t : ℕ) (i : Fin 3) : ℕ := ((range t).filter fun s => a s = i).card

@[simp] theorem counts_zero (a : ℕ → Fin 3) : counts a 0 = 0 := by
  funext i; simp [counts]

theorem counts_succ (a : ℕ → Fin 3) (t : ℕ) : counts a (t + 1) = bump (counts a t) (a t) := by
  funext i
  by_cases h : a t = i <;> simp [counts, bump, Finset.range_add_one, Finset.filter_insert, h]

theorem counts_sum (a : ℕ → Fin 3) (t : ℕ) : counts a t 0 + counts a t 1 + counts a t 2 = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [counts_succ]
    generalize a t = i
    fin_cases i <;> simp [bump] <;> omega

theorem counts_stable (a : ℕ → Fin 3) (i : Fin 3) (T : ℕ) (hne : ∀ t, T ≤ t → a t ≠ i) :
    ∀ t, T ≤ t → counts a t i = counts a T i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [counts_succ]; simp [bump, hne t ht, ih]

/-! ### Fictitious play -/

/-- **Simultaneous discrete fictitious play** in Shapley's game, with Shapley's opening `11`
(our `(0, 0)`) and arbitrary tie-breaking: at every round `t ≥ 1` each player plays some pure best
response to the opponent's counts over the rounds `0, …, t - 1`. -/
structure IsFictitiousPlay (r c : ℕ → Fin 3) : Prop where
  opening : r 0 = 0 ∧ c 0 = 0
  row_best : ∀ t, 0 < t → ∀ k, rowScore (counts c t) k ≤ rowScore (counts c t) (r t)
  col_best : ∀ t, 0 < t → ∀ k, colScore (counts r t) k ≤ colScore (counts r t) (c t)

/-- The six phases of Shapley's cycle, in terms of the six cumulative scores. In each phase the
non-competing scores are strictly below the leader, and the one challenger may tie. -/
def PhaseInvariant (H0 H1 H2 K0 K1 K2 : ℕ) : Prop :=
  (H1 < H0 ∧ H2 < H0 ∧ K1 < K0 ∧ K2 ≤ K0) ∨
  (H1 < H0 ∧ H2 ≤ H0 ∧ K0 < K2 ∧ K1 < K2) ∨
  (H0 < H2 ∧ H1 < H2 ∧ K0 < K2 ∧ K1 ≤ K2) ∨
  (H0 < H2 ∧ H1 ≤ H2 ∧ K0 < K1 ∧ K2 < K1) ∨
  (H0 < H1 ∧ H2 < H1 ∧ K2 < K1 ∧ K0 ≤ K1) ∨
  (H2 < H1 ∧ H0 ≤ H1 ∧ K2 < K0 ∧ K1 < K0)

/-- The phase invariant for row counts `X` and column counts `Y`. -/
def CycleInvariant (X Y : Fin 3 → ℕ) : Prop :=
  PhaseInvariant (rowScore Y 0) (rowScore Y 1) (rowScore Y 2)
    (colScore X 0) (colScore X 1) (colScore X 2)

/-- If row counts `X` and column counts `Y` satisfy the phase invariant, `i` is a pure best response
of player I to `Y` and `j` one of player II to `X`, then the counts after the round `(i, j)` satisfy
it too, and `(i, j)` has outcome `A` or `B` (payoff sum `3`). -/
theorem cycleInvariant_bump_and_paySum_eq_three {X Y : Fin 3 → ℕ} {i j : Fin 3}
    (h : CycleInvariant X Y)
    (hi : ∀ k, rowScore Y k ≤ rowScore Y i) (hj : ∀ k, colScore X k ≤ colScore X j) :
    CycleInvariant (bump X i) (bump Y j) ∧ rowPay i j + colPay i j = 3 := by
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have g0 := hj 0
  have g1 := hj 1
  have g2 := hj 2
  simp only [CycleInvariant, PhaseInvariant, rowScore_zero, rowScore_one, rowScore_two,
    colScore_zero, colScore_one, colScore_two] at h h0 h1 h2 g0 g1 g2 ⊢
  fin_cases i <;> fin_cases j <;>
    simp [bump, rowPay, colPay, outcome, rowUtil, colUtil] at h0 h1 h2 g0 g1 g2 ⊢ <;> omega

/-- **Lyapunov bound.** Along every fictitious-play path `r, c` and at every time `t ≥ 1`, the
counts of rounds `0, …, t - 1` satisfy the phase invariant, and the two players' best cumulative
scores (those of the actions `r t` and `c t`) sum to at least `3 t + 1`. -/
theorem cycleInvariant_counts_and_bestScoreSum_ge {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) :
    ∀ t, 1 ≤ t → CycleInvariant (counts r t) (counts c t) ∧
      3 * t + 1 ≤ rowScore (counts c t) (r t) + colScore (counts r t) (c t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have e1 : counts r 1 = bump 0 0 := by rw [counts_succ, counts_zero, h.opening.1]
    have e2 : counts c 1 = bump 0 0 := by rw [counts_succ, counts_zero, h.opening.2]
    have hr := h.row_best 1 one_pos 0
    have hc := h.col_best 1 one_pos 2
    rw [e1, e2] at *
    refine ⟨?_, ?_⟩
    · simp [CycleInvariant, PhaseInvariant, bump]
    · simp [bump] at hr hc
      omega
  | succ t ht ih =>
    obtain ⟨hinv, hly⟩ := ih
    obtain ⟨hinv', hpay⟩ :=
      cycleInvariant_bump_and_paySum_eq_three hinv (h.row_best t ht) (h.col_best t ht)
    have hr := h.row_best (t + 1) (Nat.succ_pos t) (r t)
    have hc := h.col_best (t + 1) (Nat.succ_pos t) (c t)
    simp only [counts_succ] at hr hc ⊢
    refine ⟨hinv', ?_⟩
    simp only [rowScore_bump, colScore_bump] at hr hc ⊢
    omega

/-- Along every fictitious-play path, every round `t` realizes outcome `A` or `B`. -/
theorem pay_sum_eq_three {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) (t : ℕ) :
    rowPay (r t) (c t) + colPay (r t) (c t) = 3 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [h.opening.1, h.opening.2]; decide
  · exact (cycleInvariant_bump_and_paySum_eq_three
      (cycleInvariant_counts_and_bestScoreSum_ge h t ht).1 (h.row_best t ht) (h.col_best t ht)).2

/-- Along every fictitious-play path, no round realizes outcome `C`. -/
theorem outcome_ne_C {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) (t : ℕ) :
    outcome (r t) (c t) ≠ .C :=
  (outcome_ne_C_iff _ _).2 (pay_sum_eq_three h t)

/-! ### Existence of fictitious-play paths -/

/-- A tie-breaking rule for player I: the least maximizing row. -/
def rowSel (Y : Fin 3 → ℕ) : Fin 3 :=
  if rowScore Y 1 ≤ rowScore Y 0 ∧ rowScore Y 2 ≤ rowScore Y 0 then 0
  else if rowScore Y 2 ≤ rowScore Y 1 then 1 else 2

/-- A tie-breaking rule for player II: the least maximizing column. -/
def colSel (X : Fin 3 → ℕ) : Fin 3 :=
  if colScore X 1 ≤ colScore X 0 ∧ colScore X 2 ≤ colScore X 0 then 0
  else if colScore X 2 ≤ colScore X 1 then 1 else 2

theorem rowSel_best (Y : Fin 3 → ℕ) (k : Fin 3) : rowScore Y k ≤ rowScore Y (rowSel Y) := by
  unfold rowSel
  fin_cases k <;> split_ifs <;> simp_all <;> omega

theorem colSel_best (X : Fin 3 → ℕ) (k : Fin 3) : colScore X k ≤ colScore X (colSel X) := by
  unfold colSel
  fin_cases k <;> split_ifs <;> simp_all <;> omega

/-- The play at round `t` in state `s` (Shapley's opening at `t = 0`). -/
def fpPlay (t : ℕ) (s : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Fin 3 × Fin 3 :=
  if t = 0 then (0, 0) else (rowSel s.2, colSel s.1)

/-- Row and column counts before round `t` under the least-index tie-breaking rule. -/
def fpState : ℕ → (Fin 3 → ℕ) × (Fin 3 → ℕ)
  | 0 => (0, 0)
  | t + 1 => (bump (fpState t).1 (fpPlay t (fpState t)).1,
      bump (fpState t).2 (fpPlay t (fpState t)).2)

/-- Player I's actions under the least-index tie-breaking rule. -/
def fpRow (t : ℕ) : Fin 3 := (fpPlay t (fpState t)).1

/-- Player II's actions under the least-index tie-breaking rule. -/
def fpCol (t : ℕ) : Fin 3 := (fpPlay t (fpState t)).2

theorem counts_fp (t : ℕ) : counts fpRow t = (fpState t).1 ∧ counts fpCol t = (fpState t).2 := by
  induction t with
  | zero => simp [fpState]
  | succ t ih => rw [counts_succ, counts_succ, ih.1, ih.2]; simp [fpState, fpRow, fpCol]

theorem isFictitiousPlay_fp : IsFictitiousPlay fpRow fpCol where
  opening := by simp [fpRow, fpCol, fpPlay]
  row_best t ht k := by
    rw [(counts_fp t).2]
    simpa [fpRow, fpPlay, Nat.pos_iff_ne_zero.1 ht] using rowSel_best (fpState t).2 k
  col_best t ht k := by
    rw [(counts_fp t).1]
    simpa [fpCol, fpPlay, Nat.pos_iff_ne_zero.1 ht] using colSel_best (fpState t).1 k

theorem exists_isFictitiousPlay : ∃ r c : ℕ → Fin 3, IsFictitiousPlay r c :=
  ⟨fpRow, fpCol, isFictitiousPlay_fp⟩

/-! ### Empirical frequencies stay away from the uniform pair -/

/-- Empirical frequency of action `i` over rounds `0, …, t - 1`. For `t ≥ 1` this is a probability
vector (`empirical_sum`); at `t = 0` there is no history and Lean's `x / 0 = 0` makes it the zero
vector, which is not a law. -/
noncomputable def empirical (a : ℕ → Fin 3) (t : ℕ) (i : Fin 3) : ℝ := (counts a t i : ℝ) / t

/-- The uniform mixed strategy. -/
noncomputable def uniform : Fin 3 → ℝ := fun _ => 1 / 3

private theorem rowScore_le (Y : Fin 3 → ℕ) (m : ℕ) (h : ∀ j, 2 * Y j ≤ m) (i : Fin 3) :
    2 * rowScore Y i ≤ 3 * m := by
  have := h 0; have := h 1; have := h 2
  fin_cases i <;> simp <;> omega

private theorem colScore_le (X : Fin 3 → ℕ) (m : ℕ) (h : ∀ j, 2 * X j ≤ m) (i : Fin 3) :
    2 * colScore X i ≤ 3 * m := by
  have := h 0; have := h 1; have := h 2
  fin_cases i <;> simp <;> omega

theorem empirical_sum (a : ℕ → Fin 3) {t : ℕ} (ht : 1 ≤ t) :
    empirical a t 0 + empirical a t 1 + empirical a t 2 = 1 := by
  have htne : (t : ℝ) ≠ 0 := by positivity
  rw [empirical, empirical, empirical, ← add_div, ← add_div, div_eq_one_iff_eq htne]
  exact_mod_cast counts_sum a t

theorem empirical_nonneg (a : ℕ → Fin 3) (t : ℕ) (i : Fin 3) : 0 ≤ empirical a t i := by
  unfold empirical; positivity

/-- **Distance from the equilibrium.** Along every fictitious-play path, at every time `t ≥ 1`, the
pair of empirical marginal frequencies is at sup-distance more than `1/6` from the uniform pair. The
constant is derived here for this scoring (Shapley states only a finite distance). The bound is
strict because the best scores are `2` and `2` at `t = 1`, so their sum is at least `3 t + 1`
(`cycleInvariant_counts_and_bestScoreSum_ge`). -/
theorem one_sixth_lt_dist {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) {t : ℕ} (ht : 1 ≤ t) :
    1 / 6 < dist (empirical r t, empirical c t) (uniform, uniform) := by
  by_contra hle
  push Not at hle
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have bound : ∀ a : ℕ → Fin 3, dist (empirical a t) uniform ≤ 1 / 6 →
      ∀ i, 2 * counts a t i ≤ t := by
    intro a ha i
    have hi := (dist_le_pi_dist (empirical a t) uniform i).trans ha
    rw [Real.dist_eq, abs_le] at hi
    simp only [empirical, uniform] at hi
    have h2 : (counts a t i : ℝ) / t ≤ 1 / 2 := by linarith [hi.2]
    rw [div_le_iff₀ htpos] at h2
    exact_mod_cast (by linarith : (2 * (counts a t i : ℝ)) ≤ t)
  rw [Prod.dist_eq, max_le_iff] at hle
  have hR := rowScore_le _ t (bound c hle.2) (r t)
  have hC := colScore_le _ t (bound r hle.1) (c t)
  have hL := (cycleInvariant_counts_and_bestScoreSum_ge h t ht).2
  omega

/-! ### The Nash equilibria -/

/-- Player I's expected payoff of row `i` against the mixed strategy `y`. -/
def rowVal (y : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ j, rowPayR i j * y j

/-- Player II's expected payoff of column `j` against the mixed strategy `x`. -/
def colVal (x : Fin 3 → ℝ) (j : Fin 3) : ℝ := ∑ i, x i * colPayR i j

@[simp] theorem rowVal_zero (y : Fin 3 → ℝ) : rowVal y 0 = 2 * y 0 + y 2 := by
  simp [rowVal, rowPayR, Fin.sum_univ_three, rowPay, outcome, rowUtil]

@[simp] theorem rowVal_one (y : Fin 3 → ℝ) : rowVal y 1 = y 0 + 2 * y 1 := by
  simp [rowVal, rowPayR, Fin.sum_univ_three, rowPay, outcome, rowUtil]

@[simp] theorem rowVal_two (y : Fin 3 → ℝ) : rowVal y 2 = y 1 + 2 * y 2 := by
  simp [rowVal, rowPayR, Fin.sum_univ_three, rowPay, outcome, rowUtil]

@[simp] theorem colVal_zero (x : Fin 3 → ℝ) : colVal x 0 = x 0 + 2 * x 1 := by
  simp [colVal, colPayR, Fin.sum_univ_three, colPay, outcome, colUtil]; ring

@[simp] theorem colVal_one (x : Fin 3 → ℝ) : colVal x 1 = x 1 + 2 * x 2 := by
  simp [colVal, colPayR, Fin.sum_univ_three, colPay, outcome, colUtil]; ring

@[simp] theorem colVal_two (x : Fin 3 → ℝ) : colVal x 2 = 2 * x 0 + x 2 := by
  simp [colVal, colPayR, Fin.sum_univ_three, colPay, outcome, colUtil]; ring

/-- The only pair of mixed strategies in which each player uses only pure best responses
is the uniform pair. -/
theorem uniform_of_complementary {x y : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxs : x 0 + x 1 + x 2 = 1) (hy : ∀ j, 0 ≤ y j) (hys : y 0 + y 1 + y 2 = 1)
    (hrow : ∀ i, x i = 0 ∨ ∀ m, rowVal y m ≤ rowVal y i)
    (hcol : ∀ j, y j = 0 ∨ ∀ m, colVal x m ≤ colVal x j) :
    x = uniform ∧ y = uniform := by
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hy0 := hy 0
  have hy1 := hy 1
  have hy2 := hy 2
  have R : ∀ i, x i = 0 ∨ (rowVal y 0 ≤ rowVal y i ∧ rowVal y 1 ≤ rowVal y i ∧
      rowVal y 2 ≤ rowVal y i) := fun i => (hrow i).imp_right fun h => ⟨h 0, h 1, h 2⟩
  have C : ∀ j, y j = 0 ∨ (colVal x 0 ≤ colVal x j ∧ colVal x 1 ≤ colVal x j ∧
      colVal x 2 ≤ colVal x j) := fun j => (hcol j).imp_right fun h => ⟨h 0, h 1, h 2⟩
  have R0 := R 0
  have R1 := R 1
  have R2 := R 2
  have C0 := C 0
  have C1 := C 1
  have C2 := C 2
  simp only [rowVal_zero, rowVal_one, rowVal_two, colVal_zero, colVal_one, colVal_two]
    at R0 R1 R2 C0 C1 C2
  suffices H : x 0 = 1 / 3 ∧ x 1 = 1 / 3 ∧ x 2 = 1 / 3 ∧ y 0 = 1 / 3 ∧ y 1 = 1 / 3 ∧
      y 2 = 1 / 3 by
    obtain ⟨a0, a1, a2, b0, b1, b2⟩ := H
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · fin_cases i <;> simp [uniform, a0, a1, a2]
    · fin_cases j <;> simp [uniform, b0, b1, b2]
  rcases R0 with r0 | ⟨r00, r01, r02⟩ <;> rcases R1 with r1 | ⟨r10, r11, r12⟩ <;>
    rcases R2 with r2 | ⟨r20, r21, r22⟩ <;> rcases C0 with c0 | ⟨c00, c01, c02⟩ <;>
    rcases C1 with c1 | ⟨c10, c11, c12⟩ <;> rcases C2 with c2 | ⟨c20, c21, c22⟩ <;>
    first
    | (exfalso; linarith)
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)

/-- If every pure strategy is weakly below the average payoff `v = ∑ xᵢ Vᵢ`, then each used
strategy is a best response. -/
theorem complementary_of_le {x V : Fin 3 → ℝ} {v : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hs : x 0 + x 1 + x 2 = 1) (hv : v = x 0 * V 0 + x 1 * V 1 + x 2 * V 2)
    (hle : ∀ m, V m ≤ v) : ∀ i, x i = 0 ∨ ∀ m, V m ≤ V i := by
  have t0 := mul_nonneg (hx 0) (sub_nonneg.2 (hle 0))
  have t1 := mul_nonneg (hx 1) (sub_nonneg.2 (hle 1))
  have t2 := mul_nonneg (hx 2) (sub_nonneg.2 (hle 2))
  have hsum : x 0 * (v - V 0) + x 1 * (v - V 1) + x 2 * (v - V 2) = 0 := by
    linear_combination v * hs + hv
  have e0 : x 0 * (v - V 0) = 0 := by linarith
  have e1 : x 1 * (v - V 1) = 0 := by linarith
  have e2 : x 2 * (v - V 2) = 0 := by linarith
  have key : ∀ i, x i * (v - V i) = 0 := by
    intro i; fin_cases i
    exacts [e0, e1, e2]
  intro i
  rcases mul_eq_zero.1 (key i) with h | h
  · exact Or.inl h
  · exact Or.inr fun m => by linarith [hle m]

theorem bilinPayoff_row (x y : StdSimplex ℝ (Fin 3)) :
    bilinPayoff rowPayR x y = x.weights 0 * rowVal (⇑y.weights) 0 +
      x.weights 1 * rowVal (⇑y.weights) 1 + x.weights 2 * rowVal (⇑y.weights) 2 := by
  simp only [bilinPayoff, rowVal, Fin.sum_univ_three]; ring

theorem bilinPayoff_col (x y : StdSimplex ℝ (Fin 3)) :
    bilinPayoff colPayR x y = y.weights 0 * colVal (⇑x.weights) 0 +
      y.weights 1 * colVal (⇑x.weights) 1 + y.weights 2 * colVal (⇑x.weights) 2 := by
  simp only [bilinPayoff, colVal, Fin.sum_univ_three]; ring

theorem bilinPayoff_single_row (i : Fin 3) (y : StdSimplex ℝ (Fin 3)) :
    bilinPayoff rowPayR (StdSimplex.single i) y = rowVal (⇑y.weights) i := by
  rw [bilinPayoff_row]
  fin_cases i <;> simp

theorem bilinPayoff_single_col (x : StdSimplex ℝ (Fin 3)) (j : Fin 3) :
    bilinPayoff colPayR x (StdSimplex.single j) = colVal (⇑x.weights) j := by
  rw [bilinPayoff_col]
  fin_cases j <;> simp

private theorem sum_weights (x : StdSimplex ℝ (Fin 3)) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  have := x.total_of_fintype
  rwa [Fin.sum_univ_three] at this

/-- The uniform mixed strategy as a point of the canonical simplex. -/
noncomputable def uniformS : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights uniform (fun _ => by norm_num [uniform])
    (by norm_num [uniform, Fin.sum_univ_three])

@[simp] theorem uniformS_weights : ⇑uniformS.weights = uniform := by
  funext i; simp [uniformS]

/-- A mixed pair is a Nash equilibrium (`IsBimatrixNash`) of Shapley's game iff both weight vectors
are uniform. In particular the equilibrium is unique; Shapley (§5.2) observes that every
equilibrium of this class of games is completely mixed. -/
theorem isBimatrixNash_iff (x y : StdSimplex ℝ (Fin 3)) :
    IsBimatrixNash rowPayR colPayR x y ↔ ⇑x.weights = uniform ∧ ⇑y.weights = uniform := by
  constructor
  · rintro ⟨hr, hc⟩
    refine uniform_of_complementary (fun i => x.weights_nonneg i) (sum_weights x)
      (fun j => y.weights_nonneg j) (sum_weights y) ?_ ?_
    · exact complementary_of_le (fun i => x.weights_nonneg i) (sum_weights x)
        (bilinPayoff_row x y) fun m => by
          rw [← bilinPayoff_single_row]; exact hr _
    · exact complementary_of_le (fun i => y.weights_nonneg i) (sum_weights y)
        (bilinPayoff_col x y) fun m => by
          rw [← bilinPayoff_single_col]; exact hc _
  · rintro ⟨hx, hy⟩
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · rw [bilinPayoff_row, bilinPayoff_row, hy]
      have := sum_weights x'
      have := sum_weights x
      simp only [rowVal_zero, rowVal_one, rowVal_two, uniform]
      linarith
    · rw [bilinPayoff_col, bilinPayoff_col, hx]
      have := sum_weights y'
      have := sum_weights y
      simp only [colVal_zero, colVal_one, colVal_two, uniform]
      linarith

theorem isBimatrixNash_uniform : IsBimatrixNash rowPayR colPayR uniformS uniformS :=
  (isBimatrixNash_iff _ _).2 ⟨uniformS_weights, uniformS_weights⟩

/-- The Nash set, as pairs of weight vectors. -/
def nashSet : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | ∃ x y : StdSimplex ℝ (Fin 3), IsBimatrixNash rowPayR colPayR x y ∧
    p = (⇑x.weights, ⇑y.weights)}

theorem nashSet_eq : nashSet = {(uniform, uniform)} := by
  ext p
  simp only [nashSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨hx, hy⟩ := (isBimatrixNash_iff x y).1 hxy
    rw [hx, hy]
  · rintro rfl
    exact ⟨uniformS, uniformS, isBimatrixNash_uniform, by simp⟩

/-- **Distance from the Nash set.** Along every fictitious-play path the empirical marginal
pair stays at distance more than `1/6` from the Nash set at every time `t ≥ 1`. This is a
quantitative form, derived here for this scoring, of Shapley's statement that play keeps "a finite
distance away" from the equilibrium; the constant `1/6` is not Shapley's. -/
theorem one_sixth_lt_infDist_nashSet {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) {t : ℕ}
    (ht : 1 ≤ t) : 1 / 6 < Metric.infDist (empirical r t, empirical c t) nashSet := by
  rw [nashSet_eq, Metric.infDist_singleton]
  exact one_sixth_lt_dist h ht

/-- Along every fictitious-play path, the distance of the empirical marginal pair to the Nash set
does not tend to `0` as `t → ∞`. -/
theorem not_tendsto_infDist_nashSet {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) :
    ¬ Tendsto (fun t => Metric.infDist (empirical r t, empirical c t) nashSet) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 6) (by norm_num)
  have h1 := hN (max N 1) (le_max_left _ _)
  have h2 := one_sixth_lt_infDist_nashSet h (le_max_right N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
  linarith

/-! ### No limit at all -/

theorem rowVal_empirical (a : ℕ → Fin 3) (t : ℕ) (k : Fin 3) :
    rowVal (empirical a t) k = (rowScore (counts a t) k : ℝ) / t := by
  simp only [rowVal, rowScore, empirical, rowPayR, Nat.cast_sum, Nat.cast_mul, Finset.sum_div,
    mul_div_assoc]

theorem colVal_empirical (a : ℕ → Fin 3) (t : ℕ) (k : Fin 3) :
    colVal (empirical a t) k = (colScore (counts a t) k : ℝ) / t := by
  simp only [colVal, colScore, empirical, colPayR, Nat.cast_sum, Nat.cast_mul, Finset.sum_div,
    div_mul_eq_mul_div]

theorem empirical_tendsto_zero_of_stable (a : ℕ → Fin 3) (i : Fin 3) (T : ℕ)
    (hne : ∀ t, T ≤ t → a t ≠ i) : Tendsto (fun t => empirical a t i) atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat (counts a T i : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [empirical, counts_stable a i T hne t ht]

/-- Along a fictitious-play path whose two empirical marginals both converge as `t → ∞` (to `x` and
`y`; not convergence of the actions or along a subsequence), player I's limit strategy `x` only
uses pure best responses to player II's limit strategy `y`. -/
theorem complementary_of_tendsto_row {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c)
    {x y : Fin 3 → ℝ} (hx : ∀ i, Tendsto (fun t => empirical r t i) atTop (𝓝 (x i)))
    (hy : ∀ j, Tendsto (fun t => empirical c t j) atTop (𝓝 (y j))) :
    ∀ i, x i = 0 ∨ ∀ m, rowVal y m ≤ rowVal y i := by
  intro i
  by_cases hall : ∀ m, rowVal y m ≤ rowVal y i
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨m, hm⟩ := hall
  have hV : ∀ k, Tendsto (fun t => rowVal (empirical c t) k) atTop (𝓝 (rowVal y k)) := by
    intro k
    unfold rowVal
    exact tendsto_finsetSum _ fun j _ => (hy j).const_mul _
  have hd := (hV m).sub (hV i)
  have hev := (tendsto_order.1 hd).1 0 (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hne : ∀ t, max T 1 ≤ t → r t ≠ i := by
    intro t ht hrt
    have htT : T ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
    have h1 := hT t htT
    rw [rowVal_empirical, rowVal_empirical, ← sub_div] at h1
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
    have h2 : (rowScore (counts c t) i : ℝ) < rowScore (counts c t) m := by
      have := (div_pos_iff_of_pos_right htpos).1 h1
      linarith
    have h3 := h.row_best t ht1 m
    rw [hrt] at h3
    exact absurd h3 (by exact_mod_cast not_le.2 h2)
  exact tendsto_nhds_unique (hx i) (empirical_tendsto_zero_of_stable r i _ hne)

/-- Along a fictitious-play path whose two empirical marginals both converge as `t → ∞` (to `x` and
`y`; not convergence of the actions or along a subsequence), player II's limit strategy `y` only
uses pure best responses to player I's limit strategy `x`. -/
theorem complementary_of_tendsto_col {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c)
    {x y : Fin 3 → ℝ} (hx : ∀ i, Tendsto (fun t => empirical r t i) atTop (𝓝 (x i)))
    (hy : ∀ j, Tendsto (fun t => empirical c t j) atTop (𝓝 (y j))) :
    ∀ j, y j = 0 ∨ ∀ m, colVal x m ≤ colVal x j := by
  intro j
  by_cases hall : ∀ m, colVal x m ≤ colVal x j
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨m, hm⟩ := hall
  have hV : ∀ k, Tendsto (fun t => colVal (empirical r t) k) atTop (𝓝 (colVal x k)) := by
    intro k
    unfold colVal
    exact tendsto_finsetSum _ fun i _ => (hx i).mul_const _
  have hd := (hV m).sub (hV j)
  have hev := (tendsto_order.1 hd).1 0 (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hne : ∀ t, max T 1 ≤ t → c t ≠ j := by
    intro t ht hct
    have htT : T ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
    have h1 := hT t htT
    rw [colVal_empirical, colVal_empirical, ← sub_div] at h1
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
    have h2 : (colScore (counts r t) j : ℝ) < colScore (counts r t) m := by
      have := (div_pos_iff_of_pos_right htpos).1 h1
      linarith
    have h3 := h.col_best t ht1 m
    rw [hct] at h3
    exact absurd h3 (by exact_mod_cast not_le.2 h2)
  exact tendsto_nhds_unique (hy j) (empirical_tendsto_zero_of_stable c j _ hne)

/-- **No limit.** Along every fictitious-play path the pair of empirical marginal frequencies
does not converge to any point as `t → ∞`. -/
theorem not_tendsto_empirical {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c)
    (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ¬ Tendsto (fun t => (empirical r t, empirical c t)) atTop (𝓝 p) := by
  intro hp
  obtain ⟨x, y⟩ := p
  have hx : ∀ i, Tendsto (fun t => empirical r t i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.1 ((continuous_fst.tendsto (x, y)).comp hp)
  have hy : ∀ j, Tendsto (fun t => empirical c t j) atTop (𝓝 (y j)) :=
    tendsto_pi_nhds.1 ((continuous_snd.tendsto (x, y)).comp hp)
  have hsum : ∀ (a : ℕ → Fin 3) (z : Fin 3 → ℝ),
      (∀ i, Tendsto (fun t => empirical a t i) atTop (𝓝 (z i))) → z 0 + z 1 + z 2 = 1 := by
    intro a z hz
    have hlim := ((hz 0).add (hz 1)).add (hz 2)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (empirical_sum a ht).symm
  have hnn : ∀ (a : ℕ → Fin 3) (z : Fin 3 → ℝ),
      (∀ i, Tendsto (fun t => empirical a t i) atTop (𝓝 (z i))) → ∀ i, 0 ≤ z i :=
    fun a z hz i => ge_of_tendsto' (hz i) fun t => empirical_nonneg a t i
  obtain ⟨rfl, rfl⟩ := uniform_of_complementary (hnn r x hx) (hsum r x hx) (hnn c y hy)
    (hsum c y hy) (complementary_of_tendsto_row h hx hy) (complementary_of_tendsto_col h hx hy)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp (1 / 6) (by norm_num)
  have h1 := hN (max N 1) (le_max_left _ _)
  have h2 := one_sixth_lt_dist h (le_max_right N 1)
  linarith

/-! ### Product of marginals and joint law -/

/-- The product of the two empirical marginals: a law on profiles for `t ≥ 1`, the zero vector at
`t = 0`. -/
noncomputable def productEmpirical (r c : ℕ → Fin 3) (t : ℕ) (p : Fin 3 × Fin 3) : ℝ :=
  empirical r t p.1 * empirical c t p.2

/-- Along every fictitious-play path and at every time `t ≥ 1`, the product of the empirical
marginals stays more than `1/18` away (sup metric) from the equilibrium product law
`uniform ⊗ uniform` (mass `1/9` on each profile). The constant is derived here for this
scoring. -/
theorem one_eighteenth_lt_dist_product {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c) {t : ℕ}
    (ht : 1 ≤ t) : 1 / 18 < dist (productEmpirical r c t) (fun _ => 1 / 9) := by
  by_contra hle
  push Not at hle
  have cell : ∀ i j, |empirical r t i * empirical c t j - 1 / 9| ≤ 1 / 18 := fun i j => by
    have := (dist_le_pi_dist (productEmpirical r c t) (fun _ => (1 : ℝ) / 9) (i, j)).trans hle
    rwa [Real.dist_eq] at this
  have sx := empirical_sum r ht
  have sy := empirical_sum c ht
  have hrow : dist (empirical r t) uniform ≤ 1 / 6 := by
    refine (dist_pi_le_iff (by norm_num)).2 fun i => ?_
    rw [Real.dist_eq, uniform]
    have e : empirical r t i - 1 / 3 = (empirical r t i * empirical c t 0 - 1 / 9) +
        (empirical r t i * empirical c t 1 - 1 / 9) +
        (empirical r t i * empirical c t 2 - 1 / 9) := by
      linear_combination (-(empirical r t i)) * sy
    rw [e]
    have := cell i 0; have := cell i 1; have := cell i 2
    rw [abs_le] at *
    constructor <;> linarith
  have hcol : dist (empirical c t) uniform ≤ 1 / 6 := by
    refine (dist_pi_le_iff (by norm_num)).2 fun j => ?_
    rw [Real.dist_eq, uniform]
    have e : empirical c t j - 1 / 3 = (empirical r t 0 * empirical c t j - 1 / 9) +
        (empirical r t 1 * empirical c t j - 1 / 9) +
        (empirical r t 2 * empirical c t j - 1 / 9) := by
      linear_combination (-(empirical c t j)) * sx
    rw [e]
    have := cell 0 j; have := cell 1 j; have := cell 2 j
    rw [abs_le] at *
    constructor <;> linarith
  have := one_sixth_lt_dist h ht
  rw [Prod.dist_eq] at this
  have := max_le hrow hcol
  linarith

/-- Number of rounds `s < t` that realized the profile `(i, j)`; divided by `t ≥ 1` it is the
realized joint law. -/
def jointCount (r c : ℕ → Fin 3) (t : ℕ) (i j : Fin 3) : ℕ :=
  ((range t).filter fun s => r s = i ∧ c s = j).card

/-- Along every fictitious-play path, the count of rounds `s < t` realizing an outcome-`C` cell is
zero for every `t` (including `t = 0`); hence for `t ≥ 1` the empirical joint law assigns such a
cell zero mass. -/
theorem jointCount_eq_zero_of_outcome_eq_C {r c : ℕ → Fin 3} (h : IsFictitiousPlay r c)
    {i j : Fin 3} (hC : outcome i j = .C) (t : ℕ) : jointCount r c t i j = 0 := by
  rw [jointCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s - ⟨hi, hj⟩
  have := outcome_ne_C h s
  rw [hi, hj] at this
  exact this hC

/-- The equilibrium product law gives every profile, in particular each outcome-`C` cell,
mass `1/9`. -/
theorem uniform_mul_uniform (i j : Fin 3) : uniform i * uniform j = 1 / 9 := by
  norm_num [uniform]

end MathlibExt.GameTheory.ShapleyFictitiousPlay
