/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TruncatingLassoGranger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary and scale tests for the truncating lasso -/

@[expose] public section

namespace TruncatingGrangerTest

open TruncatingGranger

private def emptyState : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ => 0

private def panel : Panel 1 1 2 where
  sample_pos := by decide
  extra := 0
  data := fun time _ _ => if time.val = 2 then 200 else if time.val = 1 then 0 else 1

-- The most recent lag is unpenalized by truncation, even for the empty state.
example : lagFactor 0 (1 / 2) 100 emptyState 0 = 1 := by
  norm_num [lagFactor, SparsePredecessor]

-- The second lag is inflated. The most recent design is zero, but the oldest one is one.
private theorem sparseFactor : lagFactor 0 (1 / 2) 100 emptyState 1 = 100 := by
  norm_num [lagFactor, SparsePredecessor, edgeCount, emptyState]

-- Two edges into the second target suffice at equality, even though the first row is empty.
private def twoEdges : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ i _ => if i = 1 then 1 else 0

example : lagFactor 0 (1 / 2) 100 twoEdges 1 = 1 := by
  have hc (s : Fin 2) : edgeCount (twoEdges s) = 2 := by
    unfold edgeCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    norm_num [twoEdges]
  norm_num [lagFactor, SparsePredecessor, hc]

-- A finite truncation factor does not impose a hard zero: in this valid second-lag block,
-- the nonzero coefficient 150 has objective 17500, strictly below the null objective 40000.
example : blockObjective panel 0 1 (1 / 2) 100 (fun _ => 1) emptyState 1 (fun _ => 150) <
    blockObjective panel 0 1 (1 / 2) 100 (fun _ => 1) emptyState 1 (fun _ => 0) := by
  have hd : panel.data 0 0 0 = 1 := rfl
  norm_num [blockObjective, partialResponse, panel, Panel.response, Panel.design,
    Cslib.MachineLearning.LeastSquares.rss, emptyState, Matrix.mulVec, dotProduct,
    WeightedLasso.penalty, Fin.sum_univ_one, lagFactor, SparsePredecessor, edgeCount, Fin.last, hd]

-- Sign does not affect a pilot weight, and the weight never discounts a large coefficient.
example : adaptiveWeight (-(1 / 4)) = 4 ∧ adaptiveWeight 5 = 1 := by
  norm_num [adaptiveWeight]

private def shortPanel : Panel 1 1 1 where
  sample_pos := by decide
  extra := 0
  data := fun time _ _ => if time.val = 0 then 1 else 3

-- From zero, a one-lag sweep with y = 3, X = 1, λ = 2 reaches coefficient 2 and stays there.
example : IsEstimate shortPanel 2 (1 / 2) 7 (fun _ _ _ => 1) (fun _ _ _ => 0)
    (fun _ _ _ => 2) := by
  let run : ℕ → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k _ _ _ => if k = 0 then 0 else 2
  have sweeps (k : ℕ) : IsSweep shortPanel 2 (1 / 2) 7 (fun _ _ _ => 1)
      (fun _ _ => Set.univ) (run k) (run (k + 1)) := by
    intro t i
    obtain rfl : t = 0 := Subsingleton.elim _ _
    refine ⟨Set.mem_univ _, fun v _ => ?_⟩
    have h := Cslib.MachineLearning.LeastSquares.softThreshold_le (t := 1) (by norm_num) 3 (v 0)
    norm_num [Cslib.MachineLearning.LeastSquares.softThreshold] at h
    norm_num [blockObjective, partialResponse, run, shortPanel, Panel.response, Panel.design,
      Cslib.MachineLearning.LeastSquares.rss, WeightedLasso.penalty, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Fin.last, lagFactor, SparsePredecessor, sq] at h ⊢
    have hd : shortPanel.data 0 0 0 = 1 := rfl
    norm_num [hd]
    exact h
  refine ⟨⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, fun _ _ _ => zero_le_one,
    run, rfl, sweeps, ?_⟩, sweeps 1⟩
  intro t i j
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simp [run, Nat.ne_of_gt hk]

/-! ## A legal run whose limit is not a sweep fixed point

The two predictor columns are `(1, 0)` and `(1, 1)`; the response is `(3, 2)`.
For unit weights, λ = 1, β = 1/2, M = 10, let `u = (1/2)^k`. Sweep `k` sends
`(2u, 2-u)` to `(u, 2-u/2)`. At the limit `(0, 2)` the multiplier jumps to 10.
-/

private def jumpPanel : Panel 2 1 2 where
  sample_pos := by decide
  extra := 0
  data := fun time k _ => if time.val = 0 then 1 else if time.val = 1 then (if k = 0 then 1 else 0)
    else if k = 0 then 3 else 2

private def state (a b : ℝ) : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun t _ _ => if t = 0 then a else b

private abbrev DataState := Fin 2 → Matrix (Fin 1) (Fin 1) ℝ

private noncomputable def loss (S : DataState) (t : Fin 2) (v : Fin 1 → ℝ) : ℝ :=
  blockObjective jumpPanel 0 1 (1 / 2) 10 (fun _ => 1) S t v

private lemma firstLoss (S : DataState) (v : Fin 1 → ℝ) : loss S 0 v =
    (1 / 2) * ((3 - S 1 0 0 - v 0) ^ 2 + (2 - S 1 0 0) ^ 2) + |v 0| := by
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [loss, blockObjective, partialResponse, he, Panel.response, Panel.design,
    Cslib.MachineLearning.LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct,
    WeightedLasso.penalty, Fin.sum_univ_two, Fin.sum_univ_one, lagFactor, SparsePredecessor,
    jumpPanel, Fin.last]
  change (3 - 1 * S 1 0 0 - 1 * v 0) ^ 2 + (2 - 1 * S 1 0 0 - 0 * v 0) ^ 2 = _
  ring

private lemma secondLoss (S : DataState) (v : Fin 1 → ℝ) : loss S 1 v =
    (1 / 2) * ((3 - S 0 0 0 - v 0) ^ 2 + (2 - v 0) ^ 2) +
      (if S 0 0 0 = 0 then 10 else 1) * |v 0| := by
  have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hc : edgeCount (S 0) = if S 0 0 0 = 0 then 0 else 1 := by
    unfold edgeCount
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    by_cases h : S 0 0 0 = 0 <;> simp [h]
  by_cases h : S 0 0 0 = 0 <;>
    norm_num [loss, blockObjective, partialResponse, he, Panel.response, Panel.design,
      Cslib.MachineLearning.LeastSquares.rss_eq_sum, Matrix.mulVec, dotProduct,
      WeightedLasso.penalty, Fin.sum_univ_two, Fin.sum_univ_one, lagFactor, SparsePredecessor,
      jumpPanel, Fin.last, hc, h]
  · change (3 - 1 * v 0) ^ 2 + (2 - 1 * v 0) ^ 2 = _
    ring
  · change (3 - 1 * S 0 0 0 - 1 * v 0) ^ 2 + (2 - 0 * S 0 0 0 - 1 * v 0) ^ 2 = _
    ring

private abbrev sweep := IsSweep jumpPanel 1 (1 / 2) 10 (fun _ _ _ => 1) (fun _ _ => Set.univ)

private lemma step (u : ℝ) (hu : 0 < u) (hle : u ≤ 1) :
    sweep (state (2 * u) (2 - u)) (state u (2 - u / 2)) := by
  intro t i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨Set.mem_univ _, fun v _ => ?_⟩
  fin_cases t
  · change loss _ 0 _ ≤ loss _ 0 _
    rw [firstLoss, firstLoss]
    simp [state, abs_of_pos hu]
    nlinarith only [sq_nonneg (v 0 - u), le_abs_self (v 0)]
  · change loss _ 1 _ ≤ loss _ 1 _
    rw [secondLoss, secondLoss]
    have hb : 0 < 2 - u / 2 := by linarith
    simp [state, hu.ne', abs_of_pos hb]
    nlinarith only [sq_nonneg (v 0 - (2 - u / 2)), le_abs_self (v 0)]

private lemma limitStep : sweep (state 0 2) (state 0 0) := by
  intro t i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨Set.mem_univ _, fun v _ => ?_⟩
  fin_cases t
  · change loss _ 0 _ ≤ loss _ 0 _
    rw [firstLoss, firstLoss]
    norm_num [state]
    nlinarith only [sq_nonneg (v 0), le_abs_self (v 0)]
  · change loss _ 1 _ ≤ loss _ 1 _
    rw [secondLoss, secondLoss]
    norm_num [state]
    nlinarith only [sq_nonneg (v 0), le_abs_self (v 0), abs_nonneg (v 0)]

-- The very same state is a reachable limit, yet a sweep cannot leave it unchanged: at the
-- limit the second row strictly prefers zero to its current value 2.
example : IsAdmissibleLimit jumpPanel 1 (1 / 2) 10 (fun _ _ _ => 1) (fun _ _ => Set.univ)
      (state 2 1) (state 0 2) ∧ sweep (state 0 2) (state 0 0) ∧
    ¬ IsSweepFixedPoint jumpPanel 1 (1 / 2) 10 (fun _ _ _ => 1) (fun _ _ => Set.univ)
      (state 0 2) := by
  refine ⟨?_, limitStep, ?_⟩
  · let u (k : ℕ) := (1 / 2 : ℝ) ^ k
    let run (k : ℕ) := state (2 * u k) (2 - u k)
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, fun _ _ _ => zero_le_one,
      run, by norm_num [run, u], ?_, ?_⟩
    · intro k
      have h := step (u k) (by dsimp [u]; positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have hu : u (k + 1) = u k / 2 := by
        change (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2
        rw [pow_succ]
        ring
      simpa only [run, hu, show 2 * (u k / 2) = u k by ring] using h
    · intro t i j
      have ht : Filter.Tendsto u Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      by_cases h : t = 0
      · simpa [run, state, h] using ht.const_mul 2
      · simpa [run, state, h] using (tendsto_const_nhds (x := (2 : ℝ))).sub ht
  · intro h
    have bad := (h 1 0).2 (Set.mem_univ (0 : Fin 1 → ℝ))
    change loss _ 1 _ ≤ loss _ 1 _ at bad
    rw [secondLoss, secondLoss] at bad
    norm_num [state] at bad

-- At the limiting coefficients the weight cutoff is one, but the last nonzero fitted lag is two.
example : truncationOrder 0 (1 / 2) (state 0 2) = 1 ∧ fittedOrder (state 0 2) = 2 := by
  have h0 : ¬ SparsePredecessor 0 (1 / 2) (state 0 2) 0 := by simp [SparsePredecessor]
  have h1 : SparsePredecessor 0 (1 / 2) (state 0 2) 1 := by
    norm_num [SparsePredecessor, edgeCount, state]
  have hn : state 0 2 1 ≠ 0 := fun h => by
    have := congrFun (congrFun h 0) 0
    norm_num [state] at this
  have hz : state 0 2 0 = 0 := rfl
  norm_num [truncationOrder, fittedOrder, Finset.univ_fin2, Finset.filter_insert,
    Finset.filter_singleton, h0, h1, hz, hn]

private lemma scalarDesign (t : Fin 2) (k j : Fin 1) :
    panel.design t k j = if t = 0 then 0 else 1 := by fin_cases t <;> rfl

private lemma scalarResponse (i k : Fin 1) : panel.response i k = 200 := rfl

private noncomputable def perturbedObjective (ε : ℝ) : ℝ :=
  objective panel 0 1 (1 / 2) 100 (fun _ _ => 1) (state ε 150)

-- The predictor for lag one is zero, so changing its coefficient leaves the residual unchanged
-- but changes the *other* lag's multiplier. The block updates do not see this descent direction.
example : IsSweepFixedPoint panel 1 (1 / 2) 100 (fun _ _ _ => 1) (fun _ _ => Set.univ)
      (state 0 150) ∧ perturbedObjective 0 = 17500 ∧
    ∀ ε : ℝ, 0 < ε → ε < 14850 →
      perturbedObjective ε = 2650 + ε ∧ perturbedObjective ε < perturbedObjective 0 := by
  have value (a : ℝ) : perturbedObjective a = if a = 0 then 17500 else 2650 + |a| := by
    by_cases ha : a = 0 <;>
      norm_num [perturbedObjective, objective, rowCriterion, scalarDesign, scalarResponse,
        WeightedLasso.penalty, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        lagFactor, SparsePredecessor, edgeCount, state, ha, show panel.extra = 0 from rfl]
    ring
  refine ⟨?_, by simpa using value 0, ?_⟩
  · intro t i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨Set.mem_univ _, fun v _ => ?_⟩
    have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    fin_cases t <;>
      norm_num [blockObjective, partialResponse, e0, e1, scalarDesign, scalarResponse,
        Cslib.MachineLearning.LeastSquares.rss_eq_sum, WeightedLasso.penalty, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, lagFactor, SparsePredecessor, edgeCount, state,
        show panel.extra = 0 from rfl]
    have h := Cslib.MachineLearning.LeastSquares.softThreshold_le (t := 50) (by norm_num) 200 (v 0)
    norm_num [Cslib.MachineLearning.LeastSquares.softThreshold] at h
    exact h
  · intro ε hpos hlt
    rw [value ε, value 0]
    simp only [hpos.ne', ite_false, abs_of_pos hpos, ite_true, true_and]
    linarith

end TruncatingGrangerTest
