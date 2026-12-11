/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EmpiricalDeviations

open Finset
open MathlibExt.GameTheory.EmpiricalDeviations
open MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.Regret

namespace MathlibExtTest.GameTheory.EmpiricalDeviations

/-! ### A two-round history of a matching game

Player `0` pays `1` when its action differs from player `1`'s, and `0` otherwise; player `1`
pays nothing. In the history `(0, 1), (1, 0)` player `0` mismatches twice. -/

/-- Costs of the matching game. -/
noncomputable def matchCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then (if s 0 = s 1 then 0 else 1) else 0

/-- The mismatched history `(0, 1), (1, 0)`. -/
def mism : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]

/-- The matched history `(0, 0), (1, 1)`. -/
def matched : Fin 2 → Fin 2 → Fin 2 := ![![0, 0], ![1, 1]]

/-- The cyclic map exchanging the two actions. -/
def flip : Fin 2 → Fin 2 := ![1, 0]

theorem regret_mism (a : Fin 2) : regret matchCost mism 0 a = 1 := by
  fin_cases a <;> simp [regret, matchCost, mism, Fin.sum_univ_two]

/-- A fixed-comparator regret can be negative: after matching twice, always playing `0`
loses one round. -/
example : regret matchCost matched 0 0 = -1 := by
  simp [regret, matchCost, matched, Fin.sum_univ_two]

/-- Constants: the native external regret of the mismatched history is the largest
fixed-deviation regret, `1`. -/
theorem externalRegret_mism :
    externalRegret (diracPlay mism 0) (inducedLoss matchCost mism 0) = 1 := by
  rw [externalRegret_diracPlay_eq_sup' matchCost mism 0]
  have : regret matchCost mism 0 = fun _ => 1 := funext regret_mism
  rw [this, sup'_const]

/-- A profitable nonconstant map: exchanging the actions gains `2`, more than any constant. -/
theorem mapGain_flip_mism : ∑ t, mapGain matchCost 0 flip (mism t) = 2 := by
  simp [mapGain, matchCost, mism, flip, Fin.sum_univ_two]
  norm_num

/-- Hence the native swap regret exceeds the native external regret. -/
example : externalRegret (diracPlay mism 0) (inducedLoss matchCost mism 0) <
    swapRegret (diracPlay mism 0) (inducedLoss matchCost mism 0) := by
  rw [externalRegret_mism, swapRegret_diracPlay_eq_sup' matchCost mism 0]
  refine lt_of_lt_of_le ?_ (le_sup' (fun δ : Fin 2 → Fin 2 => ∑ t, mapGain matchCost 0 δ (mism t))
    (mem_univ flip))
  rw [mapGain_flip_mism]
  norm_num

/-- Elementary swaps: the all-map gain of `0 ↦ 1` is the conditional regret `0 → 1`. -/
example : ∑ t, mapGain matchCost 0 (Function.update id 0 1) (mism t) =
    condRegret matchCost mism 0 0 1 := by
  simp only [mapGain_update_id, condRegret]

theorem condRegret_mism (j k : Fin 2) :
    condRegret matchCost mism 0 j k = if j = k then 0 else 1 := by
  fin_cases j <;> fin_cases k <;>
    simp [condRegret, switchGain, matchCost, mism, Fin.sum_univ_two]

/-- The all-map gain of `flip` is the sum of the conditional regrets `0 → 1` and `1 → 0`. -/
example : ∑ t, mapGain matchCost 0 flip (mism t) =
    condRegret matchCost mism 0 0 1 + condRegret matchCost mism 0 1 0 := by
  rw [sum_mapGain_eq_sum_condRegret, Fin.sum_univ_two]
  rfl

/-! ### External regret and CCE -/

/-- The empirical distribution of the mismatched history: `(0, 0)` has mass `0` although each
player plays `0` half of the time. -/
example : empirical mism ![0, 0] = 0 ∧ empirical mism ![0, 1] = 1 / 2 ∧
    empirical mism ![1, 0] = 1 / 2 := by
  have c1 : #{t | mism t = ![0, 0]} = 0 := by decide
  have c2 : #{t | mism t = ![0, 1]} = 1 := by decide
  have c3 : #{t | mism t = ![1, 0]} = 1 := by decide
  simp only [empirical, c1, c2, c3]
  norm_num

/-- The empirical distribution is a `1/2`-CCE, from the fixed-deviation regrets. -/
example : IsCoarseCorrelatedEq matchCost (empirical mism) (1 / 2) := by
  rw [isCoarseCorrelatedEq_empirical_iff, Fin.forall_fin_two]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [regret_mism]; norm_num
  · simp [regret, matchCost]

/-- The converse direction: it is not a CCE, as player `0` regrets not committing to an
action. -/
example : ¬ IsCoarseCorrelatedEq matchCost (empirical mism) 0 := fun h => by
  have := regret_le_of_isCoarseCorrelatedEq_empirical h 0 0
  rw [regret_mism] at this
  norm_num at this

/-- The same through the native external regret. -/
example : ¬ IsCoarseCorrelatedEq matchCost (empirical mism) 0 := fun h => by
  have := (isCoarseCorrelatedEq_empirical_iff_externalRegret mism 0).1 h 0
  rw [externalRegret_mism] at this
  norm_num at this

/-! ### Internal and swap regret and CE -/

theorem internalRegret_mism :
    internalRegret (diracPlay mism 0) (inducedLoss matchCost mism 0) = 1 := by
  rw [internalRegret_diracPlay_eq_sup' matchCost mism 0]
  refine le_antisymm (sup'_le _ _ fun jk _ => ?_) ?_
  · rw [condRegret_mism]; split_ifs <;> norm_num
  · refine le_trans ?_ (le_sup' (fun jk : Fin 2 × Fin 2 => condRegret matchCost mism 0 jk.1 jk.2)
      (mem_univ (0, 1)))
    rw [condRegret_mism]; norm_num

/-- With pair errors `1/2`, the empirical distribution is a `1/2`-correlated equilibrium. -/
theorem isCorrelatedEq_mism : IsCorrelatedEq matchCost (empirical mism) (1 / 2) := by
  rw [isCorrelatedEq_empirical_iff_internalRegret, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [internalRegret_mism]; norm_num
  · rw [internalRegret_diracPlay_eq_sup' matchCost mism 1]
    refine sup'_le _ _ fun jk _ => ?_
    simp [condRegret, switchGain, matchCost]

/-- The factor `|Sᵢ|` in the converse is needed: the `1/2`-correlated equilibrium above has swap
regret exactly `2`, above `T ε = 1`, and equal to the bound `T |Sᵢ| ε = 2`. -/
theorem swapRegret_mism :
    swapRegret (diracPlay mism 0) (inducedLoss matchCost mism 0) = 2 := by
  refine le_antisymm ?_ ?_
  · have := swapRegret_diracPlay_le_of_isCorrelatedEq_empirical isCorrelatedEq_mism 0
    simp only [Fintype.card_fin] at this
    norm_num at this
    exact this
  · rw [swapRegret_diracPlay_eq_sup' matchCost mism 0, ← mapGain_flip_mism]
    exact le_sup' (fun δ : Fin 2 → Fin 2 => ∑ t, mapGain matchCost 0 δ (mism t)) (mem_univ flip)

/-- All-map form: under the empirical distribution the exchange of actions gains `1`, so the
swap regret is not at most `T · (1/2)`. -/
example : ¬ swapRegret (diracPlay mism 0) (inducedLoss matchCost mism 0) ≤ (2 : ℕ) * (1 / 2) :=
  fun h => by
    have := (swapRegret_diracPlay_le_iff mism 0 (1 / 2)).1 h flip
    rw [sum_empirical_mul mism (mapGain matchCost 0 flip), mapGain_flip_mism] at this
    norm_num at this

/-- It is not a correlated equilibrium: its internal regret is positive. -/
example : ¬ IsCorrelatedEq matchCost (empirical mism) 0 := fun h => by
  have := (isCorrelatedEq_empirical_iff_internalRegret mism 0).1 h 0
  rw [internalRegret_mism] at this
  norm_num at this

/-- Nor, by the zero-error characterization, through its positive swap regret. -/
example : ¬ IsCorrelatedEq matchCost (empirical mism) 0 := fun h => by
  have := (isCorrelatedEq_empirical_zero_iff_swapRegret mism).1 h 0
  rw [swapRegret_mism] at this
  norm_num at this

/-! ### The two models of approximate correlated equilibrium -/

/-- In the all-map model, the empirical distribution has error `1` for every player. -/
theorem isSwitchingCorrelatedEq_mism :
    IsSwitchingCorrelatedEq matchCost (empirical mism) fun _ => 1 := by
  rw [isSwitchingCorrelatedEq_empirical_iff_swapRegret, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [swapRegret_mism]; norm_num
  · rw [swapRegret_diracPlay_eq_sup' matchCost mism 1]
    refine sup'_le _ _ fun δ _ => ?_
    simp [mapGain, matchCost]

/-- It does not have error `1/2` in the all-map model, although it does in the one-switch model
(`isCorrelatedEq_mism`). -/
example : ¬ IsSwitchingCorrelatedEq matchCost (empirical mism) fun _ => 1 / 2 := fun h => by
  have := (isSwitchingCorrelatedEq_empirical_iff_swapRegret mism _).1 h 0
  rw [swapRegret_mism] at this
  norm_num at this

/-- One-switch to all-map, with the factor `|Sᵢ| = 2`. -/
example : IsSwitchingCorrelatedEq matchCost (empirical mism) fun _ => 2 * (1 / 2) := by
  simpa using isSwitchingCorrelatedEq_of_isCorrelatedEq isCorrelatedEq_mism

/-- All-map to one-switch, at the same error. -/
example : IsCorrelatedEq matchCost (empirical mism) 1 :=
  isCorrelatedEq_of_isSwitchingCorrelatedEq isSwitchingCorrelatedEq_mism

/-! ### Played loss and the signed identity -/

/-- Against the counterfactual losses, the point masses at the realized actions lose the realized
cost `2`. -/
example : expectedLoss (diracPlay mism 0) (inducedLoss matchCost mism 0) = 2 := by
  rw [expectedLoss_diracPlay]
  simp [matchCost, mism, Fin.sum_univ_two]
  norm_num

/-- The signed identity on the mismatched history: the regret `1` against action `0` is `T = 2`
times the drop `1/2` of the empirical expected cost. -/
example : regret matchCost mism 0 0 = 1 ∧
    ∑ s, empirical mism s * matchCost 0 s -
      ∑ s, empirical mism s * matchCost 0 (Function.update s 0 0) = 1 / 2 := by
  have h := regret_eq_mul_sub (cost := matchCost) mism 0 0
  rw [regret_mism] at h
  refine ⟨regret_mism 0, ?_⟩
  push_cast at h
  linarith

/-- Swap regret at most `T ε` gives the one-switch model at error `ε`: here `T ε = 2`. -/
example : IsCorrelatedEq matchCost (empirical mism) 1 := by
  refine isCorrelatedEq_empirical_of_swapRegret_le ?_
  rw [Fin.forall_fin_two]
  refine ⟨by simp [swapRegret_mism], ?_⟩
  · rw [swapRegret_diracPlay_eq_sup' matchCost mism 1]
    refine sup'_le _ _ fun δ _ => ?_
    simp [mapGain, matchCost]

/-- The all-map gain of `flip` under the empirical distribution is the sum of the two pair gains
`0 → 1` and `1 → 0`. -/
example : ∑ s, empirical mism s * mapGain matchCost 0 flip s =
    ∑ s, empirical mism s * switchGain matchCost 0 0 1 s +
      ∑ s, empirical mism s * switchGain matchCost 0 1 0 s := by
  rw [sum_mul_mapGain, Fin.sum_univ_two]
  rfl

/-- The empirical distribution of the mismatched history is not the product of any two weight
functions. -/
example : ∀ σ : Fin 2 → Fin 2 → ℝ, empirical mism ≠ productDist σ := by
  intro σ h
  have c1 : #{t | mism t = ![0, 0]} = 0 := by decide
  have c2 : #{t | mism t = ![0, 1]} = 1 := by decide
  have c3 : #{t | mism t = ![1, 0]} = 1 := by decide
  have h1 := congrFun h ![0, 0]
  have h2 := congrFun h ![0, 1]
  have h3 := congrFun h ![1, 0]
  simp only [empirical, c1, c2, c3, productDist, Fin.prod_univ_two] at h1 h2 h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one,
    zero_div] at h1 h2 h3
  rcases mul_eq_zero.1 h1.symm with h | h
  · rw [h, zero_mul] at h2; norm_num at h2
  · rw [h, mul_zero] at h3; norm_num at h3

end MathlibExtTest.GameTheory.EmpiricalDeviations
