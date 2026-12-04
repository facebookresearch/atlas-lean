/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NetworkPublicGoods
import Mathlib.Tactic

/-! Tests for public goods games on networks, on the path `P3` with vertices `0 - 1 - 2`.

The profile `(1, 2, 3)` has closed-neighbourhood efforts `(3, 6, 5)`, aggregate effort `6`, and
aggregate benefits `14` for `b t = t` and `70` for `b t = t²`. For the unilateral effort `1`, the
specialized profiles of the maximal independent sets `{1}` and `{0, 2}` satisfy the equilibrium
conditions, `(1, 1, 0)` does not (player `0` exerts effort with `𝓔₀ = 2 > 1`), and the zero profile
does not (`𝓔 = 0 < 1`). `(0, 1, 0)` is tight at `1` and `(1, 0, 1)` is not; the smallest aggregate
effort `m(P3)` is `1` and the independence number is `α(P3) = 2`. With `b t = -(t - 2)²` and
`c = 2` the unilateral effort is `1`, and `(0, 1, 0)` is a Nash equilibrium while `(1, 1, 0)` is
not. -/

@[expose] public section

open scoped NNReal

namespace MathlibExtTest.GameTheory.NetworkPublicGoods

open MathlibExt.GameTheory.NetworkPublicGoods

/-- The path `0 - 1 - 2`. -/
def P3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j => i.val + 1 = j.val

instance : DecidableRel P3.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
    (SimpleGraph.fromRel_adj (fun i j : Fin 3 => i.val + 1 = j.val) a b).symm

/-- The closed-neighbourhood efforts on the path. -/
theorem closedEffort_P3 (x : Fin 3 → ℝ≥0) :
    closedEffort P3 x 0 = x 0 + x 1 ∧ closedEffort P3 x 1 = x 0 + x 1 + x 2 ∧
      closedEffort P3 x 2 = x 1 + x 2 := by
  have h0 : P3.neighborFinset 0 = {1} := by decide
  have h1 : P3.neighborFinset 1 = {0, 2} := by decide
  have h2 : P3.neighborFinset 2 = {1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [closedEffort, h0, Finset.sum_singleton]
  · rw [closedEffort, h1, Finset.sum_pair (by decide)]
    ring
  · rw [closedEffort, h2, Finset.sum_singleton]
    ring

/-- A profile with distinct efforts. -/
def x123 : Fin 3 → ℝ≥0 := ![1, 2, 3]

theorem closedEffort_x123 :
    closedEffort P3 x123 0 = 3 ∧ closedEffort P3 x123 1 = 6 ∧ closedEffort P3 x123 2 = 5 := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_P3 x123
  rw [h0, h1, h2]
  simp [x123]
  norm_num

example : aggregateEffort x123 = 6 := by
  simp [aggregateEffort, Fin.sum_univ_three, x123]
  norm_num

example : aggregateBenefit P3 (fun t => t) x123 = 14 := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_x123
  simp only [aggregateBenefit, Fin.sum_univ_three, h0, h1, h2]
  norm_num

example : aggregateBenefit P3 (fun t => t ^ 2) x123 = 70 := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_x123
  simp only [aggregateBenefit, Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-- The payoff of player `1` at `(1, 2, 3)` with `b t = t` and `c = 1/2` is `6 - 1 = 5`. -/
example : (game P3 (fun t => t) (1 / 2)).payoff 1 x123 = 5 := by
  change closedEffort P3 x123 1 - 1 / 2 * ((x123 1 : ℝ≥0) : ℝ) = 5
  rw [closedEffort_x123.2.1]
  simp [x123]
  norm_num

example : specializedProfile 2 {0, 2} = (![2, 0, 2] : Fin 3 → ℝ≥0) := by
  funext k
  fin_cases k <;> simp [specializedProfile]

theorem isComplementary_middle : IsComplementary P3 1 (specializedProfile 1 {1}) := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_P3 (specializedProfile 1 {1})
  intro k
  fin_cases k <;> simp [h0, h1, h2, specializedProfile]

/-- A free-rider may have closed-neighbourhood effort above `e`. -/
example : IsComplementary P3 1 (specializedProfile 1 {0, 2}) := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_P3 (specializedProfile 1 {0, 2})
  intro k
  fin_cases k <;> simp [h0, h1, h2, specializedProfile]

example : ¬ IsComplementary P3 1 (![1, 1, 0] : Fin 3 → ℝ≥0) := by
  intro h
  have := (h 0).2
  rw [(closedEffort_P3 _).1] at this
  norm_num at this

example : ¬ IsComplementary P3 1 (0 : Fin 3 → ℝ≥0) := by
  intro h
  have := (h 0).1
  rw [(closedEffort_P3 _).1] at this
  norm_num at this

theorem isTight_middle : IsTight P3 1 (![0, 1, 0] : Fin 3 → ℝ≥0) := by
  obtain ⟨h0, h1, h2⟩ := closedEffort_P3 (![0, 1, 0] : Fin 3 → ℝ≥0)
  intro k
  fin_cases k <;> simp [h0, h1, h2]

example : ¬ IsTight P3 1 (![1, 0, 1] : Fin 3 → ℝ≥0) := by
  intro h
  have := h 1
  rw [(closedEffort_P3 _).2.1] at this
  norm_num at this

example : IsDistributed (![1, 1, 1] : Fin 3 → ℝ≥0) := by
  intro k
  fin_cases k <;> simp

example : ¬ IsDistributed (![0, 1, 0] : Fin 3 → ℝ≥0) := fun h => h 0 rfl

/-- `m(P3) = 1`: the tight profile `(0, 1, 0)` has the smallest aggregate effort. -/
example : minAggregateEffort P3 = 1 := by
  have hy := isTight_middle
  have hleast : IsLeast (aggregateEffort '' {x | IsComplementary P3 1 x}) 1 := by
    refine ⟨⟨_, hy.isComplementary, ?_⟩, ?_⟩
    · simp [aggregateEffort, Fin.sum_univ_three]
    · rintro _ ⟨x, hx, rfl⟩
      have := aggregateEffort_le_of_isTight one_pos hy hx
      simpa [aggregateEffort, Fin.sum_univ_three] using this
  exact hleast.csInf_eq

/-- `α(P3) = 2`, from the maximum independent set `{0, 2}`. -/
example : P3.indepNum = 2 := by
  have hS : P3.IsMaximumIndepSet {0, 2} := by
    refine ⟨?_, ?_⟩
    · decide
    · decide
  rw [← SimpleGraph.maximumIndepSet_card_eq_indepNum _ hS]
  rfl

/-- The benefit `b t = -(t - 2)²`, strictly concave, with unilateral effort `1` at cost `2`. -/
theorem strictConcaveOn_b : StrictConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => -(t - 2) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq : 0 < (x - y) ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos ha hb) hsq]

theorem isMax_b : ∀ t : ℝ, 0 ≤ t →
    (fun t : ℝ => -(t - 2) ^ 2) t - 2 * t ≤ (fun t : ℝ => -(t - 2) ^ 2) ((1 : ℝ≥0) : ℝ) -
      2 * ((1 : ℝ≥0) : ℝ) := by
  intro t _
  simp only [NNReal.coe_one]
  nlinarith [sq_nonneg (t - 1)]

example : (game P3 (fun t => -(t - 2) ^ 2) 2).IsNash (specializedProfile 1 {1}) :=
  (isNash_game_iff strictConcaveOn_b isMax_b _).2 isComplementary_middle

example : ¬ (game P3 (fun t => -(t - 2) ^ 2) 2).IsNash (![1, 1, 0] : Fin 3 → ℝ≥0) := by
  rw [isNash_game_iff strictConcaveOn_b isMax_b]
  intro h
  have := (h 0).2
  rw [(closedEffort_P3 _).1] at this
  norm_num at this

end MathlibExtTest.GameTheory.NetworkPublicGoods
