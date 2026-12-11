/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ExtremalPricing
import Mathlib.Tactic

/-!
**A proper rent interval, a price-box counterexample and the empty market.**
Two buyers both value the two rooms at three and one respectively. The feasible rents
range from two to four, including both endpoints. Taking the expensive room's high price
and the cheaper room's low price yields a vector inside the coordinate box that fails
demand. With no buyers and no rooms the only total is zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.2.1, p. 301, and §17.3, pp. 304–305,
give the demand and rent conventions. The concrete tests here use these conventions. -/

namespace MathlibExtTest.GameTheory.Matching.ExtremalPricing

open MathlibExt.GameTheory.Matching.ExtremalPricing Finset Set

private def V (_ j : Bool) : ℝ := if j then 1 else 3
private def line (t : ℝ) (j : Bool) : ℝ := if j then t else 2 + t

private theorem feasible_iff (p : Bool → ℝ) : p ∈ prices V ↔
    ∃ t ∈ Set.Icc (0 : ℝ) 1, p = line t := by
  constructor
  · rintro ⟨M, h⟩
    have ir := h.afford (M.symm true)
    have l := h.demand (M.symm true) false
    have r := h.demand (M.symm false) true
    simp only [M.apply_symm_apply] at ir l r
    norm_num [V] at ir l r
    refine ⟨p true, ⟨h.price true, ir⟩, ?_⟩
    funext j; cases j <;> simp [line]; linarith
  · rintro ⟨t, ⟨lo, hi⟩, rfl⟩
    refine ⟨Equiv.refl _, ?_, ?_, ?_⟩
    · intro j; cases j <;> simp [line] <;> linarith
    · intro i; cases i <;> simp [V, line] <;> linarith
    · intro i j; cases i <;> cases j <;> simp [line, V] <;> linarith

private theorem ends : IsLeast (prices V) (line 0) ∧ IsGreatest (prices V) (line 1) := by
  refine ⟨⟨(feasible_iff _).mpr ⟨0, by constructor <;> norm_num, rfl⟩, ?_⟩,
    (feasible_iff _).mpr ⟨1, by constructor <;> norm_num, rfl⟩, ?_⟩
  · intro p hp j; obtain ⟨t, ⟨ht, _⟩, rfl⟩ := (feasible_iff _).mp hp
    cases j <;> simp [line] <;> linarith
  · intro p hp j; obtain ⟨t, ⟨_, ht⟩, rfl⟩ := (feasible_iff _).mp hp
    cases j <;> simp [line] <;> linarith

example : (fun p : Bool → ℝ => ∑ j, p j) '' prices V = Set.Icc 2 4 := by
  have h := (rent_interval ends.1 ends.2).1
  norm_num [line, Fintype.sum_bool] at h ⊢; exact h

example : let p (j : Bool) : ℝ := if j then 0 else 3
    p ∈ Set.Icc (line 0) (line 1) ∧ p ∉ prices V := by
  intro p
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · cases j <;> norm_num [p, line]
  · cases j <;> norm_num [p, line]
  · intro hp
    obtain ⟨t, _, eq⟩ := (feasible_iff _).mp hp
    have l := congrFun eq false; have r := congrFun eq true
    norm_num [p, line] at l r; linarith

example : let W (i j : Bool) : ℝ := if i = j then 2 else 0
    let p (j : Bool) : ℝ := if j then 2 else 0
    let q (j : Bool) : ℝ := if j then 0 else 2
    ¬ p ≤ q ∧ ¬ q ≤ p ∧ (p ⊓ q) ∈ prices W ∧ (p ⊔ q) ∈ prices W := by
  intro W p q
  have feasible (s : Bool → ℝ) (lower : ∀ j, 0 ≤ s j) (upper : ∀ j, s j ≤ 2) : s ∈ prices W := by
    refine ⟨Equiv.refl _, lower, fun i => by simpa [W] using upper i, ?_⟩
    intro i j; by_cases h : i = j
    · subst j; simp
    · simp [W, h]; linarith [lower j, upper i]
  have hp := feasible p (by intro j; cases j <;> norm_num [p])
    (by intro j; cases j <;> norm_num [p])
  have hq := feasible q (by intro j; cases j <;> norm_num [q])
    (by intro j; cases j <;> norm_num [q])
  exact ⟨fun h => (by norm_num [p, q] : ¬ p true ≤ q true) (h true),
    fun h => (by norm_num [p, q] : ¬ q false ≤ p false) (h false), min_max_prices hp hq⟩

example (W : Fin 0 → Fin 0 → ℝ) : (fun p : Fin 0 → ℝ => ∑ j, p j) '' prices W = {0} := by
  obtain ⟨lo, hi, hl, hh⟩ := extrema W (fun i => i.elim0)
  simpa using (rent_interval hl hh).1

end MathlibExtTest.GameTheory.Matching.ExtremalPricing
