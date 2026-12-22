/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.ReturnCostPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Dynamics

open MathlibExt.Dynamics Finset

-- Each downward step is free. Every return costs at least the height difference,
-- giving strict drops on all such steps with the very same bounded function.
example : ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ StrictMono f := by
  let c (x y : ℝ) := max 0 (y - x)
  have hd (x y : ℝ) : c x y ≤ dist x y := by
    rw [dist_comm, Real.dist_eq]
    exact max_le (abs_nonneg _) (le_abs_self _)
  obtain ⟨f, hf, hb, _, h⟩ := exists_strict_descent_iff_returns c (fun _ _ => le_max_left _ _) hd
  refine ⟨f, hf, hb, ?_⟩
  intro x y hxy
  refine (h y x (max_eq_left (sub_nonpos.mpr hxy.le))).2 ⟨y - x, sub_pos.mpr hxy, ?_⟩
  intro n v hx hy
  rw [← hy, ← hx, ← sum_range_sub v n]
  exact sum_le_sum fun _ _ => le_max_right _ _

-- A return to 1 from 0 costs one directly. Starting at any nonzero intermediate
-- point t, however, a jump costs at most |t|. Only 1 → 0 is free off the diagonal.
private noncomputable def toll (x y : ℝ) : ℝ :=
  if x = 1 ∧ y = 0 then 0 else if x = 0 then dist x y else min (dist x y) |x|

private theorem cheap (x r : ℝ) (hr : 0 < r) : ∃ t, toll 0 t + toll t x < r := by
  let t := r / 3
  have ht : 0 < t := by unfold t; linarith
  have h₀ : toll 0 t = t := by simp [toll, Real.dist_eq, abs_of_pos ht]
  have h₁ : toll t x ≤ t := by
    unfold toll
    split
    · exact ht.le
    · rw [ite_eq_right ht.ne', abs_of_pos ht]
      exact min_le_right _ _
  exact ⟨t, by linarith only [ht, h₀, h₁, show t = r / 3 from rfl]⟩

private theorem maximal (f : ℝ → ℝ) (hinc : ∀ x y, f y ≤ f x + toll x y) (x : ℝ) :
    f x ≤ f 0 := by
  by_contra! hlt
  obtain ⟨t, ht⟩ := cheap x (f x - f 0) (sub_pos.mpr hlt)
  linarith only [ht, hinc 0 t, hinc t x]

example : toll 0 1 = 1 ∧ (∀ x y, toll x y = 0 → x = y ∨ (x = 1 ∧ y = 0)) ∧
    (∀ r : ℝ, 0 < r → ∃ t, toll 0 t + toll t 1 < r) ∧
    ∀ f : ℝ → ℝ, (∀ x y, f y ≤ f x + toll x y) → f 0 = f 1 := by
  refine ⟨by norm_num [toll, Real.dist_eq], ?_, cheap 1, ?_⟩
  · intro x y h
    by_cases he : x = 1 ∧ y = 0
    · exact Or.inr he
    left
    by_contra hne
    have hp : 0 < toll x y := by
      rw [toll, ite_eq_right he]
      split
      · exact dist_pos.mpr hne
      · next hn => exact lt_min (dist_pos.mpr hne) (abs_pos.mpr hn)
    exact hp.ne' h
  · intro f hinc
    exact le_antisymm (by simpa [toll] using hinc 1 0) (maximal f hinc 1)

-- The maximal potential based at 0 vanishes everywhere, even though no
-- off-diagonal free step leaves 0.
example : ∀ x : ℝ, ∀ r : ℝ, r ≤ 1 → (r ≤ 0 ↔ ∀ (n : ℕ) (v : ℕ → ℝ), v 0 = 0 →
    v n = x → r ≤ ∑ i ∈ range n, toll (v i) (v (i + 1))) := by
  have hn (x y : ℝ) : 0 ≤ toll x y := by
    unfold toll
    split
    · exact le_rfl
    split
    · exact dist_nonneg
    · exact le_min dist_nonneg (abs_nonneg _)
  obtain ⟨f, h₀, hb, hinc, h⟩ := exists_return_cost_potential toll hn 0
  intro x r hr
  have e := le_antisymm ((maximal f hinc x).trans_eq h₀) (hb x).1
  simpa only [e] using h x r hr

end MathlibExtTest.Dynamics
