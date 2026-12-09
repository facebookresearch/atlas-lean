/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.PositiveSpanningFormClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for positive spanning and first-order form closure

The coordinate vectors and their negative sum span the plane and supply the linear and dual
certificates. The coordinate vectors alone and an opposite pair on a line test the necessity
of the two linear hypotheses. The dual test also gives planar and spatial contact bounds.
-/

public section

namespace MathlibExtTest.Physics.PositiveSpanningFormClosure

open Matrix Set

private def triangle : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, -1]]

private def axes : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

private def linePair : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 0]]

private theorem triangle_spans :
    {x | ∃ k : Fin 3 → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • triangle i} = univ := by
  have hfamily : (fun i : Fin (2 + 1) =>
      if h : (i : ℕ) < 2 then Pi.single ⟨i, h⟩ (1 : ℝ) else fun _ => -1) = triangle := by
    funext i r
    fin_cases i <;> fin_cases r <;> norm_num [triangle, Pi.single_apply]
  rw [← hfamily]
  exact MathlibExt.Physics.positiveSpan_formClosure.2 2 (by decide)

example : (Matrix.of fun r i => triangle i r).rank = 2 ∧
    ∃ k : Fin 3 → ℝ, (∀ i, 0 < k i) ∧ (Matrix.of fun r i => triangle i r) *ᵥ k = 0 := by
  exact (MathlibExt.Physics.positiveSpan_formClosure.1 2 3 triangle).1.mp triangle_spans

example : {x | ∃ k : Fin 3 → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • triangle i} = univ := by
  apply (MathlibExt.Physics.positiveSpan_formClosure.1 2 3 triangle).1.mpr
  have hsurj : Function.Surjective (Matrix.of fun r i => triangle i r).mulVec := by
    intro x
    refine ⟨![x 0, x 1, 0], ?_⟩
    ext r
    fin_cases r <;> norm_num [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨by simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj,
    fun _ => 1, fun _ => zero_lt_one, ?_⟩
  ext r
  fin_cases r <;> norm_num [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

example (c : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ triangle i ⬝ᵥ c) : c = 0 := by
  exact (MathlibExt.Physics.positiveSpan_formClosure.1 2 3 triangle).2.1.mp triangle_spans c hc

example : {x | ∃ k : Fin 3 → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • triangle i} = univ := by
  apply (MathlibExt.Physics.positiveSpan_formClosure.1 2 3 triangle).2.1.mpr
  intro c hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  norm_num [triangle, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  ext i
  fin_cases i
  · change c 0 = 0
    linarith
  · change c 1 = 0
    linarith

example : (Matrix.of fun r i => axes i r).rank = 2 ∧
    {x | ∃ k : Fin 2 → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • axes i} ≠ univ := by
  constructor
  · have hmatrix : (Matrix.of fun r i => axes i r) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r i
      fin_cases r <;> fin_cases i <;> norm_num [axes]
    rw [hmatrix, Matrix.rank_one]
    simp
  · intro h
    have hcount := (MathlibExt.Physics.positiveSpan_formClosure.1 2 2 axes).2.2 (by decide) h
    omega

example : (∃ k : Fin 2 → ℝ, (∀ i, 0 < k i) ∧
      (Matrix.of fun r i => linePair i r) *ᵥ k = 0) ∧
    {x | ∃ k : Fin 2 → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • linePair i} ≠ univ := by
  constructor
  · refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
    ext r
    fin_cases r <;> norm_num [linePair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have hc : ∀ i, 0 ≤ linePair i ⬝ᵥ (![0, 1] : Fin 2 → ℝ) := by
      intro i
      fin_cases i <;> norm_num [linePair, dotProduct, Fin.sum_univ_two]
    have hz := (MathlibExt.Physics.positiveSpan_formClosure.1 2 2 linePair).2.1.mp h
      (![0, 1] : Fin 2 → ℝ) hc
    have := congrFun hz 1
    norm_num at this

example (j : ℕ) (a : Fin j → Fin 3 → ℝ)
    (h : ∀ c : Fin 3 → ℝ, (∀ i, 0 ≤ a i ⬝ᵥ c) → c = 0) : 4 ≤ j := by
  have ht := MathlibExt.Physics.positiveSpan_formClosure.1 3 j a
  exact ht.2.2 (by decide) (ht.2.1.mpr h)

example (j : ℕ) (a : Fin j → Fin 6 → ℝ)
    (h : ∀ c : Fin 6 → ℝ, (∀ i, 0 ≤ a i ⬝ᵥ c) → c = 0) : 7 ≤ j := by
  have ht := MathlibExt.Physics.positiveSpan_formClosure.1 6 j a
  exact ht.2.2 (by decide) (ht.2.1.mpr h)

end MathlibExtTest.Physics.PositiveSpanningFormClosure
