/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.UnboundedDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Metric Bornology Real

-- Constant relative derivative on a compact interval: the range must be bounded.
example {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 2 (Icc 0 1) x) :
    IsBounded (f '' Icc 0 1) := by
  apply (isBounded_iff_bounded_images_of_bounded_derivatives
    (s := Icc (0 : ℝ) 1) inferInstance).mp (isBounded_Icc _ _) f (fun _ => 2) hf
  exact (isBounded_singleton (x := (2 : ℝ))).subset (by rintro _ ⟨_, _, rfl⟩; rfl)

-- The converse rules out the same universal implication on an unbounded half-line.
example : ¬ ∀ f g : ℝ → ℝ, (∀ x ∈ Ici 0, HasDerivWithinAt f (g x) (Ici 0) x) →
    IsBounded (g '' Ici 0) → IsBounded (f '' Ici 0) := by
  intro h
  exact (not_bddAbove_Ici (a := (0 : ℝ)))
    (((isBounded_iff_bounded_images_of_bounded_derivatives (s := Ici 0) inferInstance).mpr h).bddAbove)

private theorem inv_unbounded : ¬ IsBounded ((fun t : ℝ => t⁻¹) '' Ioo 0 1) := by
  intro hb
  obtain ⟨M, hM⟩ := hb.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hx : ((n : ℝ) + 2)⁻¹ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply inv_lt_one_of_one_lt₀; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := hM (mem_image_of_mem (fun t : ℝ => t⁻¹) hx)
  simp only [inv_inv] at h
  linarith

private theorem inv_diff : DifferentiableOn ℝ (fun t : ℝ => t⁻¹) (Ioo 0 1) :=
  fun x hx => ((hasDerivAt_id x).fun_inv hx.1.ne').differentiableAt.differentiableWithinAt

example : ¬ IsBounded (deriv (fun t : ℝ => t⁻¹) '' Ioo 0 1) :=
  not_isBounded_deriv_image_Ioo inv_diff inv_unbounded

-- For 1/x the bad endpoint is the left one: 1/x is bounded on (1/2,1).
example : ∀ c ∈ Ioo (0 : ℝ) 1, ¬ IsBounded (deriv (fun t : ℝ => t⁻¹) '' Ioo 0 c) := by
  rcases unbounded_function_and_deriv_near_same_endpoint inv_diff inv_unbounded with h | h
  · exact fun c hc => (h c hc).2
  · exfalso
    apply (h (1/2) (by norm_num)).1
    apply (isBounded_Icc (0 : ℝ) 2).subset
    rintro _ ⟨x, hx, rfl⟩
    have hp : 0 < x := by linarith [hx.1]
    refine ⟨inv_nonneg.mpr hp.le, ?_⟩
    calc x⁻¹ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx.1.le
         _ = 2 := by norm_num
