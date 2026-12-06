/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Convex Lipschitz extension

A nonnegative convex Lipschitz function on a nonempty convex set extends to the whole normed space
by taking the infimum of its values plus a Lipschitz penalty proportional to distance.

The proof is adapted from the formalization of Srebro, Sridharan, and Tewari’s
*On the Universality of Online Mirror Descent* (2011).
-/

open scoped NNReal

/-- The infimum over `y ∈ s` of `f y + K * ‖x - y‖` gives a convex, `K`-Lipschitz extension
of a nonnegative convex `K`-Lipschitz function on a nonempty convex set `s`. It is continuous and preserves
every lower bound of `f` on `s`. The constant `K` may be zero. -/
public theorem ConvexOn.lipschitz_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {K : ℝ≥0} (hf : ConvexOn ℝ s f) (hs : s.Nonempty)
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) (hlip : LipschitzOnWith K f s) :
    let g (x : E) := sInf ((fun y ↦ f y + (K : ℝ) * ‖x - y‖) '' s)
    ConvexOn ℝ Set.univ g ∧ LipschitzWith K g ∧ Continuous g ∧ Set.EqOn g f s ∧
      ∀ b : ℝ, (∀ x ∈ s, b ≤ f x) → ∀ x, b ≤ g x := by
  let S (x : E) := (fun y ↦ f y + (K : ℝ) * ‖x - y‖) '' s
  let g (x : E) := sInf (S x)
  have hK₀ : (0 : ℝ) ≤ K := K.coe_nonneg
  have hS (x : E) : (S x).Nonempty := hs.image _
  have hbdd (x : E) : BddBelow (S x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact add_nonneg (hnonneg y hy) (mul_nonneg hK₀ (norm_nonneg _))
  have hupper (x : E) {y : E} (hy : y ∈ s) : g x ≤ f y + (K : ℝ) * ‖x - y‖ :=
    csInf_le (hbdd x) ⟨y, hy, rfl⟩
  have hagree : Set.EqOn g f s := by
    intro x hx
    refine le_antisymm (by simpa only [sub_self, norm_zero, mul_zero, add_zero] using hupper x hx) ?_
    apply le_csInf (hS x)
    rintro _ ⟨y, hy, rfl⟩
    simpa only [dist_eq_norm] using hlip.le_add_mul hx hy
  have hglobal : LipschitzWith K g := by
    apply LipschitzWith.of_le_add_mul K
    intro x y
    rw [← sub_le_iff_le_add]
    apply le_csInf (hS y)
    rintro _ ⟨z, hz, rfl⟩
    have htriangle : ‖x - z‖ ≤ dist x y + ‖y - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y z
    have hmul := mul_le_mul_of_nonneg_left htriangle hK₀
    rw [mul_add] at hmul
    linarith only [hupper x hz, hmul]
  have hconvex : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨_, ⟨u, hu, rfl⟩, hxu⟩ :=
      exists_lt_of_csInf_lt (hS x) (lt_add_of_pos_right (g x) hε)
    obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ :=
      exists_lt_of_csInf_lt (hS y) (lt_add_of_pos_right (g y) hε)
    have hcap := hupper (a • x + b • y) (hf.1 hu hv ha hb hab)
    have hfx := hf.2 hu hv ha hb hab
    have hsub : a • x + b • y - (a • u + b • v) = a • (x - u) + b • (y - v) := by
      simp only [smul_sub]
      abel
    rw [hsub] at hcap
    have hnorm := norm_add_le (a • (x - u)) (b • (y - v))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] at hnorm
    have hpenalty := mul_le_mul_of_nonneg_left hnorm hK₀
    simp only [smul_eq_mul] at hfx
    have hεsum : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    nlinarith only [hcap, hfx, hpenalty, mul_le_mul_of_nonneg_left hxu.le ha,
      mul_le_mul_of_nonneg_left hyv.le hb, hεsum]
  refine ⟨hconvex, hglobal, hglobal.continuous, hagree, ?_⟩
  intro b hb x
  apply le_csInf (hS x)
  rintro _ ⟨y, hy, rfl⟩
  exact (hb y hy).trans (le_add_of_nonneg_right (mul_nonneg hK₀ (norm_nonneg _)))
