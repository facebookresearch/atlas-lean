/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.QuadraticSupportThresholds
import MathlibExt.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology

-- Lebl's open-interval exercise: a positive lower coefficient supplies actual strict growth.
example {f : ℝ → ℝ} {l a r d : ℝ} (ha : a ∈ Ioo l r) (hf : DifferentiableOn ℝ f (Ioo l r))
    (h₁ : deriv f a = 0) (h₂ : HasDerivAt (deriv f) d a) (hd : 0 < d) :
    IsStrictLocalMin f a := by
  have hl : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    exact (hf x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  obtain ⟨k, hk, hpos, -⟩ :=
    (Real.isLUB_isGLB_tangent_quadratic_coefficients hl h₂).1.exists_between (half_pos hd)
  have hbound : ∀ᶠ x in 𝓝 a, f a + k * (x - a) ^ 2 ≤ f x := by simpa [h₁] using hk
  filter_upwards [hbound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hb hx
  exact (lt_add_of_pos_right _ (mul_pos hpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)))).trans_le hb

-- For a quadratic at a noncritical point, the common threshold is attained on both sides.
example : let f := fun x : ℝ => x ^ 2
    let Q := fun k x : ℝ => f 1 + deriv f 1 * (x - 1) + k * (x - 1) ^ 2
    IsLUB {k : ℝ | ∀ᶠ x in 𝓝 1, Q k x ≤ f x} 1 ∧
    IsGLB {k : ℝ | ∀ᶠ x in 𝓝 1, f x ≤ Q k x} 1 ∧ ∀ x, Q 1 x = f x := by
  intro f Q
  have he : deriv f = fun x : ℝ => 2 * x := by
    funext x; simp [f]
  have h₂ : HasDerivAt (deriv f) 2 1 := by
    rw [he]; simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
  obtain ⟨hL, hU⟩ := Real.isLUB_isGLB_tangent_quadratic_coefficients (f := f)
    (Eventually.of_forall fun x => (hasDerivAt_pow 2 x).differentiableAt) h₂
  refine ⟨by convert hL using 1; norm_num, by convert hU using 1; norm_num, fun x => ?_⟩
  dsimp [Q]; rw [he]; dsimp [f]; ring

-- For the cubic at zero the common threshold is zero, but its tangent line lies on neither side.
example : let f := fun x : ℝ => x ^ 3
    IsLUB {k : ℝ | ∀ᶠ x in 𝓝 0, k * x ^ 2 ≤ f x} 0 ∧
    IsGLB {k : ℝ | ∀ᶠ x in 𝓝 0, f x ≤ k * x ^ 2} 0 ∧
      ¬ (∀ᶠ x in 𝓝 0, 0 ≤ f x) ∧ ¬ (∀ᶠ x in 𝓝 0, f x ≤ 0) := by
  intro f
  have he : deriv f = fun x : ℝ => 3 * x ^ 2 := by
    funext x; simp [f]
  have h₂ : HasDerivAt (deriv f) 0 0 := by
    rw [he]; simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
  have h := Real.isLUB_isGLB_tangent_quadratic_coefficients (f := f)
    (Eventually.of_forall fun x => (hasDerivAt_pow 3 x).differentiableAt) h₂
  have h₀ : deriv f 0 = 0 := by simp [he]
  simp only [show f 0 = 0 by norm_num [f], h₀, zero_mul, add_zero, zero_add, sub_zero,
    zero_div] at h
  refine ⟨h.1, h.2, fun hl => ?_, fun hu => ?_⟩
  · have hneg : ∀ᶠ x : ℝ in 𝓝[<] 0, x < 0 := self_mem_nhdsWithin
    obtain ⟨x, hx, hle⟩ := (hneg.and (hl.filter_mono nhdsWithin_le_nhds)).exists
    exact (not_le_of_gt ((by decide : Odd 3).pow_neg hx)) hle
  · have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨x, hx, hle⟩ := (hpos.and (hu.filter_mono nhdsWithin_le_nhds)).exists
    exact (not_le_of_gt (pow_pos hx 3)) hle
