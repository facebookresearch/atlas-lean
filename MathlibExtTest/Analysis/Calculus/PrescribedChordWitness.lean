/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PrescribedChordWitness
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set PrescribedChordWitness
open scoped RealInnerProductSpace

-- Jiří Lebl, Basic Analysis II, v6.3, §8.3, Exercise 8.3.15, p. 45, https://www.jirka.org/ra/.
-- Recover the gradient witness on the actual segment. The domain need not be globally convex.
example {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hu : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hd : DifferentiableOn ℝ f U)
    {p q : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ p q ⊆ U) :
    ∃ z ∈ segment ℝ p q, ⟪gradient f z, q - p⟫ = f q - f p := by
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • (q - p) ∈ segment ℝ p q := by
    simpa only [AffineMap.lineMap_apply_module', add_comm] using lineMap_mem_segment ℝ p q ht
  have hc : Continuous (fun t : ℝ => p + t • (q - p)) := by fun_prop
  obtain ⟨t, ht, he⟩ := exists_clock_witness f p (q - p) id (fun _ => 1)
    (hd.continuousOn.comp hc.continuousOn (fun t h => hseg (hm t h)))
    (fun t h => (hd _ (hseg (hm t (Ioo_subset_Icc_self h)))).differentiableAt
      (hu.mem_nhds (hseg (hm t (Ioo_subset_Icc_self h)))))
    continuousOn_id (fun t _ => hasDerivAt_id t)
  refine ⟨_, hm t (Ioo_subset_Icc_self ht), ?_⟩
  rw [inner_gradient_left]; simpa [add_sub_cancel] using he

-- For a cubic clock and a quadratic output the interior witness on [0,1] is forced to be 2/3.
example : ∃ t ∈ Ioo (0 : ℝ) 1, t = 2 / 3 ∧ 2 * t = 3 * t ^ 2 := by
  have hf (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hg (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  obtain ⟨t, ht, he⟩ := exists_clock_witness (fun s : ℝ => s ^ 2) 0 1 (fun s => s ^ 3)
    (fun s => 3 * s ^ 2) (by fun_prop) (fun s _ => (hf _).differentiableAt) (by fun_prop)
    (fun s _ => hg s)
  have H : 2 * t = 3 * t ^ 2 := by
    simpa [smul_eq_mul, (hf t).hasFDerivAt.fderiv] using he
  refine ⟨t, ht, ?_, H⟩
  rcases mul_eq_zero.mp (show t * (3 * t - 2) = 0 by nlinarith) with h | h
  · exact (ht.1.ne' h).elim
  · linarith

-- A genuine quadratic admits the midpoint on every chord; no other fixed fraction works for it.
example : (∀ p v : ℝ, (p + v) ^ 2 - p ^ 2 =
    fderiv ℝ (fun x : ℝ => x ^ 2) (p + (1 / 2 : ℝ) • v) v) ∧
    ∀ θ : ℝ, θ ≠ 1 / 2 → ¬ ∀ p v : ℝ, (p + v) ^ 2 - p ^ 2 =
      fderiv ℝ (fun x : ℝ => x ^ 2) (p + θ • v) v := by
  have h := (midpoint_iff (fun x : ℝ => x ^ 2)).mpr
    ⟨0, 0, ContinuousLinearMap.mul ℝ ℝ, fun x y => mul_comm x y, fun x => by simp [sq]⟩
  refine ⟨h.2, ?_⟩; intro θ hθ hw
  obtain ⟨a, L, he⟩ := (nonmidpoint_iff _ hθ).mp ⟨h.1, hw⟩
  have h0 := he 0; have h1 := he 1; have hn := he (-1); simp at h0 h1 hn; linarith

-- The necessity direction excludes cubics: any affine-quadratic on a line has vanishing
-- third finite difference. Here the values at 0, 1, −1 and 2 contradict that constraint.
example : ¬ (Differentiable ℝ (fun t : ℝ => t ^ 3) ∧ ∀ p v : ℝ,
    (p + v) ^ 3 - p ^ 3 = fderiv ℝ (fun t : ℝ => t ^ 3) (p + (1 / 2 : ℝ) • v) v) := by
  intro h; obtain ⟨a, L, B, -, he⟩ := (midpoint_iff _).mp h
  have h0 := he 0; have h1 := he 1; have hn := he (-1); have h2 := he (1 + 1)
  simp only [map_add, map_neg, map_zero, add_apply, neg_apply, neg_neg] at h0 hn h2
  norm_num at h0 h1 hn h2; linarith

-- Conversely a translated linear functional even admits either endpoint, or extrapolation.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (L : E →L[ℝ] ℝ)
    (p v : E) : a + L (p + v) - (a + L p) = fderiv ℝ (fun x => a + L x) (p + (2 : ℝ) • v) v :=
  ((nonmidpoint_iff _ (by norm_num : (2 : ℝ) ≠ 1 / 2)).mpr ⟨a, L, fun _ => rfl⟩).2 p v
