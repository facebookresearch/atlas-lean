/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.StrictSecantDerivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Abs

open Set Metric Filter Polynomial StrictSecantDerivative
open scoped Topology Polynomial

-- Jiří Lebl, Basic Analysis II, v6.3, §10.7, Exercise 10.7.3, p. 137, https://www.jirka.org/ra/.
-- The derivative tolerance set is open in the ambient space, not just relatively open in U.
example (n : ℕ) {U : Set (Fin n → ℝ)} (hu : IsOpen U) {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : ContDiffOn ℝ 1 g U) (x : Fin n → ℝ) (c : ℝ) :
    IsOpen {y ∈ U | ‖fderiv ℝ g x - fderiv ℝ g y‖ < c} := by
  have h := hg.continuousOn_fderiv_of_isOpen hu le_rfl
  exact (continuousOn_const.sub h).norm.isOpen_inter_preimage hu isOpen_Iio

private abbrev parabola : Set (ℝ × ℝ) := {z | z.2 = z.1 ^ 2}

-- The exceptional set can be an entire parabola: a nonconstant line cannot lie in it.
private theorem parabola_chord (x y : ℝ × ℝ) (hxy : x ≠ y) :
    (Ioo (0 : ℝ) 1 ∩ (AffineMap.lineMap x y : ℝ → ℝ × ℝ) ⁻¹' parabola).Countable := by
  let L (a b : ℝ) : ℝ[X] := C a + X * C (b - a)
  let P := L x.2 y.2 - (L x.1 y.1) ^ 2
  have val (t : ℝ) : P.eval t = x.2 + t * (y.2 - x.2) - (x.1 + t * (y.1 - x.1)) ^ 2 := by
    simp [P, L]
  have hP : P ≠ 0 := by
    intro he
    have h₀ := val 0; have h₁ := val 1; have hm := val (-1)
    simp only [he, eval_zero] at h₀ h₁ hm
    have hsq : (x.1 - y.1) ^ 2 = 0 := by nlinarith only [h₀, h₁, hm]
    have hx : x.1 = y.1 := by nlinarith only [hsq]
    rw [hx] at h₀ h₁
    exact hxy (Prod.ext hx (by nlinarith only [h₀, h₁]))
  apply (finite_setOfPred_isRoot hP).countable.mono
  intro t ht; change P.eval t = 0; rw [val]
  have h := ht.2
  change (AffineMap.lineMap x y t).2 = (AffineMap.lineMap x y t).1 ^ 2 at h
  rw [AffineMap.lineMap_apply_module] at h
  change (1 - t) * x.2 + t * y.2 = ((1 - t) * x.1 + t * y.1) ^ 2 at h
  linear_combination h

-- No derivative is assumed anywhere on the parabola; all secants, including ones through it,
-- nevertheless vanish when the derivative vanishes elsewhere.
example {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ z ∉ parabola, HasFDerivAt f (0 : (ℝ × ℝ) →L[ℝ] ℝ) z) (x y : ℝ × ℝ) : f x = f y := by
  have h := (bound_iff (U := univ) (B := parabola) isOpen_univ convex_univ hf.continuousOn
    (fun a _ b _ hab => parabola_chord a b hab) (fun z hz => hd z hz.2) 0 0).mpr (by simp)
  simpa using h.dist_le_mul x trivial y trivial

-- Bounded slopes alone do not give a strict derivative: the two sides of |x| have no common
-- operator limit at zero, regardless of the value assigned to the slope field at zero.
example (A : ℝ →L[ℝ] ℝ) : ¬ Tendsto
    (fun t : ℝ => ContinuousLinearMap.toSpanSingleton ℝ (SignType.sign t : ℝ))
    (𝓝[({0} : Set ℝ)ᶜ] 0) (𝓝 A) := by
  intro h
  apply not_differentiableAt_abs_zero
  apply HasStrictFDerivAt.differentiableAt (f' := A)
  refine (strict_iff (U := univ) (B := {0}) univ_mem continuous_abs.continuousOn
    (fun x y hxy _ => ((countable_singleton (0 : ℝ)).preimage
      (AffineMap.lineMap_injective ℝ hxy)).mono inter_subset_right) ?_ A).mpr h
  intro t ht
  exact (hasDerivAt_abs (by simpa using ht.2)).hasFDerivAt
