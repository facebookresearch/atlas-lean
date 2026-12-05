/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
public import MathlibExt.Geometry.Manifold.LocalDiffeomorphOfBijectiveMFDeriv

@[expose] public section

open scoped ContDiff Manifold Topology

namespace MathlibExtTest.Geometry.Manifold.LocalDiffeomorphOfBijectiveMFDeriv

/-- A real function with nonzero derivative at `x` has bijective manifold derivative there. -/
theorem bijective_mfderiv_of_hasDerivAt {f : ℝ → ℝ} {c x : ℝ} (hf : HasDerivAt f c x)
    (hc : c ≠ 0) : Function.Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) f x) := by
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  show Function.Bijective (ContinuousLinearMap.toSpanSingleton ℝ c : ℝ → ℝ)
  refine ⟨fun v w h ↦ ?_, fun w ↦ ⟨w / c, ?_⟩⟩
  · simpa [hc] using h
  · simp [hc]

theorem hasDerivAt_cubic (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + t ^ 3) (1 + 3 * x ^ 2) x := by
  have h := HasDerivAt.add (hasDerivAt_id' x) (hasDerivAt_pow 3 x)
  convert h using 1

-- The normed-space inverse function theorem, for `t ↦ t + t³` at the origin.
example : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ t + t ^ 3) 0 := by
  refine HasFDerivAt.isLocalDiffeomorphAt (f' := ContinuousLinearEquiv.refl ℝ ℝ) (by simp)
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop) ?_
  convert (hasDerivAt_cubic 0).hasFDerivAt using 1
  ext
  simp

-- The manifold theorem with a finite smoothness exponent `n = 1`.
example (x : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) (1 : ℕ∞ω) (fun t : ℝ ↦ t + t ^ 3) x :=
  IsLocalDiffeomorphAt.of_bijective_mfderiv le_rfl
    (Filter.Eventually.of_forall fun _ ↦ by
      exact (show ContDiffAt ℝ 1 (fun t : ℝ ↦ t + t ^ 3) _ by fun_prop).contMDiffAt)
    (bijective_mfderiv_of_hasDerivAt (hasDerivAt_cubic x) (by positivity))

-- The global characterisation: `t ↦ t + t³` is an analytic local diffeomorphism of `ℝ`.
example : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ω (fun t : ℝ ↦ t + t ^ 3) := by
  rw [isLocalDiffeomorph_iff_bijective_mfderiv (by simp)
    (show ContDiff ℝ ω (fun t : ℝ ↦ t + t ^ 3) by fun_prop).contMDiff]
  exact fun x ↦ bijective_mfderiv_of_hasDerivAt (hasDerivAt_cubic x) (by positivity)

-- The global characterisation with smoothness inside the equivalence.
example : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ t + t ^ 3) :=
  (isLocalDiffeomorph_iff_contMDiff_and_bijective_mfderiv (by simp)).mpr
    ⟨(show ContDiff ℝ ∞ (fun t : ℝ ↦ t + t ^ 3) by fun_prop).contMDiff,
      fun x ↦ bijective_mfderiv_of_hasDerivAt (hasDerivAt_cubic x) (by positivity)⟩

-- For a finite exponent, smoothness at the point alone suffices.
example (x : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) (2 : ℕ∞ω) (fun t : ℝ ↦ t + t ^ 3) x := by
  have hb := bijective_mfderiv_of_hasDerivAt (hasDerivAt_cubic x) (by positivity)
  let A : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t + t ^ 3) x
  have hA : A.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hb.1)
      (LinearMap.range_eq_top.mpr hb.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact IsLocalDiffeomorphAt.of_contMDiffAt_of_isInvertible_mfderiv (by simp) (by simp)
    (show ContDiffAt ℝ 2 (fun t : ℝ ↦ t + t ^ 3) x by fun_prop).contMDiffAt hA

-- A complex example: the exponential is a holomorphic local diffeomorphism at `0`.
example : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω Complex.exp 0 := by
  refine HasFDerivAt.isLocalDiffeomorphAt (f' := ContinuousLinearEquiv.refl ℂ ℂ) (by simp)
    (Filter.Eventually.of_forall fun _ ↦ Complex.contDiff_exp.contDiffAt) ?_
  convert (Complex.hasDerivAt_exp 0).hasFDerivAt using 1
  ext
  simp

-- A genuine manifold: the identity of the unit sphere in `ℝ³`, with its charts in `𝓡 2`.
example (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ω
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p :=
  IsLocalDiffeomorphAt.of_bijective_mfderiv (by simp) (Filter.Eventually.of_forall fun _ ↦
    contMDiffAt_id) (by rw [mfderiv_id]; exact Function.bijective_id)

-- In equal dimensions, an injective derivative suffices.
example : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ 2 * t) :=
  IsLocalDiffeomorph.of_injective_mfderiv rfl (by simp)
    (show ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * t) by fun_prop).contMDiff
    fun x ↦ (bijective_mfderiv_of_hasDerivAt
      (by simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id x)) two_ne_zero).1

-- In equal dimensions, a surjective derivative suffices.
example : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ 2 * t) :=
  IsLocalDiffeomorph.of_surjective_mfderiv rfl (by simp)
    (show ContDiff ℝ ∞ (fun t : ℝ ↦ 2 * t) by fun_prop).contMDiff
    fun x ↦ (bijective_mfderiv_of_hasDerivAt
      (by simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id x)) two_ne_zero).2

-- Edge case, exercising the converse direction of the characterisation: `t ↦ t³` is smooth but
-- its derivative vanishes at `0`, so it is not a local diffeomorphism there.
example : ¬ IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ t ^ 3) 0 := by
  rw [isLocalDiffeomorphAt_iff_eventually_contMDiffAt_and_isInvertible_mfderiv (by simp)]
  rintro ⟨-, A, hA⟩
  have h0 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
    rw [mfderiv_eq_fderiv, (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv]
    ext
    simp
  have h1 : ∀ v : ℝ, A v = 0 := fun v ↦ by
    have h := congrArg (fun L ↦ L v) (hA.trans h0)
    exact h
  exact one_ne_zero (α := ℝ) (A.injective ((h1 1).trans (map_zero A).symm))

-- Germ invariance: `|t|` agrees with the identity near `1`.
example : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ |t|) 1 := by
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) (∞ : ℕ∞ω) (fun t : ℝ ↦ t) 1 :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ (∞ : ℕ∞ω)).isLocalDiffeomorph 1
  refine hid.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact abs_of_pos ht

end MathlibExtTest.Geometry.Manifold.LocalDiffeomorphOfBijectiveMFDeriv
