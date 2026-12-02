/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import MathlibExt.Geometry.Manifold.MFDeriv.VanishingDerivative

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.MFDeriv.VanishingDerivative

/-! A manifold with boundary: the interval `[0, 1]`. -/

/-- On the manifold with boundary `[0, 1]`, a differentiable real function with vanishing
derivative takes the same value at both endpoints. -/
example (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) f)
    (h0 : ∀ x, mfderiv (𝓡∂ 1) 𝓘(ℝ) f x = 0) :
    f ⟨0, by simp⟩ = f ⟨1, by simp⟩ :=
  is_const_of_mfderiv_eq_zero hf h0 _ _

/-! A manifold with corners, with values in a normed space. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]
    [IsManifold (𝓡c 2) ∞ M] [ConnectedSpace M] (f : M → EuclideanSpace ℝ (Fin 3))
    (hf : MDifferentiable (𝓡c 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f)
    (h0 : ∀ x, mfderiv (𝓡c 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x = 0) (x y : M) : f x = f y :=
  is_const_of_mfderiv_eq_zero hf h0 x y

/-! A complex manifold: the result also holds over `ℂ`. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (f : M → ℂ) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (h0 : ∀ x, mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0) :
    IsLocallyConstant f :=
  isLocallyConstant_of_mfderiv_eq_zero hf h0

/-! Without connectedness one only gets local constancy, and the open-set version applies on
each preconnected open set, such as the positive half-line in `ℝ`. -/

example (f : ℝ → ℝ) (hf : MDifferentiableOn 𝓘(ℝ) 𝓘(ℝ) f (Set.Ioi 0))
    (h0 : ∀ x ∈ Set.Ioi (0 : ℝ), mfderiv 𝓘(ℝ) 𝓘(ℝ) f x = 0) : f 1 = f 2 :=
  isOpen_Ioi.is_const_of_mfderiv_eq_zero isPreconnected_Ioi hf h0 (by norm_num) (by norm_num)

/-! A concrete instance: constant maps satisfy the hypotheses. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] (c : ℝ) :
    IsLocallyConstant (fun _ : M ↦ c) :=
  isLocallyConstant_of_mfderiv_eq_zero (I := 𝓡∂ 2) (F := ℝ) (fun _ ↦ mdifferentiableAt_const)
    fun _ ↦ mfderiv_const

/-! The converse: a locally constant map has vanishing derivative. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (f : M → ℝ) (hf : IsLocallyConstant f) (x : M) : mfderiv (𝓡 2) 𝓘(ℝ) f x = 0 :=
  hf.mfderiv_eq_zero x

end MathlibExtTest.Geometry.Manifold.MFDeriv.VanishingDerivative
