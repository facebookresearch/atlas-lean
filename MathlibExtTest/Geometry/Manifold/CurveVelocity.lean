/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Instances.Sphere
public import MathlibExt.Geometry.Manifold.CurveVelocity

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.CurveVelocity

-- A tangent vector of the plane `ℝ²` is the velocity of a smooth curve through the given point.
example (p v : EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ ∧ γ 0 = p ∧
      mfderiv 𝓘(ℝ) (𝓡 2) γ 0 (1 : ℝ) = v :=
  exists_contMDiff_curve_mfderiv_eq (by simp) p v

-- On the unit sphere in `ℝ³`, every tangent vector is the velocity of an analytic curve.
example (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) :
    ∃ γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContMDiff 𝓘(ℝ) (𝓡 2) ω γ ∧
      γ 0 = p ∧ mfderiv 𝓘(ℝ) (𝓡 2) γ 0 (1 : ℝ) = v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact exists_contMDiff_curve_mfderiv_eq le_top p v

-- Edge case: the zero vector is the velocity of a `C^1` curve through `p`.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) :
    ∃ γ : ℝ → E, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) 1 γ ∧ γ 0 = p ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ) = (0 : E) :=
  exists_contMDiff_curve_mfderiv_eq le_rfl p 0

end MathlibExtTest.Geometry.Manifold.CurveVelocity
