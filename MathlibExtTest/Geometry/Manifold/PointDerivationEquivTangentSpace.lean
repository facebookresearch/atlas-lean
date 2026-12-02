/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
public import MathlibExt.Geometry.Manifold.PointDerivationEquivTangentSpace

@[expose] public section

open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.PointDerivationEquivTangentSpace

open PointDerivation

/-! Vector spaces: point derivations of smooth functions on `ℝ²` at a point are vectors. -/

noncomputable example (a : EuclideanSpace ℝ (Fin 2)) :
    PointDerivation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) a ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  equivTangentSpace _ _

example (a : EuclideanSpace ℝ (Fin 2)) (D : PointDerivation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) a) :
    ∃! v : EuclideanSpace ℝ (Fin 2),
      ∀ f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯,
        D f = fderiv ℝ f a v :=
  existsUnique_eq_fderiv D

/-- The derivation at `3` in the direction `1` sends `x ↦ x ^ 2` to `6`. -/
example : ofTangentSpace 𝓘(ℝ) (3 : ℝ) (1 : ℝ)
    (⟨fun x : ℝ ↦ x ^ 2, (by fun_prop : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 2).contMDiff⟩ :
      C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) = 6 := by
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) 3 (1 : ℝ) = (6 : ℝ)
  refine (DFunLike.congr_fun (mfderiv_eq_fderiv (f := fun x : ℝ ↦ x ^ 2) (x := (3 : ℝ)))
    (1 : ℝ)).trans ?_
  change fderiv ℝ (fun x : ℝ ↦ x ^ 2) 3 1 = 6
  rw [((hasDerivAt_pow 2 (3 : ℝ)).hasFDerivAt).fderiv]
  norm_num

/-- Point derivations kill constants. -/
example (D : PointDerivation 𝓘(ℝ) (0 : ℝ)) : D (ContMDiffMap.const 5) = 0 :=
  apply_const D 5

/-! A curved example: the two-sphere in `ℝ³`. -/

private theorem fact_finrank_three : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_three

noncomputable example (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    PointDerivation (𝓡 2) p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  equivTangentSpace (𝓡 2) p

example (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (D : PointDerivation (𝓡 2) p)
    (f : C^∞⟮𝓡 2, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1; ℝ⟯) :
    mfderiv (𝓡 2) 𝓘(ℝ) f p (equivTangentSpace (𝓡 2) p D) = D f :=
  mfderiv_equivTangentSpace D f

/-! Locality and differentiation in a direction also hold on manifolds with boundary. -/

example (p : Set.Icc (0 : ℝ) 1) (D : PointDerivation (𝓡∂ 1) p)
    {f g : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; ℝ⟯} (h : ⇑f =ᶠ[𝓝 p] ⇑g) : D f = D g :=
  D.apply_eq_of_eventuallyEq h

noncomputable example (p : Set.Icc (0 : ℝ) 1) :
    TangentSpace (𝓡∂ 1) p →ₗ[ℝ] PointDerivation (𝓡∂ 1) p :=
  ofTangentSpace (𝓡∂ 1) p

/-! The differential of point derivations matches `mfderiv`. -/

example (F : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (x : ℝ) (D : PointDerivation 𝓘(ℝ) x) :
    equivTangentSpace 𝓘(ℝ) (F x) (𝒅 F x D) = mfderiv 𝓘(ℝ) 𝓘(ℝ) F x (equivTangentSpace 𝓘(ℝ) x D) :=
  equivTangentSpace_hfdifferential rfl D

end MathlibExtTest.Geometry.Manifold.PointDerivationEquivTangentSpace
