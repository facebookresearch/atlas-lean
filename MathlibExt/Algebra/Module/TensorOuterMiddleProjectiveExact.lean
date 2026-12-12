/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Module.TensorOuterMiddleNaturality
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Flat.Basic

/-!
# Projectivity and exact coefficient sequences for the outer action

The enveloping coordinate identifies the outer module with extension of scalars
along `k → A ⊗[k] Aᵐᵒᵖ`. Projectivity over `k` therefore passes to the enveloping
module. Coefficient maps retain the corresponding scalar-extension maps.

Flatness of the enveloping algebra over `k` preserves injectivity. Over a
commutative ring it also preserves exact coefficient sequences. Surjectivity
is preserved over a commutative semiring.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace TensorProduct.OuterMiddleAction

universe u vA wV wW wU

variable (k : Type u) (A : Type vA)

section Semiring

variable [CommSemiring k] [Semiring A] [Algebra k A]
variable {V : Type wV} [AddCommMonoid V] [Module k V]
variable {W : Type wW} [AddCommMonoid W] [Module k W]

/-- Extension of scalars carries projectivity of the middle semimodule to
projectivity of the outer module over the enveloping algebra. -/
theorem outerModule_projective [Module.Projective k V] :
    letI := outerModule k A V
    Module.Projective (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] (V ⊗[k] A)) := by
  letI := outerModule k A V
  let e : A ⊗[k] (V ⊗[k] A) ≃ₗ[A ⊗[k] Aᵐᵒᵖ] (A ⊗[k] Aᵐᵒᵖ) ⊗[k] V :=
    { toFun := TensorPower.outerTensorCoordinate k A V
      invFun := (TensorPower.outerTensorCoordinate k A V).symm
      left_inv := fun y => (TensorPower.outerTensorCoordinate k A V).symm_apply_apply y
      right_inv := fun y => (TensorPower.outerTensorCoordinate k A V).apply_symm_apply y
      map_add' := fun x y => (TensorPower.outerTensorCoordinate k A V).map_add x y
      map_smul' := fun z y => coordinate_smul z y }
  haveI : Module.Projective (A ⊗[k] Aᵐᵒᵖ) ((A ⊗[k] Aᵐᵒᵖ) ⊗[k] V) :=
    inferInstance
  exact Module.Projective.of_equiv' e.symm

/-- A flat enveloping algebra preserves injective coefficient maps. -/
theorem coefficientMap_injective [Module.Flat k (A ⊗[k] Aᵐᵒᵖ)]
    (f : V →ₗ[k] W) (hf : Function.Injective f) :
    Function.Injective (coefficientMap (AlgHom.id k A) f) := by
  intro x y hxy
  apply (TensorPower.outerTensorCoordinate k A V).injective
  apply Module.Flat.lTensor_preserves_injective_linearMap
    (M := A ⊗[k] Aᵐᵒᵖ) f hf
  change f.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A V x) =
    f.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A V y)
  rw [← coefficientMap_coordinate_baseChange f x,
    ← coefficientMap_coordinate_baseChange f y]
  exact congrArg (TensorPower.outerTensorCoordinate k A W) hxy

/-- A surjective coefficient map gives a surjective map of outer modules. -/
theorem coefficientMap_surjective (f : V →ₗ[k] W) (hf : Function.Surjective f) :
    Function.Surjective (coefficientMap (AlgHom.id k A) f) := by
  intro y
  obtain ⟨x, hx⟩ :=
    LinearMap.lTensor_surjective (A ⊗[k] Aᵐᵒᵖ) hf (TensorPower.outerTensorCoordinate k A W y)
  refine ⟨(TensorPower.outerTensorCoordinate k A V).symm x, (TensorPower.outerTensorCoordinate k A W).injective ?_⟩
  rw [coefficientMap_coordinate_baseChange, LinearEquiv.apply_symm_apply]
  exact hx

end Semiring

section Ring

variable [CommRing k] [Semiring A] [Algebra k A]
variable {V : Type wV} [AddCommGroup V] [Module k V]
variable {W : Type wW} [AddCommGroup W] [Module k W]
variable {U : Type wU} [AddCommGroup U] [Module k U]

/-- Tensoring an exact coefficient sequence with a flat enveloping algebra
preserves exactness of its outer coefficient maps. -/
theorem coefficientMap_exact [Module.Flat k (A ⊗[k] Aᵐᵒᵖ)]
    (f : V →ₗ[k] W) (g : W →ₗ[k] U) (hfg : Function.Exact f g) :
    Function.Exact (coefficientMap (AlgHom.id k A) f)
      (coefficientMap (AlgHom.id k A) g) := by
  letI : AddCommGroup (A ⊗[k] Aᵐᵒᵖ) :=
    Module.addCommMonoidToAddCommGroup k
  have hTensor := Module.Flat.lTensor_exact (A ⊗[k] Aᵐᵒᵖ) hfg
  have h12 :
      (f.lTensor (A ⊗[k] Aᵐᵒᵖ)).comp (TensorPower.outerTensorCoordinate k A V).toLinearMap =
        (TensorPower.outerTensorCoordinate k A W).toLinearMap.comp (coefficientMap (AlgHom.id k A) f) := by
    apply LinearMap.ext
    intro x
    change f.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A V x) =
      TensorPower.outerTensorCoordinate k A W (coefficientMap (AlgHom.id k A) f x)
    exact (coefficientMap_coordinate_baseChange f x).symm
  have h23 :
      (g.lTensor (A ⊗[k] Aᵐᵒᵖ)).comp (TensorPower.outerTensorCoordinate k A W).toLinearMap =
        (TensorPower.outerTensorCoordinate k A U).toLinearMap.comp (coefficientMap (AlgHom.id k A) g) := by
    apply LinearMap.ext
    intro x
    change g.baseChange (A ⊗[k] Aᵐᵒᵖ) (TensorPower.outerTensorCoordinate k A W x) =
      TensorPower.outerTensorCoordinate k A U (coefficientMap (AlgHom.id k A) g x)
    exact (coefficientMap_coordinate_baseChange g x).symm
  exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (coefficientMap (AlgHom.id k A) f) (coefficientMap (AlgHom.id k A) g)
    (f.lTensor (A ⊗[k] Aᵐᵒᵖ)) (g.lTensor (A ⊗[k] Aᵐᵒᵖ))
    (TensorPower.outerTensorCoordinate k A V).toLinearMap (TensorPower.outerTensorCoordinate k A W).toLinearMap
    (TensorPower.outerTensorCoordinate k A U).toLinearMap h12 h23
    (TensorPower.outerTensorCoordinate k A V).surjective
    ⟨(TensorPower.outerTensorCoordinate k A W).injective, (TensorPower.outerTensorCoordinate k A W).surjective⟩
    (TensorPower.outerTensorCoordinate k A U).injective).mpr hTensor

end Ring

end TensorProduct.OuterMiddleAction
