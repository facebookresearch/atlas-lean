/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Hopf actions on coefficient Hom modules

Postcomposition by a target representation and precomposition through the antipode of a
source representation commute. Their native tensor-algebra lift composed with the actual
coproduct gives a Hopf-module action on Hom_R(M,N). Primitive operators act by target action
minus source precomposition. Scalar, algebra and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section

universe u v w w'

open scoped TensorProduct

namespace HopfAlgebra

variable {R : Type u} [CommRing R]
  {M : Type w} [AddCommGroup M] [Module R M]
  {N : Type w'} [AddCommGroup N] [Module R N]

private def homPostcomp : Module.End R N →ₐ[R] Module.End R (M →ₗ[R] N) :=
  AlgHom.ofLinearMap (LinearMap.llcomp R M N N)
    (by apply LinearMap.ext; intro f; apply LinearMap.ext; intro m; rfl)
    (by intro a b; apply LinearMap.ext; intro f; apply LinearMap.ext; intro m; rfl)

private def homPrecomp : (Module.End R M)ᵐᵒᵖ →ₐ[R] Module.End R (M →ₗ[R] N) :=
  AlgHom.ofLinearMap (((LinearMap.llcomp R M M N).flip).comp
    (MulOpposite.opLinearEquiv R : Module.End R M ≃ₗ[R] (Module.End R M)ᵐᵒᵖ).symm.toLinearMap)
    (by apply LinearMap.ext; intro f; apply LinearMap.ext; intro m; rfl)
    (by intro a b; apply LinearMap.ext; intro f; apply LinearMap.ext; intro m; rfl)

variable {A : Type v} [Ring A] [HopfAlgebra R A]

/-- Combine target postcomposition and antipode-source precomposition as actual operators. -/
def homOperator (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    A ⊗[R] A →ₐ[R] Module.End R (M →ₗ[R] N) :=
  Algebra.TensorProduct.lift ((homPostcomp (R := R) (M := M) (N := N)).comp σ)
    ((homPrecomp (R := R) (M := M) (N := N)).comp
      (ρ.op.comp (HopfAlgebra.antipodeAlgHomOp R A))) (by
      intro a b
      change (homPostcomp (σ a)).comp
          (homPrecomp (ρ.op (HopfAlgebra.antipodeAlgHomOp R A b))) =
        (homPrecomp (ρ.op (HopfAlgebra.antipodeAlgHomOp R A b))).comp (homPostcomp (σ a))
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro m
      rfl)

/-- A pure coproduct term postcomposes by its first factor and precomposes through its second. -/
theorem homOperator_tmul
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    (a b : A) (f : M →ₗ[R] N) (m : M) :
    homOperator ρ σ (a ⊗ₜ[R] b) f m = σ a (f (ρ (HopfAlgebra.antipode R b) m)) := by
  rw [homOperator, Algebra.TensorProduct.lift_tmul] <;> rfl

/-- The Hopf coproduct gives the complete Hom-module representation. -/
def homRepresentation (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    A →ₐ[R] Module.End R (M →ₗ[R] N) :=
  (homOperator ρ σ).comp (Bialgebra.comulAlgHom R A)

/-- Primitive Hopf operators act by the target operator minus source precomposition. -/
theorem homRepresentation_primitive
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    {a : A} (ha : Bialgebra.IsPrimitiveElem R a) (f : M →ₗ[R] N) (m : M) :
    homRepresentation ρ σ a f m = σ a (f m) - f (ρ a m) := by
  change homOperator ρ σ (Coalgebra.comul (R := R) a) f m = _
  rw [ha.comul_eq_tmul_add_tmul, map_add, LinearMap.add_apply, LinearMap.add_apply,
    homOperator_tmul, homOperator_tmul, ha.antipode_eq_neg, HopfAlgebra.antipode_one,
    map_one, map_one, map_neg, LinearMap.neg_apply, map_neg]
  change -f (ρ a m) + σ a (f m) = σ a (f m) - f (ρ a m)
  simp only [sub_eq_add_neg, add_comm]

/-- The actual Hom representation supplies a module structure on its coefficient carrier. -/
@[instance_reducible]
def homModule (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    Module A (M →ₗ[R] N) :=
  Module.compHom (M →ₗ[R] N) (homRepresentation ρ σ).toRingHom

/-- This module keeps the original ground-linear scalar action. -/
theorem homModule_algebraMap
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    (r : R) (f : M →ₗ[R] N) :
    letI := homModule ρ σ
    (algebraMap R A r) • f = r • f := by
  change homRepresentation ρ σ (algebraMap R A r) f = r • f
  rw [(homRepresentation ρ σ).commutes]
  rfl

/-- The Hom action is compatible with its original scalar tower. -/
def homModuleScalarTower
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    letI := homModule ρ σ
    IsScalarTower R A (M →ₗ[R] N) := by
  letI := homModule ρ σ
  exact
    { smul_assoc := by
        intro r a f
        change homRepresentation ρ σ (r • a) f = r • homRepresentation ρ σ a f
        rw [map_smul, LinearMap.smul_apply] }

end HopfAlgebra
