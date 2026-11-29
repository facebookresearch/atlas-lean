/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Tensor module actions through a bialgebra coproduct

Two R-algebra representations of a bialgebra A act on the two factors of M ⊗_R N. Native
endomorphism tensor maps commute, so the tensor algebra lift combines them. Composing with
the actual coproduct gives an A-module action. A primitive element acts by the sum of its two
factor actions. The semiring and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section

universe u v w w'

open scoped TensorProduct

namespace Bialgebra

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A]
  {M : Type w} [AddCommMonoid M] [Module R M]
  {N : Type w'} [AddCommMonoid N] [Module R N]

section Operators

variable [Algebra R A]

/-- Combine the commuting factor representations through the native tensor algebra lift. -/
def tensorOperator (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    A ⊗[R] A →ₐ[R] Module.End R (M ⊗[R] N) :=
  Algebra.TensorProduct.lift ((Module.End.rTensorAlgHom R M N).comp ρ)
    ((Module.End.lTensorAlgHom R N M).comp σ) (by
      intro a b
      change ((ρ a).rTensor N).comp ((σ b).lTensor M) =
        ((σ b).lTensor M).comp ((ρ a).rTensor N)
      exact (LinearMap.rTensor_comp_lTensor M (ρ a) (σ b)).trans
        (LinearMap.lTensor_comp_rTensor M (ρ a) (σ b)).symm)

/-- A pure tensor of operators applies the two factor actions in their original order. -/
theorem tensorOperator_tmul (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    (a b : A) (m : M) (n : N) :
    tensorOperator ρ σ (a ⊗ₜ[R] b) (m ⊗ₜ[R] n) = ρ a m ⊗ₜ[R] σ b n := by
  rw [tensorOperator, Algebra.TensorProduct.lift_tmul]
  change ((ρ a).rTensor N) (((σ b).lTensor M) (m ⊗ₜ[R] n)) = _
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

end Operators

variable [Bialgebra R A]

/-- The coproduct defines the tensor representation of a bialgebra. -/
def tensorRepresentation (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    A →ₐ[R] Module.End R (M ⊗[R] N) :=
  (tensorOperator ρ σ).comp (Bialgebra.comulAlgHom R A)

/-- A primitive element acts by its two factor operators. -/
theorem tensorRepresentation_primitive
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    {a : A} (ha : Bialgebra.IsPrimitiveElem R a) (m : M) (n : N) :
    tensorRepresentation ρ σ a (m ⊗ₜ[R] n) =
      ρ a m ⊗ₜ[R] n + m ⊗ₜ[R] σ a n := by
  change tensorOperator ρ σ (Coalgebra.comul (R := R) a) (m ⊗ₜ[R] n) = _
  rw [(Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul (R := R)).mp ha,
    map_add, LinearMap.add_apply, tensorOperator_tmul, tensorOperator_tmul, map_one, map_one]
  change m ⊗ₜ[R] σ a n + ρ a m ⊗ₜ[R] n = ρ a m ⊗ₜ[R] n + m ⊗ₜ[R] σ a n
  exact add_comm _ _

/-- Pull back the native endomorphism-module action to the tensor representation. -/
@[instance_reducible]
def tensorModule (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    Module A (M ⊗[R] N) :=
  Module.compHom (M ⊗[R] N) (tensorRepresentation ρ σ).toRingHom

/-- The tensor module retains its original ground-scalar action. -/
theorem tensorModule_algebraMap
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N)
    (r : R) (t : M ⊗[R] N) :
    letI := tensorModule ρ σ
    (algebraMap R A r) • t = r • t := by
  change tensorRepresentation ρ σ (algebraMap R A r) t = r • t
  rw [(tensorRepresentation ρ σ).commutes]
  rfl

/-- The tensor representation is compatible with the original scalar tower. -/
def tensorModuleScalarTower
    (ρ : A →ₐ[R] Module.End R M) (σ : A →ₐ[R] Module.End R N) :
    letI := tensorModule ρ σ
    IsScalarTower R A (M ⊗[R] N) := by
  letI := tensorModule ρ σ
  exact
    { smul_assoc := by
        intro r a t
        change tensorRepresentation ρ σ (r • a) t = r • tensorRepresentation ρ σ a t
        rw [map_smul, LinearMap.smul_apply] }

end Bialgebra
