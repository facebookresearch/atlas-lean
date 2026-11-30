/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientIsomorphisms
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Lie compatibility of tensor products of quotient coefficients

The two actual tensor inclusion ranges form a Lie submodule of M tensor N. The kernel of
the tensor quotient projection is their sum, using native right exactness. The native linear
quotient tensor equivalence is equivariant for the diagonal Lie actions. Its formula on pure
represented coefficients determines both directions, without any flatness hypothesis.
-/

@[expose] public section
noncomputable section

universe u v w w' w'' w3

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The tensor quotient relations are the two native equivariant tensor inclusion ranges. -/
def quotientRelations (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    LieSubmodule R L (M ⊗[R] N) :=
  (map S.incl (LieModuleHom.id : N →ₗ⁅R,L⁆ N)).range ⊔
    (map (LieModuleHom.id : M →ₗ⁅R,L⁆ M) T.incl).range

/-- Their underlying submodule is exactly the native linear tensor quotient relation sum. -/
theorem quotientRelations_toSubmodule (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    (quotientRelations S T).toSubmodule =
      LinearMap.range (TensorProduct.map S.toSubmodule.subtype (LinearMap.id : N →ₗ[R] N)) ⊔
        LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[R] M) T.toSubmodule.subtype) :=
  rfl

/-- The actual quotient projections induce an equivariant map of tensor coefficients. -/
def quotientProjection (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    M ⊗[R] N →ₗ⁅R,L⁆ (M ⧸ S) ⊗[R] (N ⧸ T) :=
  map (LieSubmodule.Quotient.mk' S) (LieSubmodule.Quotient.mk' T)

/-- The tensor projection sends a pure vector to its two actual quotient classes. -/
theorem quotientProjection_tmul (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (m : M) (n : N) :
    quotientProjection S T (m ⊗ₜ[R] n) =
      LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n := rfl

/-- The tensor quotient projection is surjective by native tensor right exactness. -/
theorem quotientProjection_surjective (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    Function.Surjective (quotientProjection S T) := by
  change Function.Surjective (TensorProduct.map S.toSubmodule.mkQ T.toSubmodule.mkQ)
  exact TensorProduct.map_surjective (Submodule.mkQ_surjective S.toSubmodule)
    (Submodule.mkQ_surjective T.toSubmodule)

/-- The exact tensor quotient kernel is the actual sum of the two Lie inclusion ranges. -/
theorem quotientProjection_ker (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    (quotientProjection S T).ker = quotientRelations S T := by
  apply LieSubmodule.toSubmodule_injective
  change (TensorProduct.map S.toSubmodule.mkQ T.toSubmodule.mkQ).ker = _
  rw [quotientRelations_toSubmodule]
  have h : (TensorProduct.map S.toSubmodule.mkQ T.toSubmodule.mkQ).ker =
      LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[R] M) T.toSubmodule.subtype) ⊔
        LinearMap.range (TensorProduct.map S.toSubmodule.subtype (LinearMap.id : N →ₗ[R] N)) :=
    TensorProduct.map_ker
      (LinearMap.exact_subtype_mkQ S.toSubmodule) (Submodule.mkQ_surjective S.toSubmodule)
      (LinearMap.exact_subtype_mkQ T.toSubmodule) (Submodule.mkQ_surjective T.toSubmodule)
  exact h.trans (sup_comm _ _)

/-- The native quotient tensor equivalence is a genuine equivalence of Lie coefficient modules. -/
def quotientTensorEquiv (S : LieSubmodule R L M) (T : LieSubmodule R L N) :
    ((M ⧸ S) ⊗[R] (N ⧸ T)) ≃ₗ⁅R,L⁆ (M ⊗[R] N) ⧸ quotientRelations S T := by
  let W : Submodule R (M ⊗[R] N) :=
    LinearMap.range (TensorProduct.map S.toSubmodule.subtype (LinearMap.id : N →ₗ[R] N)) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[R] M) T.toSubmodule.subtype)
  let e : ((M ⧸ S) ⊗[R] (N ⧸ T)) ≃ₗ[R] (M ⊗[R] N) ⧸ quotientRelations S T :=
    (TensorProduct.quotientTensorQuotientEquiv S.toSubmodule T.toSubmodule).trans
      (Submodule.quotEquivOfEq W (quotientRelations S T).toSubmodule
        (quotientRelations_toSubmodule S T).symm)
  have he (m : M) (n : N) :
      e (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n) =
        LieSubmodule.Quotient.mk' (quotientRelations S T) (m ⊗ₜ[R] n) := by
    change ((TensorProduct.quotientTensorQuotientEquiv S.toSubmodule T.toSubmodule).trans
      (Submodule.quotEquivOfEq W (quotientRelations S T).toSubmodule
        (quotientRelations_toSubmodule S T).symm))
          (Submodule.Quotient.mk m ⊗ₜ[R] Submodule.Quotient.mk n) = _
    rw [LinearEquiv.trans_apply,
      TensorProduct.quotientTensorQuotientEquiv_apply_tmul_mk_tmul_mk,
      Submodule.quotEquivOfEq_mk]
    rfl
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x q
        change e ⁅x, q⁆ = ⁅x, e q⁆
        induction q using TensorProduct.induction_on with
        | zero => simp only [lie_zero, map_zero]
        | tmul qm qn =>
          obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
          obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
          rw [lie_tmul_right, map_add]
          change e (LieSubmodule.Quotient.mk' S ⁅x, m⁆ ⊗ₜ[R]
              LieSubmodule.Quotient.mk' T n) +
            e (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T ⁅x, n⁆) =
              ⁅x, e (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n)⁆
          rw [he, he, he]
          rw [← (LieSubmodule.Quotient.mk' (quotientRelations S T)).map_lie,
            lie_tmul_right, map_add]
        | add q r hq hr =>
          rw [lie_add, map_add, map_add, hq, hr, lie_add] }

/-- The Lie tensor quotient equivalence retains each pure represented coefficient. -/
theorem quotientTensorEquiv_tmul_mk (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (m : M) (n : N) :
    quotientTensorEquiv S T
        (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n) =
      LieSubmodule.Quotient.mk' (quotientRelations S T) (m ⊗ₜ[R] n) := by
  change ((TensorProduct.quotientTensorQuotientEquiv S.toSubmodule T.toSubmodule).trans
    (Submodule.quotEquivOfEq _ (quotientRelations S T).toSubmodule
      (quotientRelations_toSubmodule S T).symm))
        (Submodule.Quotient.mk m ⊗ₜ[R] Submodule.Quotient.mk n) = _
  rw [LinearEquiv.trans_apply,
    TensorProduct.quotientTensorQuotientEquiv_apply_tmul_mk_tmul_mk, Submodule.quotEquivOfEq_mk]
  rfl

/-- The inverse tensor comparison retains the two actual quotient classes of a pure vector. -/
theorem quotientTensorEquiv_symm_mk_tmul (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (m : M) (n : N) :
    (quotientTensorEquiv S T).symm
        (LieSubmodule.Quotient.mk' (quotientRelations S T) (m ⊗ₜ[R] n)) =
      LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n :=
  (quotientTensorEquiv S T).symm_apply_eq.mpr (quotientTensorEquiv_tmul_mk S T m n).symm

end TensorProduct.LieModule
