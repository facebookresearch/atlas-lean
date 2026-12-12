/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.TensorProduct.Associator
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraTensorProduct

/-!
# Consumer tests for tensor reduction

The integer dual numbers in the two tensor factors have a nonzero mixed nilpotent tensor.
Two pure tensors with different surviving scalar values exercise the comparison and its inverse.
-/

open CategoryTheory CommAlgCat
open scoped TensorProduct

private abbrev D := DualNumber ℤ
private abbrev A := CommAlgCat.of ℤ D
private abbrev Z := CommAlgCat.of ℤ ℤ
private abbrev T := CommAlgCat.of ℤ (D ⊗[ℤ] D)
private abbrev Red (B : CommAlgCat.{0} ℤ) := (reductionFunctor ℤ).obj B
private abbrev Dred := D ⧸ nilradical D
private abbrev S := CommAlgCat.of ℤ (Dred ⊗[ℤ] Dred)

private abbrev qa : D →ₐ[ℤ] Dred := ((reductionUnit ℤ).app A).hom
private abbrev qt : (D ⊗[ℤ] D) →ₐ[ℤ] Red T := ((reductionUnit ℤ).app T).hom
private abbrev qs : (Dred ⊗[ℤ] Dred) →ₐ[ℤ] Red S := ((reductionUnit ℤ).app S).hom

private def eps : D := DualNumber.eps

private theorem eps_sq : eps ^ 2 = 0 := DualNumber.eps_pow_two

private theorem eps_ne_zero : eps ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem mixed_ne_zero : (eps ⊗ₜ[ℤ] eps : D ⊗[ℤ] D) ≠ 0 := by
  intro h
  let coeff : D ⊗[ℤ] D →ₗ[ℤ] ℤ := (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (TrivSqZeroExt.sndHom ℤ ℤ) (TrivSqZeroExt.sndHom ℤ ℤ))
  have he := congrArg (fun x ↦ coeff x) h
  rw [map_zero] at he
  change (1 : ℤ) * 1 = 0 at he
  exact one_ne_zero (by simpa only [mul_one] using he)

example : eps ≠ 0 ∧ (eps ⊗ₜ[ℤ] eps : D ⊗[ℤ] D) ≠ 0 ∧
    qt (eps ⊗ₜ[ℤ] eps) = 0 := by
  refine ⟨eps_ne_zero, mixed_ne_zero, ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine mem_nilradical.mpr ⟨2, ?_⟩
  rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, ← pow_two, eps_sq, TensorProduct.zero_tmul]

private def left₂ : D := 2 + eps
private def right₃ : D := 3 + eps
private def left₄ : D := 4 + eps
private def right₅ : D := 5 + eps

private def observe : Red S ⟶ Z :=
  let aug : Dred →ₐ[ℤ] ℤ := (reductionLift (ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ))).hom
  reductionLift (ofHom (Algebra.TensorProduct.lift (S := ℤ) aug aug (fun _ _ ↦ Commute.all _ _)))

private theorem observe_tmul (a b : D) :
    observe (qs (qa a ⊗ₜ[ℤ] qa b)) = a.fst * b.fst := rfl

private theorem forward₂₃ : reductionTensorEquiv A A (qt (left₂ ⊗ₜ[ℤ] right₃)) =
    qs (qa left₂ ⊗ₜ[ℤ] qa right₃) :=
  reductionTensorEquiv_tmul A A left₂ right₃

private theorem forward₄₅ : reductionTensorEquiv A A (qt (left₄ ⊗ₜ[ℤ] right₅)) =
    qs (qa left₄ ⊗ₜ[ℤ] qa right₅) :=
  reductionTensorEquiv_tmul A A left₄ right₅

example : observe (reductionTensorEquiv A A (qt (left₂ ⊗ₜ[ℤ] right₃))) = 6 ∧
    observe (reductionTensorEquiv A A (qt (left₄ ⊗ₜ[ℤ] right₅))) = 20 := by
  rw [forward₂₃, forward₄₅, observe_tmul, observe_tmul]
  decide

private theorem inverse₂₃ : (reductionTensorEquiv A A).symm (qs (qa left₂ ⊗ₜ[ℤ] qa right₃)) =
    qt (left₂ ⊗ₜ[ℤ] right₃) :=
  reductionTensorEquiv_symm_tmul A A left₂ right₃

private theorem inverse₄₅ : (reductionTensorEquiv A A).symm (qs (qa left₄ ⊗ₜ[ℤ] qa right₅)) =
    qt (left₄ ⊗ₜ[ℤ] right₅) :=
  reductionTensorEquiv_symm_tmul A A left₄ right₅

private def observeOriginal : Red T ⟶ Z :=
  let aug := TrivSqZeroExt.fstHom ℤ ℤ ℤ
  reductionLift (ofHom (Algebra.TensorProduct.lift (S := ℤ) aug aug (fun _ _ ↦ Commute.all _ _)))

private theorem observeOriginal_tmul (a b : D) :
    observeOriginal (qt (a ⊗ₜ[ℤ] b)) = a.fst * b.fst := rfl

example : observeOriginal ((reductionTensorEquiv A A).symm (qs (qa left₂ ⊗ₜ[ℤ] qa right₃))) = 6 ∧
    observeOriginal ((reductionTensorEquiv A A).symm (qs (qa left₄ ⊗ₜ[ℤ] qa right₅))) = 20 := by
  rw [inverse₂₃, inverse₄₅, observeOriginal_tmul, observeOriginal_tmul]
  decide

example (x : Red T) : (reductionTensorIso A A).inv ((reductionTensorIso A A).hom x) = x :=
  (reductionTensorEquiv A A).symm_apply_apply x

example (x : Red S) : (reductionTensorIso A A).hom ((reductionTensorIso A A).inv x) = x :=
  (reductionTensorEquiv A A).apply_symm_apply x
