/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Basis.Fin

open scoped DualNumber TensorProduct

noncomputable section

namespace FunctionEvaluationTest

private abbrev S : Subalgebra ℤ (Bool → ℤ) := ⊤

private def leftIndicator : S := ⟨fun x ↦ if x then 0 else 1, trivial⟩
private def rightIndicator : S := ⟨fun x ↦ if x then 1 else 0, trivial⟩

private def dualOfPair : (ℤ × ℤ) ≃ₗ[ℤ] ℤ[ε] where
  toFun p := (p : TrivSqZeroExt ℤ ℤ)
  invFun z := (z.fst, z.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dualBasis : Module.Basis (Fin 2) ℤ ℤ[ε] :=
  (Module.Basis.finTwoProd ℤ).map dualOfPair

@[simp] private theorem dualBasis_zero : dualBasis 0 = 1 := by
  simp [dualBasis, dualOfPair]
  rfl

@[simp] private theorem dualBasis_one : dualBasis 1 = ε := by
  simp [dualBasis, dualOfPair]
  rfl

private def sectionTensor : S ⊗[ℤ] ℤ[ε] :=
  leftIndicator ⊗ₜ 1 + rightIndicator ⊗ₜ ε

private def swappedTensor : S ⊗[ℤ] ℤ[ε] :=
  rightIndicator ⊗ₜ 1 + leftIndicator ⊗ₜ ε

private def sectionCoords (i : Fin 2) : S :=
  if i = 0 then leftIndicator else rightIndicator

private theorem eval_left : S.tensorEval ℤ[ε] false sectionTensor = 1 := by
  simp [sectionTensor, leftIndicator, rightIndicator]

private theorem eval_right : S.tensorEval ℤ[ε] true sectionTensor = ε := by
  simp [sectionTensor, leftIndicator, rightIndicator]

private theorem eps_ne_zero : (ε : ℤ[ε]) ≠ 0 := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  simp at h'

-- The two values of this sum cannot be simultaneous scalar multiples of one coefficient.
example (f : S) (b : ℤ[ε]) : sectionTensor ≠ f ⊗ₜ b := by
  intro eq
  have hleft : (1 : ℤ[ε]) = f.val false • b := by
    simpa [eval_left] using congrArg (S.tensorEval ℤ[ε] false) eq
  have hright : (ε : ℤ[ε]) = f.val true • b := by
    simpa [eval_right] using congrArg (S.tensorEval ℤ[ε] true) eq
  have hleftFst : (1 : ℤ) = f.val false * b.fst := by
    simpa [smul_eq_mul] using congrArg TrivSqZeroExt.fst hleft
  have hrightFst : (0 : ℤ) = f.val true * b.fst := by
    simpa [smul_eq_mul] using congrArg TrivSqZeroExt.fst hright
  have hb : b.fst ≠ 0 := by
    intro hb
    simp [hb] at hleftFst
  have hfun : f.val true = 0 := (mul_eq_zero.mp hrightFst.symm).resolve_right hb
  exact eps_ne_zero (by simpa [hfun] using hright)

-- Multiplicativity preserves the square-zero value, without collapsing the element there.
example : S.tensorEval ℤ[ε] true sectionTensor ≠ 0 ∧
    S.tensorEval ℤ[ε] true (sectionTensor * sectionTensor) = 0 := by
  simp [eval_right, eps_ne_zero]

example : (dualBasis.baseChange S).equivFun.symm sectionCoords = sectionTensor := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [sectionCoords, sectionTensor, TensorProduct.smul_tmul', smul_eq_mul]

example : (dualBasis.baseChange S).equivFun sectionTensor = sectionCoords := by
  apply (dualBasis.baseChange S).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [sectionCoords, sectionTensor, TensorProduct.smul_tmul', smul_eq_mul]

example : ((dualBasis.baseChange S).repr sectionTensor 1).val true =
    dualBasis.repr (ε : ℤ[ε]) 1 := by
  rw [S.baseChange_repr_apply_eval, eval_right]

example : sectionTensor ≠ swappedTensor := by
  intro h
  have hfalse := congrArg (fun z ↦ (S.tensorEval ℤ[ε] false z).fst) h
  simp [eval_left, swappedTensor, leftIndicator, rightIndicator] at hfalse

example (z : S ⊗[ℤ] ℤ[ε]) (hleft : S.tensorEval ℤ[ε] false z = 1)
    (hright : S.tensorEval ℤ[ε] true z = ε) : z = sectionTensor := by
  apply S.tensorEvalPi_injective dualBasis
  funext x
  cases x <;> simp [eval_left, eval_right, hleft, hright]

-- Pullback swaps the point at which the same tensor evaluates to the nilpotent.
example : S.tensorEval ℤ[ε] false
    (Algebra.TensorProduct.map (S.functionPrecomp S Bool.not fun _ ↦ trivial)
      (AlgHom.id ℤ ℤ[ε]) sectionTensor) = ε := by
  simpa [eval_right] using
    DFunLike.congr_fun
      (S.tensorEval_comp_map_precomp S Bool.not (fun _ ↦ trivial) (AlgHom.id ℤ ℤ[ε]) false)
      sectionTensor

-- The coefficient projection kills the nilpotent at the point where it was nonzero.
example : S.tensorEval ℤ true
    (Algebra.TensorProduct.map (AlgHom.id ℤ S) (TrivSqZeroExt.fstHom ℤ ℤ ℤ) sectionTensor) = 0 := by
  simpa [eval_right] using
    DFunLike.congr_fun (S.tensorEval_comp_map_coeff (TrivSqZeroExt.fstHom ℤ ℤ ℤ) true) sectionTensor

-- This basis is indexed by all natural numbers, not a finite family of polynomials.
private def polynomialTensor : S ⊗[ℤ] Polynomial ℤ :=
  leftIndicator ⊗ₜ Polynomial.monomial 2 1 + rightIndicator ⊗ₜ Polynomial.monomial 5 1

example : S.tensorEval (Polynomial ℤ) false polynomialTensor = Polynomial.monomial 2 1 := by
  simp [polynomialTensor, leftIndicator, rightIndicator]

example : S.tensorEval (Polynomial ℤ) true polynomialTensor = Polynomial.monomial 5 1 := by
  simp [polynomialTensor, leftIndicator, rightIndicator]

example : (((Polynomial.basisMonomials ℤ).baseChange S).repr polynomialTensor 5).val true = 1 := by
  rw [S.baseChange_repr_apply_eval]
  simp [polynomialTensor, leftIndicator, rightIndicator]
  change (Polynomial.basisMonomials ℤ).repr ((Polynomial.basisMonomials ℤ) 5) 5 = 1
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same]

example (p q : S ⊗[ℤ] Polynomial ℤ)
    (h : ∀ x : Bool, S.tensorEval (Polynomial ℤ) x p = S.tensorEval (Polynomial ℤ) x q) : p = q :=
  S.tensorEval_ext (Polynomial.basisMonomials ℤ) h

example {R B X ι : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    (T : Subalgebra R (X → R)) (basis : Module.Basis ι R B) (z : T ⊗[R] B) (x : X) (i : ι) :
    ((basis.baseChange T).repr z i).val x = basis.repr (T.tensorEval B x z) i :=
  T.baseChange_repr_apply_eval basis z x i

end FunctionEvaluationTest
