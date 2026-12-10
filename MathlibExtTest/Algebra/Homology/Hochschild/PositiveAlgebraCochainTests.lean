/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.PositiveAlgebraCochains
import MathlibExt.Algebra.Module.CommutingOpposite
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero proper cochain coboundary over ZMod 6

The algebra is ZMod 6 and the coefficient module is its carrier lifted to Type 1.
The unary cochain sends a tensor generator a to its lifted value. Its proper-shuffle
membership follows because degree one has no cut with both parts positive.
The actual coboundary on the word (1,1) is the nonzero lifted unit: the three faces
contribute 1,-1,1. The next differential kills this coboundary.
-/

noncomputable section
open CategoryTheory
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct BigOperators

namespace PositiveAlgebraCochainTests
private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private def unary : TensorPower R 1 R →ₗ[R] U :=
  (ULift.moduleEquiv : U ≃ₗ[R] R).symm.toLinearMap.comp
    (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin 1) R))
private def F : properAlgebraCochains R R U 1 :=
  ⟨unary, (mem_properAlgebraCochains_iff R R U 1 unary).2 (by
    intro p q h hp hq a b
    omega)⟩
private lemma F_tprod (t : Fin 1 → R) :
    F.val (PiTensorProduct.tprod R t) = (ULift.up (t 0) : U) := by
  change (ULift.moduleEquiv : U ≃ₗ[R] R).symm
    ((PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin 1) R))
      (PiTensorProduct.tprod R t)) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply]
  change (ULift.up (∏ i : Fin 1, t i) : U) = ULift.up (t 0)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
private abbrev K := properAlgebraCochainComplex R R U
private lemma coboundary_value :
    (((K.d 1 2).hom F).val) (PiTensorProduct.tprod R (fun _ : Fin 2 => 1)) =
      (ULift.up (1 : R) : U) := by
  letI := Module.oppositeOfCommutingAction R R
  letI := Module.oppositeOfCommutingAction_smulComm R R (R := R)
  letI := Module.oppositeOfCommutingAction_smulComm R R (R := R)
  letI := Module.oppositeOfCommutingAction_scalarTower R R (R := R)
  rw [properAlgebraCochainComplex_d_tprod]
  have hfirst : hochschildDropFirst (fun _ : Fin 2 => (1 : R)) =
      fun _ : Fin 1 => (1 : R) := by funext i; rfl
  have hlast : hochschildDropLast (fun _ : Fin 2 => (1 : R)) =
      fun _ : Fin 1 => (1 : R) := by funext i; rfl
  have hinner (k : Fin 1) : hochschildMulAdjacent k (fun _ : Fin 2 => (1 : R)) =
      fun _ : Fin 1 => (1 : R) := by
    funext i
    unfold hochschildMulAdjacent
    simp only [mul_one, ite_self]
  have hf (j : Fin 3) :
      faceValue R R R 1 j 1 (fun _ : Fin 2 => 1) =
        (1 : R) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => 1) := by
    refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) j
    · simp only [faceValue, Fin.cases_zero, MulOpposite.op_one]
      rw [hfirst]
      have hunit : (1 : Rᵐᵒᵖ) • (1 : R) = (1 : R) := one_smul Rᵐᵒᵖ (1 : R)
      exact congrArg
        (fun x : R => x ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : R))) hunit
    · simp only [faceValue, Fin.cases_succ, Fin.lastCases_last, one_smul]
      rw [hlast]
    · simp only [faceValue, Fin.cases_succ, Fin.lastCases_castSucc]
      rw [hinner]
  simp_rw [hf]
  simp only [LinearMap.liftBaseChange_tmul, one_smul, F_tprod]
  simp [Fin.sum_univ_succ]

example :
    (((K.d 1 2).hom F).val) (PiTensorProduct.tprod R (fun _ : Fin 2 => 1)) =
      (ULift.up (1 : R) : U) ∧ (K.d 1 2).hom F ≠ 0 := by
  refine ⟨coboundary_value, ?_⟩
  intro h
  have hz := congrArg (fun G : properAlgebraCochains R R U 2 =>
    G.val (PiTensorProduct.tprod R (fun _ : Fin 2 => 1))) h
  rw [coboundary_value] at hz
  change (ULift.up (1 : R) : U) = 0 at hz
  exact (by decide : (1 : ZMod 6) ≠ 0) (congrArg ULift.down hz)

example : (K.d 2 3).hom ((K.d 1 2).hom F) = 0 := by
  let d1 : K.X 1 →ₗ[R] K.X 2 := (K.d 1 2).hom
  let d2 : K.X 2 →ₗ[R] K.X 3 := (K.d 2 3).hom
  have hd : d2.comp d1 = 0 := by
    have h := congrArg (fun f : K.X 1 ⟶ K.X 3 => f.hom) (K.d_comp_d 1 2 3)
    change d2.comp d1 = 0 at h
    exact h
  have h := congrArg (fun f : K.X 1 →ₗ[R] K.X 3 => f F) hd
  change d2 (d1 F) = 0 at h
  exact h
end PositiveAlgebraCochainTests
