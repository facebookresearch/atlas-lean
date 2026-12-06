/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraBinaryProduct

/-! Consumer tests for binary-product reduction on algebras with nonzero nilpotents.

The two product representatives carry a nonzero nilpotent in each coordinate but retain
opposite scalar markers. The forward and inverse maps preserve the distinction.
-/

open CategoryTheory Limits CommAlgCat

private abbrev Dual := CommAlgCat.of ℤ (DualNumber ℤ)
private abbrev DualProd := CommAlgCat.of ℤ (DualNumber ℤ × DualNumber ℤ)
private abbrev Red (A : CommAlgCat.{0} ℤ) := (reductionFunctor ℤ).obj A

private theorem eps_ne_zero : (DualNumber.eps : Dual) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem class_add_eps (a : Dual) :
    Ideal.Quotient.mk (nilradical Dual) (a + DualNumber.eps) =
      Ideal.Quotient.mk (nilradical Dual) a := by
  apply Ideal.Quotient.eq.mpr
  simpa only [add_sub_cancel_left] using
    (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩ : DualNumber.eps ∈ nilradical Dual)

private theorem class_eps : Ideal.Quotient.mk (nilradical Dual) DualNumber.eps = 0 := by
  simpa using class_add_eps 0

private def leftRep : DualProd := (1 + DualNumber.eps, DualNumber.eps)
private def rightRep : DualProd := (DualNumber.eps, 1 + DualNumber.eps)

example : leftRep.1 - 1 ≠ 0 ∧ leftRep.2 ≠ 0 ∧ rightRep.1 ≠ 0 ∧ rightRep.2 - 1 ≠ 0 := by
  exact ⟨by simpa only [leftRep, add_sub_cancel_left] using eps_ne_zero,
    eps_ne_zero, eps_ne_zero, by simpa only [rightRep, add_sub_cancel_left] using eps_ne_zero⟩

private theorem forward_left :
    reductionProdEquiv Dual Dual (Ideal.Quotient.mk (nilradical DualProd) leftRep) = (1, 0) := by
  change (Ideal.Quotient.mk (nilradical Dual) (1 + DualNumber.eps),
    Ideal.Quotient.mk (nilradical Dual) DualNumber.eps) = (1, 0)
  rw [class_add_eps, class_eps, map_one]

private theorem forward_right :
    reductionProdEquiv Dual Dual (Ideal.Quotient.mk (nilradical DualProd) rightRep) = (0, 1) := by
  change (Ideal.Quotient.mk (nilradical Dual) DualNumber.eps,
    Ideal.Quotient.mk (nilradical Dual) (1 + DualNumber.eps)) = (0, 1)
  rw [class_add_eps, class_eps, map_one]

example : (reductionProdEquiv Dual Dual).symm (1, 0) =
    Ideal.Quotient.mk (nilradical DualProd) leftRep := by
  exact (congrArg (reductionProdEquiv Dual Dual).symm forward_left).symm.trans
    ((reductionProdEquiv Dual Dual).symm_apply_apply _)

example : (reductionProdEquiv Dual Dual).symm (0, 1) =
    Ideal.Quotient.mk (nilradical DualProd) rightRep := by
  exact (congrArg (reductionProdEquiv Dual Dual).symm forward_right).symm.trans
    ((reductionProdEquiv Dual Dual).symm_apply_apply _)

example : (reductionProdEquiv Dual Dual).symm
    (Ideal.Quotient.mk (nilradical Dual) (1 + DualNumber.eps),
      Ideal.Quotient.mk (nilradical Dual) DualNumber.eps) =
      Ideal.Quotient.mk (nilradical DualProd) leftRep :=
  reductionProdEquiv_symm_mk Dual Dual _ _

example : Ideal.Quotient.mk (nilradical DualProd) leftRep ≠
    Ideal.Quotient.mk (nilradical DualProd) rightRep := by
  intro h
  have hm := congrArg (fun p : Red DualProd ↦ (reductionProdEquiv Dual Dual p).1) h
  change (reductionProdEquiv Dual Dual (Ideal.Quotient.mk _ leftRep)).1 =
    (reductionProdEquiv Dual Dual (Ideal.Quotient.mk _ rightRep)).1 at hm
  rw [forward_left, forward_right] at hm
  let observer : Red Dual ⟶ CommAlgCat.of ℤ ℤ :=
    reductionLift (ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ))
  have h' := congrArg observer.hom hm
  exact one_ne_zero ((map_one observer.hom).symm.trans (h'.trans (map_zero observer.hom)))

example (p : Red DualProd) :
    (reductionProdEquiv Dual Dual).symm (reductionProdMap Dual Dual p) = p := by
  rw [← reductionProdEquiv_toAlgHom]
  exact (reductionProdEquiv Dual Dual).symm_apply_apply p

example (p : Red Dual × Red Dual) :
    reductionProdMap Dual Dual ((reductionProdEquiv Dual Dual).symm p) = p := by
  rw [← reductionProdEquiv_toAlgHom]
  exact (reductionProdEquiv Dual Dual).apply_symm_apply p

noncomputable example : IsLimit (BinaryFan.mk
    ((reductionFunctor ℤ).map (Limits.prod.fst : Dual ⨯ Dual ⟶ Dual))
    ((reductionFunctor ℤ).map (Limits.prod.snd : Dual ⨯ Dual ⟶ Dual))) := by
  letI := preservesLimit_pair_reductionFunctor Dual Dual
  exact isLimitOfHasBinaryProductOfPreservesLimit (reductionFunctor ℤ) Dual Dual
