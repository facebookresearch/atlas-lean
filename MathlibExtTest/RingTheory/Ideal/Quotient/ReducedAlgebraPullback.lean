/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraPullback

/-!
# Consumer tests for the reduced pullback comparison

The two evaluations of the rational polynomial algebra at `ε` and at `0` have the same
reduction, but the reduced pair `(X, 0)` has no original compatible lift. The augmentation
of the rational dual numbers, in contrast, is surjective with nonzero nil kernel.
-/

noncomputable section

open CategoryTheory CommAlgCat

private abbrev Line := CommAlgCat.of ℚ (Polynomial ℚ)
private abbrev Dual := CommAlgCat.of ℚ (DualNumber ℚ)
private abbrev Scalars := CommAlgCat.of ℚ ℚ
private abbrev Red (A : CommAlgCat.{0} ℚ) := (reductionFunctor ℚ).obj A
private abbrev PB {A B C : CommAlgCat.{0} ℚ} (f : A ⟶ C) (g : B ⟶ C) :=
  CommAlgCat.of ℚ (AlgHom.pullback f.hom g.hom)

private theorem eps_ne_zero : (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem eps_nilpotent : IsNilpotent (DualNumber.eps : DualNumber ℚ) :=
  ⟨2, DualNumber.eps_pow_two⟩

private def atEps : Line ⟶ Dual := ofHom (Polynomial.aeval DualNumber.eps)
private def atZero : Line ⟶ Dual := ofHom (Polynomial.aeval 0)

private def missingPoint : PB (reductionMap atEps) (reductionMap atZero) :=
  ⟨(Ideal.Quotient.mk (nilradical Line) Polynomial.X, 0), by
    change Ideal.Quotient.mk (nilradical Dual) (Polynomial.aeval
      (DualNumber.eps : DualNumber ℚ) Polynomial.X) = (reductionMap atZero).hom 0
    rw [Polynomial.aeval_X, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr eps_nilpotent)⟩

private theorem line_mk_injective : Function.Injective (Ideal.Quotient.mk (nilradical Line)) := by
  intro a b h
  have hn : IsNilpotent (a - b) := mem_nilradical.mp (Ideal.Quotient.eq.mp h)
  exact sub_eq_zero.mp (IsReduced.eq_zero _ hn)

example : ¬ Function.Surjective (reductionPullbackComparison atEps atZero) := by
  intro h
  obtain ⟨q, hq⟩ := h missingPoint
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hp := congrArg Subtype.val hq
  rw [reductionPullbackComparison_mk] at hp
  have ha : x.val.1 = Polynomial.X := line_mk_injective (congrArg Prod.fst hp)
  have hb : x.val.2 = 0 := line_mk_injective ((congrArg Prod.snd hp).trans
    (map_zero (Ideal.Quotient.mk (nilradical Line))).symm)
  have hcompat := x.property
  change Polynomial.aeval (DualNumber.eps : DualNumber ℚ) x.val.1 =
    Polynomial.aeval (0 : DualNumber ℚ) x.val.2 at hcompat
  rw [ha, hb, Polynomial.aeval_X, map_zero] at hcompat
  exact eps_ne_zero hcompat

private def aug : Dual ⟶ Scalars := ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
private def evalTwo : Line ⟶ Scalars := ofHom (Polynomial.aeval 2)

private theorem aug_surjective : Function.Surjective aug := by
  intro x
  exact ⟨algebraMap ℚ (DualNumber ℚ) x, rfl⟩

private theorem aug_nil_kernel (a : Dual) (ha : aug a = 0) : IsNilpotent a := by
  change a.fst = 0 at ha
  refine ⟨2, ?_⟩
  rw [pow_two]
  apply TrivSqZeroExt.ext <;> simp [ha]

example : ∃ a : Dual, a ≠ 0 ∧ aug a = 0 ∧ IsNilpotent a :=
  ⟨DualNumber.eps, eps_ne_zero, rfl, eps_nilpotent⟩

private def compatiblePair : PB aug evalTwo :=
  ⟨(1 + DualNumber.eps, (1 : Polynomial ℚ)), by
    change (TrivSqZeroExt.fstHom ℚ ℚ ℚ) (1 + DualNumber.eps) = Polynomial.aeval (2 : ℚ) 1
    rw [map_add, map_one, map_one]
    change (1 : ℚ) + 0 = 1
    exact add_zero _⟩

private def positiveEquiv := reductionPullbackEquiv aug evalTwo aug_surjective aug_nil_kernel

example : (positiveEquiv (Ideal.Quotient.mk (nilradical (PB aug evalTwo)) compatiblePair)).val =
    (1, 1) := by
  change (reductionPullbackComparison aug evalTwo
    (Ideal.Quotient.mk (nilradical (PB aug evalTwo)) compatiblePair)).val = (1, 1)
  rw [reductionPullbackComparison_mk]
  change (Ideal.Quotient.mk (nilradical Dual) (1 + DualNumber.eps),
    Ideal.Quotient.mk (nilradical Line) 1) = (1, 1)
  rw [map_add, map_one, map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr eps_nilpotent), add_zero]

example : positiveEquiv.symm (reductionPullbackComparison aug evalTwo
    (Ideal.Quotient.mk (nilradical (PB aug evalTwo)) compatiblePair)) =
      Ideal.Quotient.mk (nilradical (PB aug evalTwo)) compatiblePair :=
  reductionPullbackEquiv_symm_mk aug evalTwo aug_surjective aug_nil_kernel compatiblePair

example (x : Red (PB aug evalTwo)) :
    positiveEquiv.symm (reductionPullbackComparison aug evalTwo x) = x :=
  positiveEquiv.symm_apply_apply x

example (x : PB (reductionMap aug) (reductionMap evalTwo)) :
    reductionPullbackComparison aug evalTwo (positiveEquiv.symm x) = x :=
  positiveEquiv.apply_symm_apply x

private abbrev DoubleDual := CommAlgCat.of ℚ (DualNumber (DualNumber ℚ))

private def outerAug : DoubleDual ⟶ Dual :=
  ofHom (TrivSqZeroExt.fstHom ℚ (DualNumber ℚ) (DualNumber ℚ))

private theorem outerAug_surjective : Function.Surjective outerAug := by
  intro x
  exact ⟨TrivSqZeroExt.inl x, rfl⟩

private theorem outerAug_nil_kernel (a : DoubleDual) (ha : outerAug a = 0) : IsNilpotent a := by
  change a.fst = 0 at ha
  refine ⟨2, ?_⟩
  rw [pow_two]
  apply TrivSqZeroExt.ext <;> simp [ha]

private def liftedEps : DoubleDual := TrivSqZeroExt.inl (DualNumber.eps : DualNumber ℚ)

private theorem liftedEps_nilpotent : IsNilpotent liftedEps :=
  eps_nilpotent.map (TrivSqZeroExt.inlHom (DualNumber ℚ) (DualNumber ℚ))

private def correctedLeft : DoubleDual := 1 + DualNumber.eps
private def uncorrectedLeft : DoubleDual := correctedLeft + liftedEps

private theorem correctedLeft_aug : outerAug correctedLeft = 1 := by
  change (TrivSqZeroExt.fstHom ℚ (DualNumber ℚ) (DualNumber ℚ)) (1 + DualNumber.eps) = 1
  rw [map_add, map_one]
  change (1 : DualNumber ℚ) + 0 = 1
  exact add_zero _

private theorem discrepancy : outerAug uncorrectedLeft - atZero 1 = DualNumber.eps := by
  change outerAug.hom (correctedLeft + liftedEps) - atZero.hom 1 = _
  rw [map_add, map_one]
  change outerAug correctedLeft + (DualNumber.eps : DualNumber ℚ) - 1 = _
  rw [correctedLeft_aug, add_sub_cancel_left]

example : outerAug uncorrectedLeft - atZero 1 ≠ 0 := by
  rw [discrepancy]
  exact eps_ne_zero

example : outerAug liftedEps = outerAug uncorrectedLeft - atZero 1 ∧ IsNilpotent liftedEps :=
  ⟨discrepancy.symm, liftedEps_nilpotent⟩

private def outerReducedPair : PB (reductionMap outerAug) (reductionMap atZero) :=
  ⟨(Ideal.Quotient.mk (nilradical DoubleDual) uncorrectedLeft,
    Ideal.Quotient.mk (nilradical Line) 1), by
    change Ideal.Quotient.mk (nilradical Dual) (outerAug uncorrectedLeft) =
      Ideal.Quotient.mk (nilradical Dual) (atZero 1)
    apply Ideal.Quotient.eq.mpr
    exact mem_nilradical.mpr (discrepancy.symm ▸ eps_nilpotent)⟩

private def outerCorrectedPair : PB outerAug atZero :=
  ⟨(correctedLeft, 1), by
    change outerAug correctedLeft = atZero.hom 1
    rw [correctedLeft_aug, map_one]⟩

example : (reductionPullbackEquiv outerAug atZero outerAug_surjective outerAug_nil_kernel).symm
    outerReducedPair = Ideal.Quotient.mk (nilradical (PB outerAug atZero)) outerCorrectedPair := by
  let raw : PB outerAug atZero := ⟨(uncorrectedLeft - liftedEps, 1), by
    change outerAug.hom (uncorrectedLeft - liftedEps) = atZero.hom 1
    rw [map_sub]
    change outerAug uncorrectedLeft - DualNumber.eps = atZero 1
    rw [← discrepancy, sub_sub_cancel]⟩
  have h : (reductionPullbackEquiv outerAug atZero outerAug_surjective outerAug_nil_kernel).symm
      outerReducedPair = Ideal.Quotient.mk (nilradical (PB outerAug atZero)) raw :=
    reductionPullbackEquiv_symm_of_correction outerAug atZero outerAug_surjective
      outerAug_nil_kernel outerReducedPair uncorrectedLeft liftedEps 1 rfl
      liftedEps_nilpotent discrepancy.symm
  have hpair : raw = outerCorrectedPair := Subtype.ext (by
    change (correctedLeft + liftedEps - liftedEps, (1 : Line)) = (correctedLeft, 1)
    rw [add_sub_cancel_right])
  have hclass : Ideal.Quotient.mk (nilradical (PB outerAug atZero)) raw =
      Ideal.Quotient.mk (nilradical (PB outerAug atZero)) outerCorrectedPair := by
    rw [hpair]
  exact h.trans hclass
