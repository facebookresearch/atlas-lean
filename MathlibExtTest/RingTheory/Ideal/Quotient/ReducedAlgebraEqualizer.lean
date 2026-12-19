/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraEqualizer

/-!
# Consumer tests for reduction of algebra equalizers

The identity and the split augmentation of the dual numbers have an equalizer class
obtained by subtracting a nonzero infinitesimal. For polynomial evaluations, by contrast,
the class of the variable in the reduced equalizer has no lift.
-/

noncomputable section

open CategoryTheory CommAlgCat

private abbrev D := DualNumber ℤ
private abbrev Dual := CommAlgCat.of ℤ D
private abbrev Line := CommAlgCat.of ℤ (Polynomial ℤ)
private def eps : D := DualNumber.eps

private theorem eps_nilpotent : IsNilpotent eps := ⟨2, DualNumber.eps_pow_two⟩
private theorem eps_ne_zero : eps ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private def augIncl : Dual ⟶ Dual := ofHom
  ((TrivSqZeroExt.inlAlgHom ℤ ℤ ℤ).comp (TrivSqZeroExt.fstHom ℤ ℤ ℤ))

private theorem augIncl_eps : augIncl eps = 0 := rfl

example : (𝟙 Dual : Dual ⟶ Dual) ≠ augIncl := by
  intro h
  exact eps_ne_zero ((congrArg (fun m : Dual ⟶ Dual ↦ m eps) h).trans augIncl_eps)

private abbrev Positive := CommAlgCat.of ℤ (AlgHom.equalizer (Hom.hom (𝟙 Dual)) augIncl.hom)
private abbrev PositiveRed := CommAlgCat.of ℤ
  (AlgHom.equalizer (reductionMap (𝟙 Dual)).hom (reductionMap augIncl).hom)
private abbrev idDual : Dual ⟶ Dual := 𝟙 Dual
private def a : Dual := 2 + eps

private theorem discrepancy : idDual a - augIncl a = eps := by
  change 2 + eps - augIncl.hom (2 + eps) = eps
  rw [map_add, map_ofNat]
  change 2 + eps - (2 + augIncl eps) = eps
  rw [augIncl_eps, add_zero, add_sub_cancel_left]

example : idDual a - augIncl a ≠ 0 := discrepancy ▸ eps_ne_zero

private theorem correction : idDual eps - augIncl eps = idDual a - augIncl a := by
  rw [discrepancy, augIncl_eps]
  exact sub_zero _

private def target : PositiveRed := ⟨Ideal.Quotient.mk (nilradical Dual) a, by
  change Ideal.Quotient.mk (nilradical Dual) (idDual a) =
    Ideal.Quotient.mk (nilradical Dual) (augIncl a)
  apply Ideal.Quotient.eq.mpr
  rw [discrepancy]
  exact mem_nilradical.mpr eps_nilpotent⟩

private def corrected : Positive := ⟨2, by
  change (2 : D) = augIncl.hom 2
  rw [map_ofNat]⟩

private theorem maps_to_target :
    reductionEqualizerComparison idDual augIncl
      (Ideal.Quotient.mk (nilradical Positive) corrected) = target := by
  have hpair : equalizerCorrectedElement idDual augIncl a eps correction = corrected := by
    apply Subtype.ext
    change 2 + eps - eps = (2 : D)
    rw [add_sub_cancel_right]
  have h := reductionEqualizerComparison_mk_correctedElement idDual augIncl a eps
    eps_nilpotent correction
  rw [hpair] at h
  exact Subtype.ext h

example : ∃! lift, reductionEqualizerComparison idDual augIncl lift = target := by
  refine ⟨Ideal.Quotient.mk (nilradical Positive) corrected, maps_to_target, fun y hy ↦ ?_⟩
  exact reductionEqualizerComparison_injective idDual augIncl (hy.trans maps_to_target.symm)

example : idDual a - augIncl a ∈ equalizerNilpotentDifferenceImage idDual augIncl := by
  have h := congrArg Subtype.val maps_to_target
  rw [reductionEqualizerComparison_mk] at h
  have hr : Ideal.Quotient.mk (nilradical Dual) a =
      Ideal.Quotient.mk (nilradical Dual) 2 := h.symm
  apply (equalizerDiscrepancy_mem_iff_of_mk_eq idDual augIncl a 2 hr).2
  have he : idDual (2 : Dual) = augIncl 2 := corrected.property
  rw [he, sub_self]
  exact (equalizerNilpotentDifferenceImage idDual augIncl).zero_mem

private def atEps : Line ⟶ Dual := ofHom (Polynomial.aeval eps)
private def atZero : Line ⟶ Dual := ofHom (Polynomial.aeval 0)
private abbrev NegativeRed := CommAlgCat.of ℤ
  (AlgHom.equalizer (reductionMap atEps).hom (reductionMap atZero).hom)

private theorem polynomial_discrepancy : atEps Polynomial.X - atZero Polynomial.X = eps := by
  change Polynomial.aeval eps Polynomial.X -
    Polynomial.aeval (0 : D) Polynomial.X = eps
  rw [Polynomial.aeval_X, Polynomial.aeval_X, sub_zero]

private def missing : NegativeRed := ⟨Ideal.Quotient.mk (nilradical Line) Polynomial.X, by
  change Ideal.Quotient.mk (nilradical Dual) (atEps Polynomial.X) =
    Ideal.Quotient.mk (nilradical Dual) (atZero Polynomial.X)
  apply Ideal.Quotient.eq.mpr
  rw [polynomial_discrepancy]
  exact mem_nilradical.mpr eps_nilpotent⟩

example : missing ∉ Set.range (reductionEqualizerComparison atEps atZero) := by
  intro h
  have hm := (mem_range_reductionEqualizerComparison_iff atEps atZero
    missing Polynomial.X rfl).1 h
  rw [polynomial_discrepancy] at hm
  obtain ⟨d, hd, hdiff⟩ := (mem_equalizerNilpotentDifferenceImage_iff atEps atZero eps).1 hm
  have hz : d = 0 := IsReduced.eq_zero _ hd
  subst d
  change atEps.hom 0 - atZero.hom 0 = eps at hdiff
  rw [map_zero, map_zero, sub_zero] at hdiff
  exact eps_ne_zero hdiff.symm
