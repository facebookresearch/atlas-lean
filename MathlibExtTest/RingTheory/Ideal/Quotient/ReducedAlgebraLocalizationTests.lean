/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraLocalization
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

/-! Reduction of a fraction of integer dual numbers, with rational-valued readback. -/

open CommAlgCat

noncomputable section

private abbrev D := DualNumber ℤ
private abbrev e : D := DualNumber.eps
private abbrev q := Ideal.Quotient.mk (nilradical D)
private abbrev M : Submonoid D := Submonoid.powers (2 : D)
private abbrev S := Localization M
private abbrev N := M.map q
private abbrev T := Localization N
private abbrev m : M := ⟨2, ⟨1, pow_one _⟩⟩
private abbrev mq : N := ⟨q 2, Submonoid.mem_map_of_mem q m.2⟩
private abbrev reductionIso := reductionLocalizationEquiv (R := ℤ) M S T
private abbrev sourceFraction := Ideal.Quotient.mk (nilradical S) (IsLocalization.mk' S (3 + e) m)
private abbrev targetFraction := IsLocalization.mk' T (q 3) mq

private theorem eps_class : q e = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

example : e ≠ 0 := fun h ↦ one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem eps_half_ne_zero : IsLocalization.mk' S e m ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ := (IsLocalization.mk'_eq_zero_iff e m).mp h
  obtain ⟨n, hn⟩ := s.property
  have hsnd := congrArg TrivSqZeroExt.snd hs
  change TrivSqZeroExt.snd ((s : D) * e) = 0 at hsnd
  rw [← hn, DualNumber.snd_mul, TrivSqZeroExt.fst_pow] at hsnd
  change (2 : ℤ) ^ n * 1 + TrivSqZeroExt.snd ((2 : D) ^ n) * 0 = 0 at hsnd
  exact pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)
    (by simpa only [mul_one, mul_zero, add_zero] using hsnd)

example : IsLocalization.mk' S e m ≠ 0 ∧
    localizationReductionMap (R := ℤ) M S T (IsLocalization.mk' S e m) = 0 :=
  ⟨eps_half_ne_zero, (localizationReductionMap_mk' (R := ℤ) M S T e m).trans (by
    change IsLocalization.mk' T (q e) mq = 0
    rw [eps_class, IsLocalization.mk'_zero])⟩

private theorem perturbed_class : q (3 + e) = q 3 := by
  rw [map_add, eps_class, add_zero]

example : reductionIso sourceFraction = targetFraction := by
  exact (reductionLocalizationEquiv_mk' (R := ℤ) M S T (3 + e) m).trans
    (congrArg (fun a ↦ IsLocalization.mk' T a mq) perturbed_class)

example : reductionIso.symm targetFraction =
    Ideal.Quotient.mk (nilradical S) (IsLocalization.mk' S 3 m) :=
  reductionLocalizationEquiv_symm_mk' (R := ℤ) M S T 3 m

private def evalBase : D →+* ℚ :=
  (Int.castRingHom ℚ).comp (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

private def evalReduced : D ⧸ nilradical D →+* ℚ :=
  Ideal.Quotient.lift _ evalBase fun _ ha ↦
    IsReduced.eq_zero _ ((mem_nilradical.mp ha).map evalBase)

private theorem evalBase_two : evalBase 2 = 2 := map_ofNat _ _

private theorem evalBase_three : evalBase 3 = 3 := map_ofNat _ _

private theorem evalBase_units (y : M) : IsUnit (evalBase y) := by
  obtain ⟨n, hn⟩ := y.2
  rw [← hn, map_pow, evalBase_two]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).pow n

private theorem evalReduced_units (y : N) : IsUnit (evalReduced y) := by
  obtain ⟨x, hx, hxy⟩ := y.2
  rw [← hxy]
  exact evalBase_units ⟨x, hx⟩

private def evalTarget : T →+* ℚ := IsLocalization.lift (S := T) evalReduced_units

private def evalSourceLoc : S →+* ℚ := IsLocalization.lift evalBase_units

private def evalSource : S ⧸ nilradical S →+* ℚ :=
  Ideal.Quotient.lift _ evalSourceLoc fun _ ha ↦
    IsReduced.eq_zero _ ((mem_nilradical.mp ha).map evalSourceLoc)

private theorem evalTarget_fraction : evalTarget targetFraction = 3 / 2 := by
  apply (IsLocalization.lift_mk'_spec (S := T) evalReduced_units (q 3) (3 / 2) mq).mpr
  change evalBase 3 = evalBase 2 * (3 / 2)
  rw [evalBase_three, evalBase_two]
  norm_num

example : evalTarget (reductionIso sourceFraction) = 3 / 2 := by
  have h := (reductionLocalizationEquiv_mk' (R := ℤ) M S T (3 + e) m).trans
    (congrArg (fun a ↦ IsLocalization.mk' T a mq) perturbed_class)
  exact (congrArg evalTarget h).trans evalTarget_fraction

example : evalSource (reductionIso.symm targetFraction) = 3 / 2 := by
  rw [reductionLocalizationEquiv_symm_mk' (R := ℤ) M S T 3 m]
  apply (IsLocalization.lift_mk'_spec evalBase_units 3 (3 / 2) m).mpr
  change evalBase 3 = evalBase 2 * (3 / 2)
  rw [evalBase_three, evalBase_two]
  norm_num

example : targetFraction ∉ Set.range (algebraMap (D ⧸ nilradical D) T) := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h : evalBase a = (3 / 2 : ℚ) :=
    (IsLocalization.lift_eq (S := T) evalReduced_units (q a)).symm.trans
      ((congrArg evalTarget hb).trans evalTarget_fraction)
  have hden := congrArg Rat.den h
  change ((TrivSqZeroExt.fst a : ℤ) : ℚ).den = (3 / 2 : ℚ).den at hden
  rw [Rat.den_intCast] at hden
  have hd : (3 / 2 : ℚ).den = 1 := hden.symm
  have hdiv := (Rat.den_div_natCast_eq_one_iff 3 2 (by decide)).mp hd
  exact (by decide : ¬ 2 ∣ (3 : ℕ)) hdiv

#print axioms CommAlgCat.ker_localizationReductionMap
#print axioms CommAlgCat.reductionLocalizationEquiv
#print axioms CommAlgCat.reductionLocalizationEquiv_symm_mk'
