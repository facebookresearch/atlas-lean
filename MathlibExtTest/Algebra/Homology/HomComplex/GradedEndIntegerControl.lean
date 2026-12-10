/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.HomComplex.GradedTransport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Integer and R4 controls for graded endomorphisms

The constant zero-differential complex has genuine nonzero cohomology
classes in every integer degree. Identity components give an invertible
degree-one class. Its square differs from its negative over the integers.
Thus ordinary graded endomorphism rings need not be graded commutative.
An actual nonidentity R4 complex isomorphism also changes a nonzero odd
coefficient class to its distinct negative before characteristic reduction.
-/

noncomputable section

open CategoryTheory CochainComplex HomComplex

namespace MathlibExtTest.HomComplex.GradedEndIntegerControl

private abbrev degree : ℤ →+ ℤ := AddMonoidHom.id ℤ

section Constant

variable {R : Type*} [Ring R] {U V W : ModuleCat R}

private def constant (U : ModuleCat R) : CochainComplex (ModuleCat R) ℤ where
  X _ := U
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [Category.zero_comp]

private lemma differential_zero {n m : ℤ} (x : Cochain (constant U) (constant V) n) :
    δ n m x = 0 := by
  apply Cochain.ext
  intro p q hpq
  simp only [δ, Cochain.mk_v, constant, Category.comp_zero, Category.zero_comp,
    smul_zero, add_zero, Cochain.zero_v]

private def constantCocycle (f : U ⟶ V) (n : ℤ) : Cocycle (constant U) (constant V) n :=
  Cocycle.mk (Cochain.mk fun _ _ _ => f) (n + 1) rfl (differential_zero _)

private lemma constantCocycle_comp (f : U ⟶ V) (g : V ⟶ W) {a b c : ℤ} (h : a + b = c) :
    (constantCocycle f a).comp (constantCocycle g b) h = constantCocycle (f ≫ g) c := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  rfl

private lemma constantCocycle_neg (f : U ⟶ V) (n : ℤ) :
    constantCocycle (-f) n = -constantCocycle f n := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  rfl

private lemma constantCocycle_sub (f g : U ⟶ V) (n : ℤ) :
    constantCocycle (f - g) n = constantCocycle f n - constantCocycle g n := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  rfl

private def constantHom (f : U ⟶ V) : constant U ⟶ constant V where
  f _ := f
  comm' _ _ _ := by simp only [constant, Category.comp_zero, Category.zero_comp]

private lemma constantCocycle_ofHom (f : U ⟶ V) :
    constantCocycle f 0 = Cocycle.ofHom (constantHom f) := by
  apply Cocycle.ext
  apply Cochain.ext₀
  intro p
  rfl

private lemma constantCocycle_id :
    constantCocycle (𝟙 U) 0 = Cocycle.ofHom (𝟙 (constant U)) := by
  apply Cocycle.ext
  apply Cochain.ext₀
  intro p
  rfl

private lemma constantClass_eq_zero_iff (f : U ⟶ V) (n : ℤ) :
    CohomologyClass.mk (constantCocycle f n) = 0 ↔ f = 0 := by
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (n - 1) (by omega)]
  constructor
  · rintro ⟨x, hx⟩
    rw [differential_zero] at hx
    have hv := Cochain.congr_v hx 0 n (zero_add n)
    change (0 : U ⟶ V) = f at hv
    exact hv.symm
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [differential_zero]
    apply Cochain.ext
    intro p q hpq
    rfl

private lemma constantClass_injective (n : ℤ) :
    Function.Injective (fun f : U ⟶ V => CohomologyClass.mk (constantCocycle f n)) := by
  intro f g h
  have hz : CohomologyClass.mk (constantCocycle (f - g) n) = 0 := by
    rw [constantCocycle_sub, CohomologyClass.mk_sub, h, sub_self]
  exact sub_eq_zero.mp ((constantClass_eq_zero_iff (f - g) n).mp hz)

private def shift (U : ModuleCat R) (n : ℤ) : CohomologyClass.IntegerEnd (constant U) :=
  CohomologyClass.«include» degree (CohomologyClass.mk (constantCocycle (𝟙 U) n))

private lemma shift_mul (U : ModuleCat R) (a b : ℤ) : shift U a * shift U b = shift U (a + b) := by
  rw [shift, shift, CohomologyClass.include_mul_include, CohomologyClass.comp_mk_mk,
    constantCocycle_comp, Category.id_comp]
  rfl

private lemma shift_zero (U : ModuleCat R) : shift U 0 = 1 := by
  rw [shift, constantCocycle_id, CohomologyClass.gradedEnd_one]
  rfl

private lemma shift_ne_zero (U : ModuleCat R) (hU : (𝟙 U) ≠ 0) (n : ℤ) : shift U n ≠ 0 := by
  rw [shift, CohomologyClass.include_eq_zero_iff]
  exact fun h => hU ((constantClass_eq_zero_iff (𝟙 U) n).mp h)

private lemma shift_ne_neg (U : ModuleCat R) (hU : (𝟙 U) ≠ -(𝟙 U)) (n : ℤ) :
    shift U n ≠ -shift U n := by
  intro h
  have hc : CohomologyClass.mk (constantCocycle (𝟙 U) n) =
      -CohomologyClass.mk (constantCocycle (𝟙 U) n) := by
    apply DirectSum.of_injective (CohomologyClass.Grade degree (constant U) (constant U)) n
    simpa only [map_neg] using h
  have hh : CohomologyClass.mk (constantCocycle (𝟙 U) n) =
      CohomologyClass.mk (constantCocycle (-(𝟙 U)) n) := by
    simpa only [constantCocycle_neg, CohomologyClass.mk_neg] using hc
  exact hU (constantClass_injective n hh)

end Constant

private abbrev UZ : ModuleCat ℤ := ModuleCat.of ℤ ℤ
private abbrev KZ := constant UZ

private lemma integer_id_ne_zero : (𝟙 UZ) ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

private lemma integer_id_ne_neg : (𝟙 UZ) ≠ -(𝟙 UZ) := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change (1 : ℤ) = -1 at hv
  norm_num at hv

private def oddUnit : (CohomologyClass.IntegerEnd KZ)ˣ where
  val := shift UZ 1
  inv := shift UZ (-1)
  val_inv := by rw [shift_mul]; norm_num; exact shift_zero UZ
  inv_val := by rw [shift_mul]; norm_num; exact shift_zero UZ

private lemma odd_square_distinguishes_negative :
    shift UZ 1 * shift UZ 1 ≠ -(shift UZ 1 * shift UZ 1) := by
  rw [shift_mul]
  exact shift_ne_neg UZ integer_id_ne_neg 2

private abbrev U4 : ModuleCat (ZMod 4) := ModuleCat.of (ZMod 4) (ZMod 4)
private abbrev K4 := constant U4

private lemma four_id_ne_neg : (𝟙 U4) ≠ -(𝟙 U4) := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ZMod 4)
  change (1 : ZMod 4) = -1 at hv
  exact (by decide : (1 : ZMod 4) ≠ -1) hv

private def negIso : K4 ≅ K4 where
  hom := constantHom (-(𝟙 U4))
  inv := constantHom (-(𝟙 U4))
  hom_inv_id := by
    ext p
    change -(𝟙 U4) ≫ -(𝟙 U4) = 𝟙 U4
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]
  inv_hom_id := by
    ext p
    change -(𝟙 U4) ≫ -(𝟙 U4) = 𝟙 U4
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]

private lemma negIso_nonidentity : negIso.hom ≠ 𝟙 K4 := by
  intro h
  have hp := congrArg (fun f : K4 ⟶ K4 => f.f 0) h
  exact four_id_ne_neg hp.symm

private lemma odd_target_transport :
    CohomologyClass.gradedHomIso degree (Iso.refl K4) negIso (shift U4 1) = -shift U4 1 := by
  rw [shift, CohomologyClass.gradedHomIso_include]
  simp only [Iso.refl_inv, CohomologyClass.precomp_id, CohomologyClass.postcomp_mk]
  change CohomologyClass.«include» degree
      (CohomologyClass.mk ((constantCocycle (𝟙 U4) 1).comp
        (Cocycle.ofHom (constantHom (-(𝟙 U4)))) (add_zero 1))) = _
  rw [← constantCocycle_ofHom, constantCocycle_comp, Category.id_comp,
    constantCocycle_neg, CohomologyClass.mk_neg, map_neg]
  rfl

example : shift UZ 1 ≠ 0 := shift_ne_zero UZ integer_id_ne_zero 1

example : shift UZ (-1) ≠ 0 := shift_ne_zero UZ integer_id_ne_zero (-1)

example : shift UZ 1 * shift UZ (-1) = 1 ∧ shift UZ (-1) * shift UZ 1 = 1 := by
  constructor <;> rw [shift_mul] <;> norm_num <;> exact shift_zero UZ

example : IsUnit (shift UZ 1) := ⟨oddUnit, rfl⟩

example : shift UZ 1 * shift UZ 1 = shift UZ 2 ∧
    shift UZ 1 * shift UZ 1 ≠ -(shift UZ 1 * shift UZ 1) :=
  ⟨shift_mul UZ 1 1, odd_square_distinguishes_negative⟩

example : CohomologyClass.targetAction degree KZ KZ (shift UZ 1)
      (CohomologyClass.sourceAction degree KZ KZ
        (MulOpposite.op (shift UZ (-1))) (shift UZ 1)) = shift UZ 1 := by
  rw [CohomologyClass.sourceAction_self, CohomologyClass.targetAction_self]
  rw [shift_mul]
  norm_num
  rw [shift_zero, mul_one]

example : negIso.hom ≠ 𝟙 K4 := negIso_nonidentity

example : CohomologyClass.gradedHomIso degree (Iso.refl K4) negIso (shift U4 1) = -shift U4 1 ∧
    CohomologyClass.gradedHomIso degree (Iso.refl K4) negIso (shift U4 1) ≠ shift U4 1 := by
  constructor
  · exact odd_target_transport
  · rw [odd_target_transport]
    exact Ne.symm (shift_ne_neg U4 four_id_ne_neg 1)

end MathlibExtTest.HomComplex.GradedEndIntegerControl
