/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.Grp.FilteredColimits.RationalCircle
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Tactic

noncomputable section

open CategoryTheory Limits AddCommGrpCat AddCommGrpCat.RationalCircle

namespace RationalCircleTest

private abbrev C := AddCircle (1 : ℚ)
private def mixedOrders : Set ℕ := {m | ∃ k : ℕ, m ∣ 3 * 2 ^ k}

private lemma admissible : IsOrderSet mixedOrders := by
  refine ⟨⟨0, one_dvd _⟩, ?_, ?_, ?_⟩
  · rintro n ⟨k, hk⟩
    exact Nat.pos_of_dvd_of_pos hk (by positivity)
  · rintro m n hmn ⟨k, hk⟩
    exact ⟨k, hmn.trans hk⟩
  · rintro m ⟨a, ha⟩ n ⟨b, hb⟩
    exact ⟨3 * 2 ^ max a b, ⟨max a b, dvd_rfl⟩,
      ha.trans (Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 (le_max_left a b))),
      hb.trans (Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 (le_max_right a b)))⟩

private abbrev mixed : AddSubgroup C := orderSetIso.symm ⟨mixedOrders, admissible⟩
private abbrev frac (n : ℕ) : C := ((1 / n : ℚ) : C)
private lemma reads : orderSet mixed = mixedOrders :=
  (orderSetIso_apply mixed).symm.trans (congrArg Subtype.val (orderSetIso.apply_symm_apply _))

-- Arbitrarily high powers of two, but only one factor of three is possible.
example (a : ℕ) : frac (3 * 2 ^ a) ∈ mixed := by
  rw [mem_iff_order, reads, show addOrderOf (frac (3 * 2 ^ a)) = 3 * 2 ^ a from
    AddCircle.addOrderOf_period_div (by positivity)]
  exact ⟨a, dvd_rfl⟩

example : frac 9 ∉ mixed := by
  rw [mem_iff_order, reads, show addOrderOf (frac 9) = 9 from
    AddCircle.addOrderOf_period_div (by decide)]
  rintro ⟨k, hk⟩
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (show 3 * 3 ∣ 3 * 2 ^ k from hk)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

private def twelfth : mixed := ⟨frac 12, by
  rw [mem_iff_order, reads, show addOrderOf (frac 12) = 12 from
    AddCircle.addOrderOf_period_div (by decide)]
  exact ⟨2, dvd_rfl⟩⟩

example : twelfth ∉ factorialStage mixed 3 ∧ twelfth ∈ factorialStage mixed 4 := by
  simp only [mem_factorialStage]
  change ¬ addOrderOf (frac 12) ∣ Nat.factorial 3 ∧ addOrderOf (frac 12) ∣ Nat.factorial 4
  rw [show addOrderOf (frac 12) = 12 from
    AddCircle.addOrderOf_period_div (by decide)]
  decide

example (h : twelfth ∈ factorialStage mixed 4) :
    (factorialColimitIso mixed).hom ((colimit.ι (factorialTower mixed) 4) ⟨twelfth, h⟩) = twelfth :=
  ConcreteCategory.congr_hom (ι_factorialColimitIso mixed 4) ⟨twelfth, h⟩

private abbrev constDiagram (m : ℕ) := (Functor.const ℕ).obj (of (ZMod m))
private def sign (n : ℕ) : of (ZMod 6) ≅ of (ZMod 6) :=
  if Even n then Iso.refl _ else (AddEquiv.neg (ZMod 6)).toAddCommGrpIso
private abbrev twisted := (constDiagram 6).copyObj (fun _ ↦ of (ZMod 6)) sign
private instance (i : ℕ) : Finite (twisted.obj i) := inferInstanceAs (Finite (ZMod 6))
private instance (i : ℕ) : IsAddCyclic (twisted.obj i) := inferInstanceAs (IsAddCyclic (ZMod 6))
private instance (m i : ℕ) [NeZero m] : Finite ((constDiagram m).obj i) :=
  inferInstanceAs (Finite (ZMod m))
private instance (m i : ℕ) : IsAddCyclic ((constDiagram m).obj i) :=
  inferInstanceAs (IsAddCyclic (ZMod m))
private lemma injTwisted ⦃i j : ℕ⦄ (f : i ⟶ j) : Function.Injective (twisted.map f) :=
  (sign j).addCommGroupIsoToAddEquiv.injective.comp
    (sign i).symm.addCommGroupIsoToAddEquiv.injective
private lemma injConst (m : ℕ) ⦃i j : ℕ⦄ (f : i ⟶ j) :
    Function.Injective ((constDiagram m).map f) :=
  Function.injective_id

-- The first transition changes the generator, yet the limit is still cyclic of order six.
example : twisted.map (homOfLE (show 0 ≤ 1 by decide)) (1 : ZMod 6) = (5 : ZMod 6) := by
  change (sign 1).hom ((sign 0).inv (1 : ZMod 6)) = _
  simp [sign]; decide

example : Nonempty ((↑(colimit twisted) : Type) ≃+ ↑(colimit (constDiagram 6))) := by
  apply (colimits_addEquiv_iff twisted (constDiagram 6) injTwisted (injConst 6)).mpr
  exact ⟨fun _ ↦ ⟨0, dvd_rfl⟩, fun _ ↦ ⟨0, dvd_rfl⟩⟩

-- One-sided divisibility is not enough: 6 divides 12, but there is no reverse witness.
example : ¬ Nonempty ((↑(colimit twisted) : Type) ≃+ ↑(colimit (constDiagram 12))) := by
  intro he
  obtain ⟨j, hj⟩ := ((colimits_addEquiv_iff twisted (constDiagram 12) injTwisted
    (injConst 12)).mp he).2 0
  change Nat.card (ZMod 12) ∣ Nat.card (ZMod 6) at hj
  simp only [Nat.card_zmod] at hj
  exact (by decide : ¬ 12 ∣ 6) hj


-- The same constant stage size with zero successor maps gives a zero colimit: injectivity
-- cannot simply be deleted from the classification theorem.
private abbrev killed : ℕ ⥤ AddCommGrpCat.{0} :=
  CategoryTheory.Functor.ofSequence (X := fun _ ↦ of (ZMod 6)) (fun _ ↦ 0)

set_option backward.isDefEq.respectTransparency false in
example : IsZero (colimit killed) := by
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro i
  rw [Category.comp_id, comp_zero]
  have h := colimit.w killed (homOfLE (Nat.le_add_right i 1))
  rw [Functor.ofSequence_map_homOfLE_succ, zero_comp] at h
  exact h.symm

end RationalCircleTest
