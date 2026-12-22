/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Divisible.RationalPresentation.Targets
import MathlibExt.CategoryTheory.Abelian.Ext.RationalPresentation
import Mathlib.Tactic

noncomputable section
open AddCommGroup.RationalPresentation CategoryTheory CategoryTheory.Abelian
namespace RationalPresentationTests

example (G : Type*) [AddCommGroup G] [DivisibleBy G ℤ] (g : G) : ∃ f : ℚ →+ G, f 1 = g :=
  exists_line g
example (G : Type) [AddCommGroup G] :
    (∀ n : ℕ, 1 < n → Function.Surjective (fun g : G => n • g)) ↔
    ∃ (ι : Type) (N : AddSubgroup (ι →₀ ℚ)), Nonempty (((ι →₀ ℚ) ⧸ N) ≃+ G) :=
  (divisible_iff_multiples G).symm.trans divisible_iff_quotient
example (G : Type*) [AddCommGroup G] (x : G) : x ∈ part G ↔ ∃ f : ℚ →+ G, f 1 = x := mem_part x
example (G : Type*) [AddCommGroup G] : part (G ⧸ part G) = ⊥ := quotient_reduced G
example (G : Type*) [AddCommGroup G] : ∃ s : G ⧸ part G →+ G,
    (QuotientAddGroup.mk' _).comp s = AddMonoidHom.id _ := section_exists G

-- Evaluation adds actual rational coordinates, including coefficients with denominators.
example : evaluation ℚ ((Finsupp.single (AddMonoidHom.id ℚ) (3 / 2 : ℚ)) +
    Finsupp.single (-(AddMonoidHom.id ℚ)) (1 / 4 : ℚ)) = 5 / 4 := by
  rw [map_add, evaluation_single, evaluation_single]; norm_num

private def circleMap := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
example : evaluation (AddCircle (1 : ℚ)) (Finsupp.single circleMap 1) = 0 := by
  rw [evaluation_single]; exact AddCircle.coe_period _
example : ∃ v ∈ (evaluation (AddCircle (1 : ℚ))).ker,
    (1 / 2 : ℚ) • v ∉ (evaluation (AddCircle (1 : ℚ))).ker := kernel_not_closed_under_halving
example : Function.Surjective (evaluation (AddCircle (1 : ℚ))) := by
  apply evaluation_onto.mpr; exact ⟨inferInstance⟩

private lemma five_reduced : part (ZMod 5) = ⊥ :=
  part_eq_bot_of_killed 5 (by decide) (ZModModule.char_nsmul_eq_zero 5)
-- In a mixed group, the finite coordinate is the obstruction to lifting an element.
example (q : ℚ) (a : ZMod 5) : (q, a) ∈ part (ℚ × ZMod 5) ↔ a = 0 := by
  rw [prod_mem_part, five_reduced, part_eq_top]; simp
example : ¬ Function.Surjective (evaluation (ℚ × ZMod 5)) := by
  intro h; obtain ⟨v, hv⟩ := h (0, 1)
  have hmem : ((0 : ℚ), (1 : ZMod 5)) ∈ part (ℚ × ZMod 5) := ⟨v, hv⟩
  have hz := ((prod_mem_part _).mp hmem).2; rw [five_reduced] at hz
  exact (by decide : (1 : ZMod 5) ≠ 0) hz
example (G : Type*) [AddCommGroup G] (h : G →+ ZMod 5) :
    ∃! d : G ⧸ part G →+ ZMod 5, d.comp (QuotientAddGroup.mk' _) = h := desc_unique five_reduced h

-- Postcomposition merges labels rather than discarding the whole family.
example (v : (ℚ →+ ℚ × ℚ) →₀ ℚ) : evaluation ℚ
    (Finsupp.mapDomain (fun f => (AddMonoidHom.snd ℚ ℚ).comp f) v) = (evaluation _ v).2 :=
  evaluation_natural (AddMonoidHom.snd ℚ ℚ) v
example (G : AddCommGrpCat.{0}) [HasExt.{0} AddCommGrpCat.{0}] :
    Nonempty (DivisibleBy G ℤ) ↔ ∀ n : ℕ, 1 < n →
      Subsingleton (Ext.{0} (AddCommGrpCat.of (ZMod n)) G 1) := cyclic_test G

-- The Ext corollary allows a torsion coefficient group and an arbitrary first argument.
example (A : AddCommGrpCat.{0}) [HasExt.{0} AddCommGrpCat.{0}] :
    Subsingleton (Ext.{0} A (AddCommGrpCat.of (AddCircle (1 : ℚ))) 1) :=
  ext_zero_of_presentation (divisible_iff_quotient.mp ⟨inferInstance⟩) A

-- A nonzero finite coefficient group fails the cyclic test already at its exponent.
example [HasExt.{0} AddCommGrpCat.{0}] :
    ¬ Subsingleton (Ext.{0} (AddCommGrpCat.of (ZMod 5)) (AddCommGrpCat.of (ZMod 5)) 1) := by
  intro h
  let e := AddCommGrpCat.extOneZModEquivQuotient.{0} 5 (by decide) (AddCommGrpCat.of (ZMod 5))
  have ht := QuotientAddGroup.subsingleton_iff.mp (e.toEquiv.subsingleton_congr.mp h)
  have ho : (1 : ZMod 5) ∈ (nsmulAddMonoidHom (α := ZMod 5) 5).range := ht ▸ trivial
  obtain ⟨x, hx⟩ := ho
  exact (by decide : (0 : ZMod 5) ≠ 1) ((ZModModule.char_nsmul_eq_zero 5 x).symm.trans hx)

end RationalPresentationTests
