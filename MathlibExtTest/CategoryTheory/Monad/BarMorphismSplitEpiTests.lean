/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarMorphismSplitEpi

/-! The free generators in degrees one and two have sections that do not come from
any additive section of the original algebra morphism. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad CategoryTheory.Monad.AdditiveBar

namespace BarMorphismSplitEpiTests

private abbrev V := ZMod 2
private abbrev ofGen := @FreeAbelianGroup.of
local notation "Tₐ" => AddCommGrpCat.adj.toMonad

private def representative : (V : Type) ⟶ (ℤ : Type) := ↾fun x ↦ (x.val : ℤ)

private theorem representative_comp : representative ≫ modTwoHom.f = 𝟙 _ := by
  ext x
  change (((x.val : ℕ) : ℤ) : V) = x
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private abbrev splitAt (n : ℕ) :=
  emHomDegreeSplitEpi modTwoHom representative representative_comp n

private theorem actualMap (n : ℕ) :
    emHomDegree modTwoHom n = (Tₐ).free.map ((monadPow Tₐ n).map modTwoHom.f) := by
  change ((emHom modTwoHom).left.app (Opposite.op (SimplexCategory.mk n))).app
    (Discrete.mk PUnit.unit) = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change (Tₐ).free.map ((monadPow Tₐ n).map modTwoHom.f) ≫ 𝟙 _ = _
  exact Category.comp_id _

-- Degree one uses the generator of the generator of the nonzero residue.
example : (splitAt 1).section_.f (ofGen (ofGen (1 : V))) = ofGen (ofGen (1 : ℤ)) := by
  change FreeAbelianGroup.map (FreeAbelianGroup.map (fun x : V ↦ (x.val : ℤ)))
    (ofGen (ofGen (1 : V))) = _
  rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply]
  rfl

example : (emHomDegree modTwoHom 1).f (ofGen (ofGen (1 : ℤ))) = ofGen (ofGen (1 : V)) := by
  rw [actualMap]
  change FreeAbelianGroup.map (FreeAbelianGroup.map (fun x : ℤ ↦ (x : V)))
    (ofGen (ofGen (1 : ℤ))) = _
  rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply, Int.cast_one]

-- Degree two uses the generator of the sum of two different generators in the preceding degree.
private def residueWord (x : V) := ofGen (ofGen x)
private def integerWord (x : ℤ) := ofGen (ofGen x)

example : (splitAt 2).section_.f (ofGen (residueWord 0 + residueWord 1)) =
    ofGen (integerWord 0 + integerWord 1) := by
  change FreeAbelianGroup.map (FreeAbelianGroup.map (FreeAbelianGroup.map
    (fun x : V ↦ (x.val : ℤ)))) (ofGen (residueWord 0 + residueWord 1)) = _
  simp only [residueWord, integerWord, FreeAbelianGroup.map_of_apply, map_add]
  rfl

example : (emHomDegree modTwoHom 2).f (ofGen (integerWord 0 + integerWord 1)) =
    ofGen (residueWord 0 + residueWord 1) := by
  rw [actualMap]
  change FreeAbelianGroup.map (FreeAbelianGroup.map (FreeAbelianGroup.map
    (fun x : ℤ ↦ (x : V)))) (ofGen (integerWord 0 + integerWord 1)) = _
  simp only [residueWord, integerWord, FreeAbelianGroup.map_of_apply, map_add,
    Int.cast_zero, Int.cast_one]

private theorem counit_read {G : Type} [AddCommGroup G] (z : FreeAbelianGroup G) :
    ((comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of G)).a z =
      FreeAbelianGroup.lift (fun x : G ↦ x) z := by
  change AddCommGrpCat.adj.counit.app (AddCommGrpCat.of G) z = _
  rw [← AddCommGrpCat.adj.homEquiv_symm_id]
  unfold AddCommGrpCat.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

-- The two pairs of free generators force the values of any candidate section to be zero.
example (s : SplitEpi modTwoHom) : False := by
  let carrier : V → ℤ := fun x ↦ s.section_.f x
  have h (x : V) : carrier (x + x) = carrier x + carrier x := by
    have e := ConcreteCategory.congr_hom s.section_.h (ofGen x + ofGen x)
    change ((comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of ℤ)).a
      (FreeAbelianGroup.map carrier (ofGen x + ofGen x)) =
        carrier (((comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of V)).a
          (ofGen x + ofGen x)) at e
    simp only [counit_read, map_add, FreeAbelianGroup.map_of_apply,
      FreeAbelianGroup.lift_apply_of] at e
    change carrier x + carrier x = carrier (x + x) at e
    exact e.symm
  have h0 : carrier 0 = 0 := by
    have e := h 0
    rw [zero_add] at e
    omega
  have h1 : carrier 1 = 0 := by
    have e := h 1
    rw [show (1 : V) + 1 = 0 by decide, h0] at e
    omega
  have e := ConcreteCategory.congr_hom (congrArg Monad.Algebra.Hom.f s.id) (1 : V)
  change (carrier 1 : V) = 1 at e
  rw [h1, Int.cast_zero] at e
  exact zero_ne_one e

example : ¬ Nonempty (SplitEpi modTwoHom) ∧ ∀ n, Nonempty (SplitEpi (emHomDegree modTwoHom n)) :=
  modTwoHom_not_splitEpi_and_emHomDegree_splitEpi

end BarMorphismSplitEpiTests
