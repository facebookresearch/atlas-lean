/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.EqToHom
import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqToHom
import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified

/-!
# Read a complete comparison through its equality boundary

The old boundary is a specified transport rectangle followed by a
left bend and the chosen counit. The resulting whole comparison
retains exactly the original core.
-/

noncomputable section
universe u v w

open CategoryTheory Bicategory
open scoped Bicategory

namespace CategoryTheory.Bicategory.EqualityBendingReadback

variable {M : Type u} [Bicategory.{w, v} M]

/-- Cancel left whiskering through the given equivalence using its own chosen counit. -/
def leftRead {a b c : M} (E : Bicategory.Equivalence a b)
    {f g : b ⟶ c} (i : E.hom ≫ f ≅ E.hom ≫ g) : f ≅ g :=
  E.toSpecified.bendL i ≪≫ (α_ E.inv E.hom g).symm ≪≫ whiskerRightIso E.counit g ≪≫ λ_ g

/-- The left bend and actual chosen counit recover the same supplied whole modification. -/
theorem leftRead_whiskered {a b c : M} (E : Bicategory.Equivalence a b)
    {f g : b ⟶ c} (i : f ≅ g) : leftRead E (whiskerLeftIso E.hom i) = i := by
  apply Iso.ext
  dsimp only [leftRead, SpecifiedEquivalence.bendL, Equivalence.toSpecified,
    SpecifiedEquivalence.ofEquivalence, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.iso,
    id, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
  calc
    _ = (λ_ f).inv ≫ E.counit.inv ▷ f ≫
        (α_ E.inv E.hom f).hom ≫ E.inv ◁ E.hom ◁ i.hom ≫ (α_ E.inv E.hom g).inv ≫
        E.counit.hom ▷ g ≫ (λ_ g).hom := by bicategory
    _ = _ := by
      rw [associator_inv_naturality_right_assoc]
      simp only [Iso.hom_inv_id_assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
        leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The old source rectangle, its transported core, and its chosen left recovery. -/
def recover {a a' b b' : M} (h₀ : a = a') (h₁ : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (i : f ≅ g) : f' ≅ g' := by
  let E := Bicategory.Equivalence.eqToEquiv h₀
  let boundary : eqToHom h₀ ≫ f' ≅ eqToHom h₀ ≫ g' :=
    (isoCompEqToHomOfHEq h₀ h₁ hf).symm ≪≫ transportIsoOfHEq h₀ h₁ rfl rfl i hg
  let j : E.hom ≫ f' ≅ E.hom ≫ g' := by
    rw [Bicategory.Equivalence.eqToEquiv_hom]
    exact boundary
  exact leftRead E j

/-- Erasing the original equality boundaries preserves the complete transported core. -/
theorem recover_core {a a' b b' : M} (h₀ : a = a') (h₁ : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (i : f ≅ g) :
    HEq (recover h₀ h₁ hf hg i) i := by
  cases h₀
  cases h₁
  cases eq_of_heq hf
  cases eq_of_heq hg
  apply heq_of_eq
  change leftRead (Bicategory.Equivalence.eqToEquiv rfl)
      ((isoCompEqToHomOfHEq rfl rfl (HEq.rfl : HEq f f)).symm ≪≫
        transportIsoOfHEq rfl rfl rfl rfl i HEq.rfl) = i
  have h : (isoCompEqToHomOfHEq rfl rfl (HEq.rfl : HEq f f)).symm ≪≫
      transportIsoOfHEq rfl rfl rfl rfl i HEq.rfl =
        whiskerLeftIso (𝟙 a) i := by
    apply Iso.ext
    change ((λ_ f).hom ≫ (ρ_ f).inv) ≫
      f ◁ 𝟙 (𝟙 b) ≫ i.hom ▷ 𝟙 b ≫ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ 𝟙 (𝟙 a) ▷ g =
        𝟙 a ◁ i.hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    rw [rightUnitor_naturality_assoc]
    simp only [Iso.inv_hom_id_assoc]
    rw [← leftUnitor_naturality_assoc]
    simp only [Iso.hom_inv_id, Category.comp_id]
  exact (congrArg (fun j : 𝟙 a ≫ f ≅ 𝟙 a ≫ g =>
    leftRead (Bicategory.Equivalence.eqToEquiv (rfl : a = a)) j) h).trans
      (leftRead_whiskered (Bicategory.Equivalence.eqToEquiv rfl) i)

end CategoryTheory.Bicategory.EqualityBendingReadback
