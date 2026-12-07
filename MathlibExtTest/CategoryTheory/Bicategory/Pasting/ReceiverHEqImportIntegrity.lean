/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
import MathlibExt.CategoryTheory.Bicategory.Pasting.HEq
import MathlibExt.CategoryTheory.Bicategory.Pasting.HEqThree
import MathlibExt.CategoryTheory.Bicategory.Pasting.HomHEq
import MathlibExt.CategoryTheory.Bicategory.Pasting.HomHEqThree

/-!
# Public imports of horizontal pasting across equal bicategory receivers

The four receiver-transport modules are exercised as ordinary clients. The two
generic sections keep both receivers, every boundary object and arrow, and each
stored square as independent data, exactly as the imported statements present
them. The literal section then instantiates the same four results at concrete
2-cells built from the unitors of a single receiver, so the stored homs and the
`hcompIso` words appear with their literal associator and unitor factors rather
than as opaque variables.

No statement is reformulated or specialised here: each example is the imported
theorem applied to data in scope.
-/

open CategoryTheory Bicategory Category

namespace MathlibExtTest.Bicategory.Pasting.ReceiverHEqImportIntegrity

noncomputable section

universe w v u

#check @CategoryTheory.Bicategory.hcompIso_heq_of_full_receiver
#check @CategoryTheory.Bicategory.hcompIso_three_heq_of_full_receiver
#check @CategoryTheory.Bicategory.leftAdjointSquare_hcomp_heq_of_full_receiver
#check @CategoryTheory.Bicategory.leftAdjointSquare_hcomp₃_heq_of_full_receiver

section TwoSquareReceivers

variable {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
  (hCarrier : H = K) (hStructure : HEq C D)
  {a₀ a₁ a₂ b₀ b₁ b₂ : H} {a₀' a₁' a₂' b₀' b₁' b₂' : K}
  (ha₀ : HEq a₀ a₀') (ha₁ : HEq a₁ a₁') (ha₂ : HEq a₂ a₂')
  (hb₀ : HEq b₀ b₀') (hb₁ : HEq b₁ b₁') (hb₂ : HEq b₂ b₂')
  {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂}
  {u₀' : a₀' ⟶ b₀'} {u₁' : a₁' ⟶ b₁'} {u₂' : a₂' ⟶ b₂'}
  (hu₀ : HEq u₀ u₀') (hu₁ : HEq u₁ u₁') (hu₂ : HEq u₂ u₂')
  {p₁ : a₀ ⟶ a₁} {q₁ : b₀ ⟶ b₁} {p₂ : a₁ ⟶ a₂} {q₂ : b₁ ⟶ b₂}
  {p₁' : a₀' ⟶ a₁'} {q₁' : b₀' ⟶ b₁'} {p₂' : a₁' ⟶ a₂'} {q₂' : b₁' ⟶ b₂'}
  (hp₁ : HEq p₁ p₁') (hq₁ : HEq q₁ q₁') (hp₂ : HEq p₂ p₂') (hq₂ : HEq q₂ q₂')
  (α : u₀ ≫ q₁ ≅ p₁ ≫ u₁) (α' : u₀' ≫ q₁' ≅ p₁' ≫ u₁') (hα : HEq α α')
  (β : u₁ ≫ q₂ ≅ p₂ ≫ u₂) (β' : u₁' ≫ q₂' ≅ p₂' ≫ u₂') (hβ : HEq β β')

example : HEq (hcompIso β α) (hcompIso β' α') :=
  hcompIso_heq_of_full_receiver hCarrier hStructure ha₀ ha₁ ha₂ hb₀ hb₁ hb₂
    hu₀ hu₁ hu₂ hp₁ hq₁ hp₂ hq₂ α α' hα β β' hβ

example : HEq (leftAdjointSquare.hcomp α.hom β.hom)
    (leftAdjointSquare.hcomp α'.hom β'.hom) :=
  leftAdjointSquare_hcomp_heq_of_full_receiver hCarrier hStructure ha₀ ha₁ ha₂ hb₀ hb₁ hb₂
    hu₀ hu₁ hu₂ hp₁ hq₁ hp₂ hq₂ α α' hα β β' hβ

end TwoSquareReceivers

section ThreeSquareReceivers

variable {H K : Type u} [C : Bicategory.{w, v} H] [D : Bicategory.{w, v} K]
  (hCarrier : H = K) (hStructure : HEq C D)
  {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : H} {a₀' a₁' a₂' a₃' b₀' b₁' b₂' b₃' : K}
  (ha₀ : HEq a₀ a₀') (ha₁ : HEq a₁ a₁') (ha₂ : HEq a₂ a₂') (ha₃ : HEq a₃ a₃')
  (hb₀ : HEq b₀ b₀') (hb₁ : HEq b₁ b₁') (hb₂ : HEq b₂ b₂') (hb₃ : HEq b₃ b₃')
  {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃}
  {u₀' : a₀' ⟶ b₀'} {u₁' : a₁' ⟶ b₁'} {u₂' : a₂' ⟶ b₂'} {u₃' : a₃' ⟶ b₃'}
  (hu₀ : HEq u₀ u₀') (hu₁ : HEq u₁ u₁') (hu₂ : HEq u₂ u₂') (hu₃ : HEq u₃ u₃')
  {p₁ : a₀ ⟶ a₁} {p₂ : a₁ ⟶ a₂} {p₃ : a₂ ⟶ a₃}
  {q₁ : b₀ ⟶ b₁} {q₂ : b₁ ⟶ b₂} {q₃ : b₂ ⟶ b₃}
  {p₁' : a₀' ⟶ a₁'} {p₂' : a₁' ⟶ a₂'} {p₃' : a₂' ⟶ a₃'}
  {q₁' : b₀' ⟶ b₁'} {q₂' : b₁' ⟶ b₂'} {q₃' : b₂' ⟶ b₃'}
  (hp₁ : HEq p₁ p₁') (hp₂ : HEq p₂ p₂') (hp₃ : HEq p₃ p₃')
  (hq₁ : HEq q₁ q₁') (hq₂ : HEq q₂ q₂') (hq₃ : HEq q₃ q₃')
  (α : u₀ ≫ q₁ ≅ p₁ ≫ u₁) (α' : u₀' ≫ q₁' ≅ p₁' ≫ u₁') (hα : HEq α α')
  (β : u₁ ≫ q₂ ≅ p₂ ≫ u₂) (β' : u₁' ≫ q₂' ≅ p₂' ≫ u₂') (hβ : HEq β β')
  (γ : u₂ ≫ q₃ ≅ p₃ ≫ u₃) (γ' : u₂' ≫ q₃' ≅ p₃' ≫ u₃') (hγ : HEq γ γ')

example : HEq (hcompIso (hcompIso γ β) α) (hcompIso (hcompIso γ' β') α') :=
  hcompIso_three_heq_of_full_receiver hCarrier hStructure ha₀ ha₁ ha₂ ha₃ hb₀ hb₁ hb₂ hb₃
    hu₀ hu₁ hu₂ hu₃ hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ α α' hα β β' hβ γ γ' hγ

example : HEq (leftAdjointSquare.hcomp α.hom (leftAdjointSquare.hcomp β.hom γ.hom))
    (leftAdjointSquare.hcomp α'.hom (leftAdjointSquare.hcomp β'.hom γ'.hom)) :=
  leftAdjointSquare_hcomp₃_heq_of_full_receiver hCarrier hStructure
    ha₀ ha₁ ha₂ ha₃ hb₀ hb₁ hb₂ hb₃ hu₀ hu₁ hu₂ hu₃
    hp₁ hp₂ hp₃ hq₁ hq₂ hq₃ α α' hα β β' hβ γ γ' hγ

end ThreeSquareReceivers

section LiteralSquares

variable {B : Type u} [Bicategory.{w, v} B]

/-- The literal unit naturality square `f ≫ 𝟙 b ≅ 𝟙 a ≫ f`, whose 2-cell is the
right unitor of `f` followed by the inverse of its left unitor. -/
def unitorNaturalitySquare {a b : B} (f : a ⟶ b) : f ≫ 𝟙 b ≅ 𝟙 a ≫ f :=
  ρ_ f ≪≫ (λ_ f).symm

example {a b : B} (f : a ⟶ b) :
    (unitorNaturalitySquare f).hom = (ρ_ f).hom ≫ (λ_ f).inv :=
  rfl

/-- The stored hom of the two-square paste of literal unitor squares. -/
example {a b : B} (f : a ⟶ b) :
    (hcompIso (unitorNaturalitySquare f) (unitorNaturalitySquare f)).hom
      = leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
          (unitorNaturalitySquare f).hom :=
  hcompIso_hom (unitorNaturalitySquare f) (unitorNaturalitySquare f)

/-- The two-square receiver transport at literal unitor 2-cells. -/
example {a b : B} (f : a ⟶ b) :
    HEq (hcompIso (unitorNaturalitySquare f) (unitorNaturalitySquare f))
      (hcompIso (unitorNaturalitySquare f) (unitorNaturalitySquare f)) := by
  apply hcompIso_heq_of_full_receiver
    (α := unitorNaturalitySquare f) (α' := unitorNaturalitySquare f)
    (β := unitorNaturalitySquare f) (β' := unitorNaturalitySquare f) <;> rfl

/-- The stored-hom transport at literal unitor 2-cells. -/
example {a b : B} (f : a ⟶ b) :
    HEq (leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
          (unitorNaturalitySquare f).hom)
      (leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
          (unitorNaturalitySquare f).hom) := by
  apply leftAdjointSquare_hcomp_heq_of_full_receiver
    (α := unitorNaturalitySquare f) (α' := unitorNaturalitySquare f)
    (β := unitorNaturalitySquare f) (β' := unitorNaturalitySquare f) <;> rfl

/-- The three-square receiver transport at literal unitor 2-cells. -/
example {a b : B} (f : a ⟶ b) :
    HEq (hcompIso (hcompIso (unitorNaturalitySquare f) (unitorNaturalitySquare f))
          (unitorNaturalitySquare f))
      (hcompIso (hcompIso (unitorNaturalitySquare f) (unitorNaturalitySquare f))
          (unitorNaturalitySquare f)) := by
  apply hcompIso_three_heq_of_full_receiver
    (α := unitorNaturalitySquare f) (α' := unitorNaturalitySquare f)
    (β := unitorNaturalitySquare f) (β' := unitorNaturalitySquare f)
    (γ := unitorNaturalitySquare f) (γ' := unitorNaturalitySquare f) <;> rfl

/-- The three-square stored-hom transport at literal unitor 2-cells. -/
example {a b : B} (f : a ⟶ b) :
    HEq (leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
          (leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
            (unitorNaturalitySquare f).hom))
      (leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
          (leftAdjointSquare.hcomp (unitorNaturalitySquare f).hom
            (unitorNaturalitySquare f).hom)) := by
  apply leftAdjointSquare_hcomp₃_heq_of_full_receiver
    (α := unitorNaturalitySquare f) (α' := unitorNaturalitySquare f)
    (β := unitorNaturalitySquare f) (β' := unitorNaturalitySquare f)
    (γ := unitorNaturalitySquare f) (γ' := unitorNaturalitySquare f) <;> rfl

end LiteralSquares

end

end MathlibExtTest.Bicategory.Pasting.ReceiverHEqImportIntegrity

#print axioms CategoryTheory.Bicategory.hcompIso_heq_of_full_receiver
#print axioms CategoryTheory.Bicategory.hcompIso_three_heq_of_full_receiver
#print axioms CategoryTheory.Bicategory.leftAdjointSquare_hcomp_heq_of_full_receiver
#print axioms CategoryTheory.Bicategory.leftAdjointSquare_hcomp₃_heq_of_full_receiver
