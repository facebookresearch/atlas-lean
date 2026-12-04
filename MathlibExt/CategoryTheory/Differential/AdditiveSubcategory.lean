/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Submonoid.Basic
public import MathlibExt.CategoryTheory.Differential.LeftAdditive
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# The subcategory of additive morphisms

In a cartesian left-additive category, additive maps form a wide subcategory with
commutative-monoid hom-sets, zero morphisms, a zero object and binary biproducts.
The biproduct of `X` and `Y` is the ambient chosen product; its injections are
`⟨1,0⟩` and `⟨0,1⟩`, and its coproduct desc map is `fst ≫ f + snd ≫ g`.
No additive inverses are required.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672, Corollary 1.2.4.
-/

@[expose] public section

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [LeftAdditive C]

/-- The wide subcategory with all ambient objects and precisely the additive morphisms. -/
abbrev AdditiveSubcategory := WideSubcategory (IsAdditive (C := C))

namespace AdditiveSubcategory

variable {C}

/-- The additive submonoid of an ambient hom-set consisting of maps that preserve
parameterized sums and zero. -/
def homSubmonoid (X Y : AdditiveSubcategory C) : AddSubmonoid (X.obj ⟶ Y.obj) where
  carrier := {f | IsAdditive f}
  zero_mem' := IsAdditive.zero _ _
  add_mem' hf hg := hf.add hg

/-- Additive-subcategory morphisms identify with the additive submonoid of the ambient
hom-set, in both directions by retaining the underlying arrow and its additivity proof. -/
def homEquiv (X Y : AdditiveSubcategory C) :
    (X ⟶ Y) ≃ homSubmonoid X Y where
  toFun f := ⟨f.hom, f.property⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl

/-- Additive arrows inherit their ambient commutative-monoid hom-set structure. -/
instance (X Y : AdditiveSubcategory C) : AddCommMonoid (X ⟶ Y) :=
  (homEquiv X Y).addCommMonoid

/-- The underlying arrow of zero in the additive subcategory is the ambient zero. -/
@[simp]
lemma zero_hom (X Y : AdditiveSubcategory C) : (0 : X ⟶ Y).hom = 0 := rfl

/-- Addition in the additive subcategory is ambient addition of the underlying arrows. -/
@[simp]
lemma add_hom {X Y : AdditiveSubcategory C} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := rfl

/-- The additive subcategory is left-additive with its inherited hom-set addition. -/
instance : LeftAdditive (AdditiveSubcategory C) where
  comp_add f g h := by apply WideSubcategory.hom_ext; exact LeftAdditive.comp_add _ _ _
  comp_zero f := by apply WideSubcategory.hom_ext; exact LeftAdditive.comp_zero _

/-- Zero is preserved by composition on both sides in the additive subcategory. -/
instance : Limits.HasZeroMorphisms (AdditiveSubcategory C) where
  comp_zero f _ := by apply WideSubcategory.hom_ext; exact LeftAdditive.comp_zero f.hom
  zero_comp _ _ _ f := by apply WideSubcategory.hom_ext; exact f.property.zero_comp

open Limits

/-- An ambient terminal object is terminal in the additive subcategory, with its unique
incoming additive arrow given by zero. -/
instance [HasTerminal C] : HasTerminal (AdditiveSubcategory C) := by
  let T : AdditiveSubcategory C := ⟨⊤_ C⟩
  let hT : IsTerminal T := IsTerminal.ofUniqueHom (fun X ↦ (0 : X ⟶ T)) (fun _ f ↦ by
    apply WideSubcategory.hom_ext
    exact terminal.hom_ext _ _)
  exact hT.hasTerminal

/-- If the ambient left-additive category has a terminal object, the additive subcategory
has a zero object. Neither products nor a monoidal structure are required. -/
instance [HasTerminal C] : HasZeroObject (AdditiveSubcategory C) :=
  hasZeroObject_of_hasTerminal_object

open MonoidalCategory CartesianMonoidalCategory CartesianLeftAdditive

variable [CartesianMonoidalCategory C] [CartesianLeftAdditive C]

/-- The ambient chosen product is a binary bicone in the additive subcategory. Its projections
are the ambient projections and its injections are `⟨1,0⟩` and `⟨0,1⟩`. -/
@[implicit_reducible]
def binaryBicone (X Y : AdditiveSubcategory C) : BinaryBicone X Y where
  pt := ⟨X.obj ⊗ Y.obj⟩
  fst := ⟨fst X.obj Y.obj, fst_additive _ _⟩
  snd := ⟨snd X.obj Y.obj, snd_additive _ _⟩
  inl := ⟨lift (𝟙 X.obj) (0 : X.obj ⟶ Y.obj),
    additive_lift (IsAdditive.id _) (IsAdditive.zero _ _)⟩
  inr := ⟨lift (0 : Y.obj ⟶ X.obj) (𝟙 Y.obj),
    additive_lift (IsAdditive.zero _ _) (IsAdditive.id _)⟩
  inl_fst := by apply WideSubcategory.hom_ext; exact lift_fst _ _
  inl_snd := by apply WideSubcategory.hom_ext; exact lift_snd _ _
  inr_fst := by apply WideSubcategory.hom_ext; exact lift_fst _ _
  inr_snd := by apply WideSubcategory.hom_ext; exact lift_snd _ _

/-- The binary bicone's product lift is ambient pairing of the underlying additive arrows. -/
def binaryBiconeIsLimit (X Y : AdditiveSubcategory C) :
    IsLimit (binaryBicone X Y).toCone :=
  BinaryFan.isLimitMk
    (fun s ↦ ⟨lift s.fst.hom s.snd.hom, additive_lift s.fst.property s.snd.property⟩)
    (fun s ↦ by apply WideSubcategory.hom_ext; exact lift_fst _ _)
    (fun s ↦ by apply WideSubcategory.hom_ext; exact lift_snd _ _)
    (fun s f hf hg ↦ by
      apply WideSubcategory.hom_ext
      apply CartesianMonoidalCategory.hom_ext
      · have h : f.hom ≫ fst X.obj Y.obj = s.fst.hom := congrArg (fun k ↦ k.hom) hf
        exact h.trans (lift_fst _ _).symm
      · have h : f.hom ≫ snd X.obj Y.obj = s.snd.hom := congrArg (fun k ↦ k.hom) hg
        exact h.trans (lift_snd _ _).symm)

private lemma reconstruct {X Y Z : C} (f : X ⊗ Y ⟶ Z) (hf : IsAdditive f) :
    f = fst X Y ≫ (lift (𝟙 X) (0 : X ⟶ Y) ≫ f) +
      snd X Y ≫ (lift (0 : Y ⟶ X) (𝟙 Y) ≫ f) := by
  calc
    f = (lift (fst X Y) (0 : X ⊗ Y ⟶ Y) +
        lift (0 : X ⊗ Y ⟶ X) (snd X Y)) ≫ f := by
      rw [lift_add]
      simp
    _ = lift (fst X Y) (0 : X ⊗ Y ⟶ Y) ≫ f +
        lift (0 : X ⊗ Y ⟶ X) (snd X Y) ≫ f := hf.add_comp _ _
    _ = _ := by simp [← Category.assoc]

omit [CartesianLeftAdditive C] in
private lemma inl_desc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (hg : IsAdditive g) :
    lift (𝟙 X) (0 : X ⟶ Y) ≫ (fst X Y ≫ f + snd X Y ≫ g) = f := by
  rw [LeftAdditive.comp_add, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
    hg.zero_comp, add_zero]

omit [CartesianLeftAdditive C] in
private lemma inr_desc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (hf : IsAdditive f) :
    lift (0 : Y ⟶ X) (𝟙 Y) ≫ (fst X Y ≫ f + snd X Y ≫ g) = g := by
  rw [LeftAdditive.comp_add, lift_fst_assoc, lift_snd_assoc, hf.zero_comp,
    Category.id_comp, zero_add]

/-- The same bicone is a coproduct, whose unique desc map on additive arrows `f` and `g`
is `fst ≫ f + snd ≫ g`. -/
def binaryBiconeIsColimit (X Y : AdditiveSubcategory C) :
    IsColimit (binaryBicone X Y).toCocone :=
  BinaryCofan.isColimitMk
    (fun s ↦ ⟨fst X.obj Y.obj ≫ s.inl.hom + snd X.obj Y.obj ≫ s.inr.hom,
      ((fst_additive _ _).comp s.inl.property).add
        ((snd_additive _ _).comp s.inr.property)⟩)
    (fun s ↦ by
      apply WideSubcategory.hom_ext
      exact inl_desc s.inl.hom s.inr.hom s.inr.property)
    (fun s ↦ by
      apply WideSubcategory.hom_ext
      exact inr_desc s.inl.hom s.inr.hom s.inl.property)
    (fun s f hf hg ↦ by
      apply WideSubcategory.hom_ext
      have hf' : lift (𝟙 X.obj) (0 : X.obj ⟶ Y.obj) ≫ f.hom = s.inl.hom :=
        congrArg (fun k ↦ k.hom) hf
      have hg' : lift (0 : Y.obj ⟶ X.obj) (𝟙 Y.obj) ≫ f.hom = s.inr.hom :=
        congrArg (fun k ↦ k.hom) hg
      exact (reconstruct f.hom f.property).trans
        (congrArg₂ (fun a b ↦ fst X.obj Y.obj ≫ a + snd X.obj Y.obj ≫ b) hf' hg'))

/-- The chosen ambient product, with additive injections, is a binary biproduct in the
additive subcategory, with both the product and coproduct universal properties. -/
def binaryBiconeIsBilimit (X Y : AdditiveSubcategory C) :
    (binaryBicone X Y).IsBilimit :=
  ⟨binaryBiconeIsLimit X Y, binaryBiconeIsColimit X Y⟩

/-- The additive subcategory has binary biproducts, supplied by the ambient products. -/
instance : HasBinaryBiproducts (AdditiveSubcategory C) where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk
    ⟨binaryBicone X Y, binaryBiconeIsBilimit X Y⟩

end AdditiveSubcategory

end CategoryTheory
