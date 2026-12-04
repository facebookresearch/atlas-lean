/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Cartesian left-additive categories

A left-additive category has commutative-monoid hom-sets, with additive precomposition.
Postcomposition need not preserve either sums or zero. `IsAdditive` singles out the maps
whose postcomposition does preserve both. A cartesian left-additive category has chosen
finite products whose projections are additive.

The chosen products are those of `CartesianMonoidalCategory`, not a second product structure.
The hom-set algebra is `AddCommMonoid`; abelian groups and two-sided additivity are not assumed.
For each object the hom-set addition determines an `AddMonObj` with addition `fst + snd`.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672,
  Definitions 1.1.1 and 1.2.1 and Proposition 1.2.2.
-/

@[expose] public section

universe v u

namespace CategoryTheory

/-- A category with commutative-monoid hom-sets in which precomposition preserves sums and
zero: `f ≫ (g + h) = f ≫ g + f ≫ h` and `f ≫ 0 = 0`. Postcomposition is unrestricted. -/
class LeftAdditive (C : Type u) [Category.{v} C] where
  /-- The commutative-monoid structure on each hom-set. -/
  homMonoid : ∀ X Y : C, AddCommMonoid (X ⟶ Y) := by infer_instance
  /-- Precomposition preserves sums. -/
  comp_add : ∀ {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z),
    f ≫ (g + h) = f ≫ g + f ≫ h
  /-- Precomposition preserves zero. -/
  comp_zero : ∀ {X Y Z : C} (f : X ⟶ Y), f ≫ (0 : Y ⟶ Z) = 0

attribute [instance_reducible, instance] LeftAdditive.homMonoid
attribute [reassoc (attr := simp)] LeftAdditive.comp_add LeftAdditive.comp_zero

namespace LeftAdditive

/-- Every preadditive category is left-additive with its existing hom-set addition. -/
instance (priority := 100) ofPreadditive (C : Type u) [Category.{v} C] [Preadditive C] :
    LeftAdditive C where
  homMonoid X Y := (Preadditive.homGroup X Y).toAddCommMonoid
  comp_add f g h := Preadditive.comp_add _ _ _ f g h
  comp_zero f := Limits.comp_zero (f := f)

variable {C : Type u} [Category.{v} C] [LeftAdditive C]

/-- Precomposition by `f : X ⟶ Y`, as an additive-monoid homomorphism from `Hom(Y,Z)`
to `Hom(X,Z)`, given by `g ↦ f ≫ g`. -/
def precompose {X Y : C} (Z : C) (f : X ⟶ Y) : (Y ⟶ Z) →+ (X ⟶ Z) where
  toFun g := f ≫ g
  map_zero' := comp_zero f
  map_add' := comp_add f

/-- Precomposition commutes with natural-number multiples in a left-additive category. -/
lemma comp_nsmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    f ≫ (n • g) = n • (f ≫ g) :=
  (precompose Z f).map_nsmul n g

end LeftAdditive

variable {C : Type u} [Category.{v} C] [LeftAdditive C]

/-- The morphism property of preserving sums and zero under postcomposition:
`(a + b) ≫ f = a ≫ f + b ≫ f` and `0 ≫ f = 0`, for every parameter object. -/
def IsAdditive : MorphismProperty C := fun {X _} f ↦
  (∀ {T : C} (a b : T ⟶ X), (a + b) ≫ f = a ≫ f + b ≫ f) ∧
  (∀ {T : C}, (0 : T ⟶ X) ≫ f = 0)

namespace IsAdditive

variable {W X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Postcomposition with an additive morphism preserves the sum of two parameterized maps. -/
lemma add_comp (hf : IsAdditive f) (a b : W ⟶ X) :
    (a + b) ≫ f = a ≫ f + b ≫ f := hf.1 a b

/-- Postcomposition with an additive morphism preserves the zero map from any parameter object. -/
lemma zero_comp (hf : IsAdditive f) : (0 : W ⟶ X) ≫ f = 0 := hf.2

/-- Every identity is additive. -/
lemma id (X : C) : IsAdditive (𝟙 X) := by
  constructor <;> intros <;> simp

/-- Additive morphisms are closed under composition, in the order `f ≫ g`. -/
lemma comp (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (f ≫ g) := by
  constructor
  · intro T a b
    rw [← Category.assoc, hf.add_comp, hg.add_comp]
    simp only [Category.assoc]
  · intro T
    rw [← Category.assoc, hf.zero_comp, hg.zero_comp]

/-- The zero morphism is additive in a left-additive category. -/
lemma zero (X Y : C) : IsAdditive (0 : X ⟶ Y) := by
  constructor <;> intros <;> simp

/-- Sums of additive morphisms are additive, without requiring cancellation in hom-sets. -/
lemma add {g : X ⟶ Y} (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (f + g) := by
  constructor
  · intro T a b
    simp only [LeftAdditive.comp_add, hf.add_comp, hg.add_comp]
    exact add_add_add_comm _ _ _ _
  · intro T
    simp only [LeftAdditive.comp_add, hf.zero_comp, hg.zero_comp, zero_add]

/-- Postcomposition with an additive morphism is an additive-monoid homomorphism
`Hom(T,X) →+ Hom(T,Y)`, given by `a ↦ a ≫ f`. -/
def postcompose (hf : IsAdditive f) (T : C) : (T ⟶ X) →+ (T ⟶ Y) where
  toFun a := a ≫ f
  map_zero' := hf.zero_comp
  map_add' := hf.add_comp

/-- Postcomposition with an additive morphism commutes with natural-number multiples. -/
lemma nsmul_comp (hf : IsAdditive f) (a : W ⟶ X) (n : ℕ) :
    (n • a) ≫ f = n • (a ≫ f) :=
  (hf.postcompose W).map_nsmul n a

/-- Additive morphisms form a multiplicative morphism property, containing identities and
closed under composition. -/
instance : (IsAdditive (C := C)).IsMultiplicative where
  id_mem := id
  comp_mem _ _ hf hg := hf.comp hg

end IsAdditive

open MonoidalCategory CartesianMonoidalCategory

/-- A left-additive category with the chosen finite products of `CartesianMonoidalCategory`
in which both product projections preserve sums and zero under postcomposition. -/
class CartesianLeftAdditive (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [LeftAdditive C] : Prop where
  /-- The first chosen-product projection is additive. -/
  fst_additive (X Y : C) : IsAdditive (fst X Y)
  /-- The second chosen-product projection is additive. -/
  snd_additive (X Y : C) : IsAdditive (snd X Y)

namespace CartesianLeftAdditive

variable [CartesianMonoidalCategory C] [CartesianLeftAdditive C]

/-- Pairing is compatible with addition on both components in a cartesian left-additive
category: `⟨f,g⟩ + ⟨h,k⟩ = ⟨f+h,g+k⟩`. -/
lemma lift_add {T X Y : C} (f h : T ⟶ X) (g k : T ⟶ Y) :
    lift f g + lift h k = lift (f + h) (g + k) := by
  apply hom_ext
  · rw [(fst_additive X Y).add_comp]
    simp
  · rw [(snd_additive X Y).add_comp]
    simp

/-- Pairing the two zero maps gives the zero map into the product. -/
@[simp]
lemma lift_zero (T X Y : C) : lift (0 : T ⟶ X) (0 : T ⟶ Y) = 0 := by
  apply hom_ext
  · rw [(fst_additive X Y).zero_comp]
    simp
  · rw [(snd_additive X Y).zero_comp]
    simp

/-- Pairing two additive maps is additive. -/
lemma additive_lift {T X Y : C} {f : T ⟶ X} {g : T ⟶ Y}
    (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (lift f g) := by
  constructor
  · intro W a b
    simp only [comp_lift, hf.add_comp, hg.add_comp, lift_add]
  · intro W
    simp only [comp_lift, hf.zero_comp, hg.zero_comp, lift_zero]

/-- The diagonal `⟨1,1⟩ : X ⟶ X ⊗ X` is additive. -/
lemma additive_diagonal (X : C) : IsAdditive (lift (𝟙 X) (𝟙 X)) :=
  additive_lift (IsAdditive.id X) (IsAdditive.id X)

/-- The product of two additive maps is additive for the existing monoidal product. -/
lemma additive_tensor {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (f ⊗ₘ g) := by
  rw [← lift_fst_comp_snd_comp]
  exact additive_lift ((fst_additive X Y).comp hf) ((snd_additive X Y).comp hg)

/-- For a left-additive category with chosen finite products, each object has an additive
monoid object with zero `0 : 𝟙_ C ⟶ X` and addition `fst X X + snd X X`. -/
@[instance_reducible]
def addMonObj (X : C) : AddMonObj X where
  zero := 0
  add := fst X X + snd X X
  zero_add := by
    simp only [LeftAdditive.comp_add, whiskerRight_fst, LeftAdditive.comp_zero,
      whiskerRight_snd, zero_add, leftUnitor_hom]
  add_zero := by
    simp only [LeftAdditive.comp_add, whiskerLeft_fst, whiskerLeft_snd,
      LeftAdditive.comp_zero, add_zero, rightUnitor_hom]
  add_assoc := by
    simp only [LeftAdditive.comp_add, whiskerRight_fst, whiskerRight_snd,
      whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst,
      associator_hom_snd_fst, associator_hom_snd_snd, ← add_assoc]

omit [CartesianLeftAdditive C] in
/-- The hom-set sum is the chosen object addition evaluated on a pairing:
`⟨f,g⟩ ≫ (fst + snd) = f + g`. -/
@[simp]
lemma lift_addition {T X : C} (f g : T ⟶ X) :
    lift f g ≫ (addMonObj X).add = f + g := by
  change lift f g ≫ (fst X X + snd X X) = f + g
  rw [LeftAdditive.comp_add, lift_fst, lift_snd]

/-- The chosen object addition is itself additive. -/
lemma additive_addition (X : C) : IsAdditive (addMonObj X).add :=
  (fst_additive X X).add (snd_additive X X)

omit [CartesianLeftAdditive C] in
/-- An additive map preserves the chosen object zero and object addition. -/
lemma isAddMonHom_of_additive {X Y : C} {f : X ⟶ Y} (hf : IsAdditive f) :
    letI := addMonObj X
    letI := addMonObj Y
    IsAddMonHom f := by
  let := addMonObj X
  let := addMonObj Y
  constructor
  · exact hf.zero_comp
  · change (fst X X + snd X X) ≫ f = (f ⊗ₘ f) ≫ (fst Y Y + snd Y Y)
    rw [hf.add_comp]
    simp

omit [CartesianLeftAdditive C] in
/-- For the chosen additive monoid objects, preserving object addition and object zero is
exactly preserving all parameterized hom-set sums and zeros. -/
lemma additive_iff_isAddMonHom {X Y : C} (f : X ⟶ Y) :
    IsAdditive f ↔ (letI := addMonObj X; letI := addMonObj Y; IsAddMonHom f) := by
  refine ⟨isAddMonHom_of_additive, ?_⟩
  intro hf
  let := addMonObj X
  let := addMonObj Y
  let : IsAddMonHom f := hf
  have hadd : (fst X X + snd X X) ≫ f = (f ⊗ₘ f) ≫ (fst Y Y + snd Y Y) :=
    IsAddMonHom.add_hom f
  have hzero : (0 : 𝟙_ C ⟶ X) ≫ f = 0 := IsAddMonHom.zero_hom f
  constructor
  · intro T a b
    calc
      (a + b) ≫ f = (lift a b ≫ (fst X X + snd X X)) ≫ f := by simp
      _ = lift a b ≫ (f ⊗ₘ f) ≫ (fst Y Y + snd Y Y) := by
        rw [Category.assoc, hadd]
      _ = a ≫ f + b ≫ f := by simp
  · intro T
    calc
      (0 : T ⟶ X) ≫ f = (toUnit T ≫ (0 : 𝟙_ C ⟶ X)) ≫ f := by
        rw [LeftAdditive.comp_zero]
      _ = toUnit T ≫ (0 : 𝟙_ C ⟶ Y) := by rw [Category.assoc, hzero]
      _ = 0 := LeftAdditive.comp_zero _

/-- Object addition on a product is componentwise: its first component is the sum of the
first coordinates and its second component the sum of the second coordinates. -/
lemma product_addition (X Y : C) :
    (addMonObj (X ⊗ Y)).add =
      lift ((fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y) +
        (snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y))
        ((fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y) +
        (snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y)) := by
  apply hom_ext
  · exact ((fst_additive X Y).add_comp _ _).trans (lift_fst _ _).symm
  · exact ((snd_additive X Y).add_comp _ _).trans (lift_snd _ _).symm

omit [CartesianLeftAdditive C] in
/-- The chosen additive monoid object is commutative for any braiding on the cartesian
monoidal category: swapping the two inputs fixes its addition `fst + snd`. -/
lemma isCommAddMonObj (X : C) [BraidedCategory C] :
    letI := addMonObj X
    IsCommAddMonObj X := by
  let := addMonObj X
  constructor
  change (β_ X X).hom ≫ (fst X X + snd X X) = fst X X + snd X X
  simp [add_comm]

/-- The chosen zero on a product has the two chosen zeros as its components. -/
lemma product_zero (X Y : C) :
    (addMonObj (X ⊗ Y)).zero = lift (addMonObj X).zero (addMonObj Y).zero :=
  (lift_zero (𝟙_ C) X Y).symm

/-- Every preadditive category with chosen finite products is cartesian left-additive. -/
instance (priority := 100) ofPreadditive (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [Preadditive C] : CartesianLeftAdditive C where
  fst_additive _ _ := ⟨fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _, Limits.zero_comp⟩
  snd_additive _ _ := ⟨fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _, Limits.zero_comp⟩

end CartesianLeftAdditive

end CategoryTheory
