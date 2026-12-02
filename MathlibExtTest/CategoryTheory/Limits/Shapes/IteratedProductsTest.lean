/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.Shapes.IteratedProducts

open CategoryTheory Limits

noncomputable section

universe u v w₁ w₂ w₃

namespace IteratedProductsClients

variable {C : Type u} [Category.{v} C]
  {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
  [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)]
  [HasProduct (fun p : Σ i, K i => X p.1 p.2)]

-- The complete maps and isomorphism agree with the canonical Mathlib data,
-- with all original existence hypotheses and universe parameters present.
example : chosenPiPiHom (X := X) = (piPiIso K X).inv := rfl

example : chosenPiPiInv (X := X) = (piPiIso K X).hom := rfl

example : chosenPiPiIso (X := X) = (piPiIso K X).symm := rfl

-- The remaining first-projection rule and Mathlib's lift rule normalize both
-- generic two-projection expressions without the redundant simp attributes.
example (i : I) (j : K i) {Z : C} (f : X i j ⟶ Z) :
    chosenPiPiHom (X := X) ≫ Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j ≫ f =
      Pi.π (fun p : Σ i, K i => X p.1 p.2) ⟨i, j⟩ ≫ f := by
  simp only [chosenPiPiHom_π_assoc, Pi.lift_comp_π_assoc]

example (i : I) (j : K i) :
    chosenPiPiHom (X := X) ≫ Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j =
      Pi.π (fun p : Σ i, K i => X p.1 p.2) ⟨i, j⟩ := by
  simp only [chosenPiPiHom_π_assoc, Pi.lift_comp_π]

-- Naturality is exercised with actual componentwise product maps. No
-- invertibility of the component morphisms or supplied comparison is assumed.
example {Y : (i : I) → K i → C}
    [∀ i, HasProduct (Y i)] [HasProduct (fun i => ∏ᶜ Y i)]
    [HasProduct (fun p : Σ i, K i => Y p.1 p.2)]
    (f : ∀ i j, X i j ⟶ Y i j) :
    Limits.Pi.map (fun p : Σ i, K i => f p.1 p.2) ≫ chosenPiPiHom (X := Y) =
      chosenPiPiHom (X := X) ≫ Limits.Pi.map (fun i => Limits.Pi.map (f i)) := by
  apply chosenPiPiHom_naturality (Equiv.refl I) (fun i => Equiv.refl (K i)) f
  · intro i j
    dsimp only [Equiv.refl]
    simp only [Pi.map_π]
    rfl
  · intro i j
    dsimp only [Equiv.refl]
    simp only [Pi.map_π_assoc, Pi.map_π]
    rfl

end IteratedProductsClients

namespace CanonicalProductClients

variable {C : Type u} [Category.{v} C]
  {I : Type w₁} {K : I → Type w₂} {X : (i : I) → K i → C}
  [∀ i, HasProduct (X i)] [HasProduct (fun i => ∏ᶜ X i)]

-- The canonical rules require only inner and outer products; the flat
-- product is inferred, even when a fiber is empty.
example (i : I) (j : K i) {Z : C} (f : X i j ⟶ Z) :
    (piPiIso K X).inv ≫ Pi.π (fun i => ∏ᶜ X i) i ≫ Pi.π (X i) j ≫ f =
      Pi.π (fun p : Σ i, K i => X p.1 p.2) ⟨i, j⟩ ≫ f := by
  exact piPiIso_inv_π_π_assoc i j f

example (p : Σ i, K i) :
    (piPiIso K X).hom ≫ Pi.π (fun p : Σ i, K i => X p.1 p.2) p =
      Pi.π (fun i => ∏ᶜ X i) p.1 ≫ Pi.π (X p.1) p.2 := by
  exact piPiIso_hom_π p

end CanonicalProductClients

namespace ReindexingClients

variable {C : Type u} [Category.{v} C] [HasProducts.{0} C]

private def flipBool : Bool ≃ Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

variable {X Y : Bool → Bool → C}

-- The component maps need not be invertible. Their source indices are
-- swapped in both coordinates to construct actual target-indexed maps.
private def swappedComponent (f : ∀ i j, X i j ⟶ Y (!i) (!j)) (i j : Bool) :
    X (!i) (!j) ⟶ Y i j := by
  cases i <;> cases j <;> exact f _ _

private def flatMap (f : ∀ i j, X i j ⟶ Y (!i) (!j)) :
    (∏ᶜ fun p : Σ _i : Bool, Bool => X p.1 p.2) ⟶
      ∏ᶜ fun p : Σ _i : Bool, Bool => Y p.1 p.2 :=
  Pi.lift fun p =>
    Pi.π (fun p : Σ _i : Bool, Bool => X p.1 p.2) ⟨!p.1, !p.2⟩ ≫
      swappedComponent f p.1 p.2

private def iterMap (f : ∀ i j, X i j ⟶ Y (!i) (!j)) :
    (∏ᶜ fun i : Bool => ∏ᶜ X i) ⟶ ∏ᶜ fun i : Bool => ∏ᶜ Y i :=
  Pi.lift fun i => Pi.lift fun j =>
    Pi.π (fun i : Bool => ∏ᶜ X i) (!i) ≫ Pi.π (X (!i)) (!j) ≫
      swappedComponent f i j

-- Both the outer equivalence and every fiber equivalence are Bool.not.
-- The projection premises are established from the actual comparison maps.
example (f : ∀ i j, X i j ⟶ Y (!i) (!j)) :
    flatMap f ≫ (piPiIso (fun _i : Bool => Bool) Y).inv =
      (piPiIso (fun _i : Bool => Bool) X).inv ≫ iterMap f := by
  apply piPiIso_inv_naturality flipBool (fun _ => flipBool) f (flatMap f) (iterMap f)
  · intro i j
    cases i <;> cases j <;> dsimp [flipBool] <;>
      simp [flatMap, swappedComponent] <;> rfl
  · intro i j
    cases i <;> cases j <;> dsimp [flipBool] <;>
      simp [iterMap, swappedComponent] <;> rfl

-- An index map may also repeat a source coordinate. This uses both target
-- outer coordinates, one source outer coordinate, and a reversed fiber.
example (f : ∀ i j, X true (!j) ⟶ Y i j) :
    Pi.map' (f := fun p : Σ _i : Bool, Bool => X p.1 p.2)
        (g := fun p : Σ _i : Bool, Bool => Y p.1 p.2)
        (fun p : Σ _i : Bool, Bool => ⟨true, !p.2⟩)
        (fun p => f p.1 p.2) ≫ (piPiIso (fun _i : Bool => Bool) Y).inv =
      (piPiIso (fun _i : Bool => Bool) X).inv ≫
        Pi.map' (f := fun i : Bool => ∏ᶜ X i) (g := fun i : Bool => ∏ᶜ Y i)
          (fun _i : Bool => true)
          (fun i => Pi.map' (f := X true) (g := Y i) (fun j : Bool => !j) (f i)) := by
  exact piPiIso_inv_map' (X := X) (Y := Y)
    (fun _i : Bool => true) (fun _i j => !j) f

end ReindexingClients

namespace AssociativityClients

variable {C : Type u} [Category.{v} C]
  {I : Type w₁} {K : I → Type w₂} {L : (i : I) → K i → Type w₃}
  {X : (i : I) → (j : K i) → L i j → C}
  [∀ i j, HasProduct (X i j)]
  [∀ i, HasProduct (fun j => ∏ᶜ X i j)]
  [HasProduct (fun i => ∏ᶜ fun j => ∏ᶜ X i j)]
  [∀ i, HasProduct (fun p : Σ j, L i j => X i p.1 p.2)]
  [HasProduct (fun i => ∏ᶜ fun p : Σ j, L i j => X i p.1 p.2)]
  [HasProduct (fun p : Σ i, K i => ∏ᶜ X p.1 p.2)]
  [HasProduct (fun q : Σ p : Σ i, K i, L p.1 p.2 => X q.1.1 q.1.2 q.2)]
  [HasProduct (fun q : Σ i, Σ j, L i j => X q.1 q.2.1 q.2.2)]

-- This independently constructed map moves each left-associated leaf to
-- its right-associated index, retaining all eight product assumptions.
private def reassoc :
    (∏ᶜ fun q : Σ i, Σ j, L i j => X q.1 q.2.1 q.2.2) ⟶
      ∏ᶜ fun q : Σ p : Σ i, K i, L p.1 p.2 => X q.1.1 q.1.2 q.2 :=
  Pi.lift fun q =>
    Pi.π (fun q : Σ i, Σ j, L i j => X q.1 q.2.1 q.2.2)
      ⟨q.1.1, ⟨q.1.2, q.2⟩⟩

example :
    reassoc (X := X) ≫
        (piPiIso (fun p : Σ i, K i => L p.1 p.2)
          (fun (p : Σ i, K i) k => X p.1 p.2 k)).inv ≫
        (piPiIso K (fun i j => ∏ᶜ X i j)).inv =
      (piPiIso (fun i => Σ j, L i j)
          (fun i (p : Σ j, L i j) => X i p.1 p.2)).inv ≫
        Limits.Pi.map (fun i => (piPiIso (L i) (X i)).inv) := by
  apply piPiIso_inv_assoc (reassoc (X := X))
  intro i j k
  simp only [reassoc, Pi.lift_comp_π]

-- Three levels of the canonical comparison retain an arbitrary final map,
-- exercising the reassociated two-projection rules at both regroupings.
example (i : I) (j : K i) (k : L i j) {Z : C} (f : X i j k ⟶ Z) :
    reassoc (X := X) ≫
        (piPiIso (fun p : Σ i, K i => L p.1 p.2)
          (fun (p : Σ i, K i) k => X p.1 p.2 k)).inv ≫
        (piPiIso K (fun i j => ∏ᶜ X i j)).inv ≫
        Pi.π (fun i => ∏ᶜ fun j => ∏ᶜ X i j) i ≫
        Pi.π (fun j => ∏ᶜ X i j) j ≫ Pi.π (X i j) k ≫ f =
      Pi.π (fun q : Σ i, Σ j, L i j => X q.1 q.2.1 q.2.2) ⟨i, ⟨j, k⟩⟩ ≫ f := by
  simp only [piPiIso_inv_π_π_assoc, reassoc, Pi.lift_comp_π_assoc]

end AssociativityClients

namespace UniqueProductClients

variable {C : Type u} [Category.{v} C] {β : Type w₁} [Unique β]

-- Every index is permitted, including one supplied independently of default.
example (f : β → C) (b : β) :
    (productUniqueIso f).hom =
      Pi.π f b ≫ eqToHom (congrArg f (Subsingleton.allEq b default)) := by
  exact productUniqueIso_hom_π f b

example (f : β → C) (b : β) {Z : C} (g : f default ⟶ Z) :
    (productUniqueIso f).hom ≫ g =
      Pi.π f b ≫ eqToHom (congrArg f (Subsingleton.allEq b default)) ≫ g := by
  exact productUniqueIso_hom_π_assoc f b g

end UniqueProductClients

namespace EmptyFiberClients

variable {C : Type u} [Category.{v} C] [HasProducts C]

-- One fiber has no elements, while the other has one. The map still retains
-- the genuine nonempty leaf and its original inner and outer projections.
private def fiber : Bool → Type
  | false => Empty
  | true => Unit

example (Z : C) :
    chosenPiPiHom (X := fun b (_ : fiber b) => Z) ≫
        Pi.π (fun b => ∏ᶜ fun (_ : fiber b) => Z) true ≫
        Pi.π (fun (_ : fiber true) => Z) () =
      Pi.π (fun _p : Σ b, fiber b => Z) ⟨true, ()⟩ := by
  exact chosenPiPiHom_π_π (X := fun b (_ : fiber b) => Z) true ()

end EmptyFiberClients
