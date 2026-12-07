/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The ordinary homotopy category of a bicategory

The objects remain the original objects. A morphism is an isomorphism
class of actual one-cells in the original hom category: only invertible
two-cells identify representatives. The actual associator and unitors
give the ordinary category laws. Every pseudofunctor induces the original
map on these classes.

An isomorphism in this category is realized by a bicategorical adjoint
equivalence with the specified forward one-cell. The inverse class is
represented by an actual inverse one-cell, and the chosen unit is retained
when the counit is adjointified. This is a generic categorical construction;
comparison with a chosen complete-Segal shadow is separate.

This is the ordinary homotopy category used in Pstragowski,
arXiv:1411.6691v1, in the proof that the Serre autoequivalence and its
pseudoinverse are inverse. The construction here neither assumes nor
proves a full dualizability or Serre theorem.
-/

@[expose] public section

universe w v u w' v' u'

namespace CategoryTheory.Bicategory

/-- Original objects, with the hom categories replaced by their isomorphism classes. -/
structure HomotopyCategory (B : Type u) where
  /-- The same object of the original bicategory. -/
  obj : B

namespace HomotopyCategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The quotient is only on one-cells; objects are never quotiented. -/
abbrev Hom (a b : HomotopyCategory B) :=
  Quotient (isIsomorphicSetoid (a.obj ⟶ b.obj))

/-- Compose the original one-cells, descending through their actual two-cell isomorphisms. -/
def comp {a b c : HomotopyCategory B} : Hom a b → Hom b c → Hom a c :=
  Quotient.map₂ (fun f g => f ≫ g)
    (fun _ f' ⟨i⟩ g _ ⟨j⟩ => ⟨whiskerRightIso i g ≪≫ whiskerLeftIso f' j⟩)

/-- The ordinary category laws come from the original associator and both original unitors. -/
instance category : Category.{v} (HomotopyCategory B) where
  Hom := Hom
  id a := Quotient.mk _ (𝟙 a.obj)
  comp := comp
  id_comp f := by
    induction f using Quotient.inductionOn with
    | _ f => exact Quotient.sound ⟨λ_ f⟩
  comp_id f := by
    induction f using Quotient.inductionOn with
    | _ f => exact Quotient.sound ⟨ρ_ f⟩
  assoc f g h := by
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        induction h using Quotient.inductionOn with
        | _ h => exact Quotient.sound ⟨α_ f g h⟩

/-- The class of the specified original one-cell, with its same individual endpoints. -/
def homMk {a b : B} (f : a ⟶ b) : mk a ⟶ mk b := Quotient.mk _ f

omit [Bicategory B] in
/-- The object projection of an original object is unchanged. -/
@[simp] theorem obj_mk (a : B) : (mk a).obj = a := rfl

/-- The class of the original identity is the identity at that same object. -/
@[simp] theorem homMk_id (a : B) : homMk (𝟙 a) = 𝟙 (mk a) := rfl

/-- Class composition is the composition of the specified original one-cells. -/
@[simp] theorem homMk_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    homMk (f ≫ g) = homMk f ≫ homMk g := rfl

/-- Equal classes mean precisely an actual invertible two-cell between the original representatives. -/
theorem homMk_eq_iff {a b : B} (f g : a ⟶ b) :
    homMk f = homMk g ↔ Nonempty (f ≅ g) := Quotient.eq

/-- Reflect equality of the specified one-cell classes to a full isomorphism
with both original one-cell endpoints unchanged. -/
noncomputable def isoOfHomMkEq {a b : B} (f g : a ⟶ b)
    (h : homMk f = homMk g) : f ≅ g :=
  Classical.choice ((homMk_eq_iff f g).1 h)

variable {a b : B}

/-- The homotopy-category class of each actual bicategorical adjoint equivalence. -/
def iso (e : a ≌ b) : mk a ≅ mk b where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := Quotient.sound ⟨e.unit.symm⟩
  inv_hom_id := Quotient.sound ⟨e.counit⟩

/-- The quotient isomorphism retains the forward one-cell of the original adjoint equivalence. -/
@[simp] theorem iso_hom (e : a ≌ b) : (iso e).hom = homMk e.hom := rfl

/-- Its inverse is the class of the originally chosen inverse one-cell. -/
@[simp] theorem iso_inv (e : a ≌ b) : (iso e).inv = homMk e.inv := rfl

/-- Choose an actual one-cell representing a supplied homotopy-category morphism. -/
noncomputable def representative (f : mk a ⟶ mk b) : a ⟶ b := Quotient.out f

/-- Projecting the chosen original representative recovers the supplied class. -/
@[simp] theorem homMk_representative (f : mk a ⟶ mk b) :
    homMk (representative f) = f := Quotient.out_eq f

/-- Class inverse equations lift to an adjoint equivalence of the specified two original one-cells.
The unit is chosen from the actual two-cell isomorphism class; only the counit is adjointified. -/
noncomputable def equivalenceOfClassInverse (f : a ⟶ b) (g : b ⟶ a)
    (unit : homMk f ≫ homMk g = 𝟙 (mk a))
    (counit : homMk g ≫ homMk f = 𝟙 (mk b)) : a ≌ b :=
  Equivalence.mkOfAdjointifyCounit (f := f) (g := g)
    (Classical.choice ((homMk_eq_iff (𝟙 a) (f ≫ g)).1 (by simpa using unit.symm)))
    (Classical.choice ((homMk_eq_iff (g ≫ f) (𝟙 b)).1 (by simpa using counit)))

/-- Adjointification preserves the prescribed forward one-cell. -/
@[simp] theorem equivalenceOfClassInverse_hom (f : a ⟶ b) (g : b ⟶ a)
    (unit : homMk f ≫ homMk g = 𝟙 (mk a))
    (counit : homMk g ≫ homMk f = 𝟙 (mk b)) :
    (equivalenceOfClassInverse f g unit counit).hom = f := rfl

/-- Adjointification also preserves the prescribed inverse one-cell. -/
@[simp] theorem equivalenceOfClassInverse_inv (f : a ⟶ b) (g : b ⟶ a)
    (unit : homMk f ≫ homMk g = 𝟙 (mk a))
    (counit : homMk g ≫ homMk f = 𝟙 (mk b)) :
    (equivalenceOfClassInverse f g unit counit).inv = g := rfl

/-- An inverse in the ordinary homotopy category gives an actual adjoint equivalence
whose forward map is the same specified original one-cell. -/
noncomputable def equivalenceOfIsIso (f : a ⟶ b) [IsIso (homMk f)] : a ≌ b :=
  equivalenceOfClassInverse f (representative (inv (homMk f))) (by simp) (by simp)

/-- Reflection does not replace the original forward one-cell by another representative. -/
@[simp] theorem equivalenceOfIsIso_hom (f : a ⟶ b) [IsIso (homMk f)] :
    (equivalenceOfIsIso f).hom = f := rfl

/-- The reflected inverse represents the actual inverse in the homotopy category. -/
@[simp] theorem equivalenceOfIsIso_inv (f : a ⟶ b) [IsIso (homMk f)] :
    (equivalenceOfIsIso f).inv = representative (inv (homMk f)) := rfl

/-- Quotient isomorphism is exactly actual bicategorical equivalence of the specified one-cell. -/
theorem isIso_homMk_iff (f : a ⟶ b) :
    IsIso (homMk f) ↔ ∃ e : a ≌ b, e.hom = f := by
  constructor
  · intro h
    let _ : IsIso (homMk f) := h
    exact ⟨equivalenceOfIsIso f, rfl⟩
  · rintro ⟨e, rfl⟩
    change IsIso (iso e).hom
    infer_instance

section Pseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]

/-- A pseudofunctor induces its same object and one-cell maps on the ordinary homotopy categories. -/
def map (F : B ⥤ᵖ C) : HomotopyCategory B ⥤ HomotopyCategory C where
  obj a := mk (F.obj a.obj)
  map := Quotient.map F.map (fun _ _ ⟨i⟩ => ⟨F.map₂Iso i⟩)
  map_id a := Quotient.sound ⟨F.mapId a.obj⟩
  map_comp f g := by
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g => exact Quotient.sound ⟨F.mapComp f g⟩

/-- The induced functor applies the original pseudofunctor to each individual object. -/
@[simp] theorem map_obj_mk (F : B ⥤ᵖ C) (a : B) :
    (map F).obj (mk a) = mk (F.obj a) := rfl

/-- Its action on a class is the class of that same original pseudofunctor image. -/
@[simp] theorem map_homMk (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    (map F).map (homMk f) = homMk (F.map f) := rfl

/-- Every represented invertible two-cell remains an equality of the exact mapped classes. -/
theorem map_homMk_eq (F : B ⥤ᵖ C) {a b : B} {f g : a ⟶ b} (i : f ≅ g) :
    (map F).map (homMk f) = (map F).map (homMk g) :=
  (homMk_eq_iff _ _).2 ⟨F.map₂Iso i⟩

end Pseudofunctor

end HomotopyCategory

end CategoryTheory.Bicategory
