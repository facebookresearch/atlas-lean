/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.Fin.Basic

/-!
# The dependent first-order language of categories

Object variables and arrow variables form finite contexts. Arrow variables carry endpoints,
and terms are identities and well-typed composites. The only atomic equations compare
parallel arrows. There is no atomic equality of objects. Falsehood, implication and universal
quantification form the primitive logical basis used here for classical structural set theory.

Contexts store object and arrow variables in separate finite arrays. Every arrow endpoint
refers to an object variable already in the context. Extending by an object shifts all old
endpoints; extending by an arrow leaves the object variables fixed. These extensions bind a
fresh variable and do not remove objects on which free arrows depend.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§3, Definitions 3.1–3.3)][shulman2018materialStructural]
-/

@[expose] public section

namespace CategoryTheory.StructuralSetTheory.CategoryLanguage

universe v u

/-- A finite context of object variables and arrows with specified endpoints. -/
structure Context where
  /-- Number of object variables. -/
  objectCount : ℕ
  /-- Number of arrow variables. -/
  arrowCount : ℕ
  /-- Source object variable of each arrow variable. -/
  source : Fin arrowCount → Fin objectCount
  /-- Target object variable of each arrow variable. -/
  target : Fin arrowCount → Fin objectCount

namespace Context

/-- The empty context. -/
abbrev empty : Context := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- Extend a context by a fresh object variable at index zero. -/
abbrev withObj (Γ : Context) : Context :=
  ⟨Γ.objectCount + 1, Γ.arrowCount, Fin.succ ∘ Γ.source, Fin.succ ∘ Γ.target⟩

/-- Extend a context by a fresh arrow variable at index zero. -/
abbrev withArrow (Γ : Context) (X Y : Fin Γ.objectCount) : Context :=
  ⟨Γ.objectCount, Γ.arrowCount + 1, Fin.cases X Γ.source, Fin.cases Y Γ.target⟩

end Context

/-- Arrow terms indexed by their source and target object variables. -/
inductive ArrowTerm (Γ : Context) : Fin Γ.objectCount → Fin Γ.objectCount → Type
  /-- An arrow variable. -/
  | var (i : Fin Γ.arrowCount) : ArrowTerm Γ (Γ.source i) (Γ.target i)
  /-- The identity of an object variable. -/
  | id (X : Fin Γ.objectCount) : ArrowTerm Γ X X
  /-- A well-typed composite, in diagrammatic order. -/
  | comp {X Y Z : Fin Γ.objectCount} (f : ArrowTerm Γ X Y) (g : ArrowTerm Γ Y Z) :
      ArrowTerm Γ X Z

/-- Formulas with dependent object/arrow binders and equality only of parallel arrows. -/
inductive Formula : Context → Type
  /-- Falsehood. -/
  | falsum {Γ : Context} : Formula Γ
  /-- Equality of parallel arrow terms. -/
  | equal {Γ : Context} {X Y : Fin Γ.objectCount} (f g : ArrowTerm Γ X Y) : Formula Γ
  /-- Implication. -/
  | imp {Γ : Context} (φ ψ : Formula Γ) : Formula Γ
  /-- Universal quantification over a fresh object variable. -/
  | allObj {Γ : Context} (φ : Formula Γ.withObj) : Formula Γ
  /-- Universal quantification over a fresh arrow with the specified endpoints. -/
  | allArrow {Γ : Context} (X Y : Fin Γ.objectCount) (φ : Formula (Γ.withArrow X Y)) :
      Formula Γ

/-- A well-typed interpretation of a finite context in a category. -/
structure Assignment (Γ : Context) (C : Type u) [Category.{v} C] where
  /-- The object assigned to each object variable. -/
  obj : Fin Γ.objectCount → C
  /-- The morphism assigned to each arrow variable. -/
  hom (i : Fin Γ.arrowCount) : obj (Γ.source i) ⟶ obj (Γ.target i)

namespace Assignment

variable {Γ : Context} {C : Type u} [Category.{v} C]

/-- Extend an assignment by an object, retaining all old arrows and their endpoints. -/
def withObj (a : Assignment Γ C) (X : C) : Assignment Γ.withObj C where
  obj i := Fin.cases (motive := fun _ : Fin (Γ.objectCount + 1) => C) X a.obj i
  hom i := a.hom i

/-- Extend an assignment by a morphism between the specified interpreted objects. -/
def withArrow (a : Assignment Γ C) (X Y : Fin Γ.objectCount) (f : a.obj X ⟶ a.obj Y) :
    Assignment (Γ.withArrow X Y) C where
  obj := a.obj
  hom := Fin.cases (by simpa [Context.withArrow] using f)
    (fun i => by simpa [Context.withArrow] using a.hom i)

end Assignment

/-- Interpret an arrow term as a morphism of the ambient category. -/
def ArrowTerm.realize {Γ : Context} {C : Type u} [Category.{v} C]
    : {X Y : Fin Γ.objectCount} → ArrowTerm Γ X Y →
      (a : Assignment Γ C) → (a.obj X ⟶ a.obj Y)
  | _, _, .var i, a => a.hom i
  | _, _, .id X, a => 𝟙 (a.obj X)
  | _, _, .comp f g, a => f.realize a ≫ g.realize a

/-- Satisfaction for the dependent first-order language of categories. -/
def Formula.Realize {C : Type u} [Category.{v} C] :
    {Γ : Context} → Formula Γ → Assignment Γ C → Prop
  | _, .falsum, _ => False
  | _, .equal f g, a => f.realize a = g.realize a
  | _, .imp φ ψ, a => φ.Realize a → ψ.Realize a
  | _, .allObj φ, a => ∀ X : C, φ.Realize (a.withObj X)
  | _, .allArrow X Y φ, a => ∀ f : a.obj X ⟶ a.obj Y, φ.Realize (a.withArrow X Y f)

end CategoryTheory.StructuralSetTheory.CategoryLanguage
