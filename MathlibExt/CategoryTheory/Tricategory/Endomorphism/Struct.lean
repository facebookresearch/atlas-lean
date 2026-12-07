/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Monoidal
public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Native staged endomorphisms and one-object delooping: structure

The native tricategory and monoidal bicategory APIs both store diagrammatic
composition with chronological factors. Restricting the original composition
pseudofunctor to an endomorphism bicategory therefore needs no reversal.

`deloopStruct` uses `PUnit` directly, with no global instances on `PUnit`.
Its object universe is independent of the three cell universes. The reverse
round trip for an arbitrary pointed tricategory is its full object pullback
along the constant map at the chosen object.
-/

@[expose] public section

namespace CategoryTheory.Tricategory.Endomorphism

open Bicategory Pseudofunctor

universe x w v u u'

/-- Reindex only the objects; retain every original hom bicategory and the
complete original composition pseudofunctor. -/
@[instance_reducible]
def pullbackStruct {T : Type u} [TricategoryStruct.{x, w, v, u} T]
    {S : Type u'} (F : S → T) : TricategoryStruct.{x, w, v, u'} S where
  Hom p q := F p ⟶ F q
  homBicategory p q := TricategoryStruct.homBicategory (F p) (F q)
  id' p := TricategoryStruct.id' (F p)
  comp' {p q r} := TricategoryStruct.comp' (B := T)
    (a := F p) (b := F q) (c := F r)

/-- The tensor is the actual original composition pseudofunctor at `a`, and
its unit is the actual original structural identity one-cell at `a`. -/
@[instance_reducible]
def endomorphismStruct {T : Type u} [TricategoryStruct.{x, w, v, u} T]
    (a : T) : MonoidalBicategoryStruct.{x, w, v} (a ⟶ a) where
  tensor := TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)
  tensorUnit := TricategoryStruct.id' a

/-- One-object delooping of a monoidal bicategory's structural data. -/
@[instance_reducible]
def deloopStruct (M : Type v) [Bicategory.{x, w} M]
    [MonoidalBicategoryStruct.{x, w, v} M] :
    TricategoryStruct.{x, w, v, u} PUnit.{u + 1} where
  Hom _ _ := M
  homBicategory _ _ := inferInstanceAs (Bicategory.{x, w} M)
  id' _ := MonoidalBicategoryStruct.tensorUnit
  comp' {_ _ _} := MonoidalBicategoryStruct.tensor (M := M)

section PullbackReadbacks

variable {T : Type u} [TricategoryStruct.{x, w, v, u} T]
variable {S : Type u'} (F : S → T)

@[simp] theorem pullbackStruct_hom (p q : S) :
    (pullbackStruct F).toQuiver.Hom p q = (F p ⟶ F q) := rfl

@[simp] theorem pullbackStruct_homBicategory (p q : S) :
    (pullbackStruct F).homBicategory p q =
      TricategoryStruct.homBicategory (F p) (F q) := rfl

@[simp] theorem pullbackStruct_id (p : S) :
    (pullbackStruct F).id' p = TricategoryStruct.id' (F p) := rfl

@[simp] theorem pullbackStruct_comp (p q r : S) :
    (pullbackStruct F).comp' (a := p) (b := q) (c := r) =
      TricategoryStruct.comp' (B := T) (a := F p) (b := F q) (c := F r) := rfl

/-- The hom comparison for the object pullback is the complete identity
pseudofunctor on the original hom bicategory. -/
def pullbackHom (p q : S) :
    letI : TricategoryStruct.{x, w, v, u'} S := pullbackStruct F
    (p ⟶ q) ⥤ᵖ (F p ⟶ F q) := Pseudofunctor.id _

@[simp] theorem pullbackHom_eq (p q : S) :
    pullbackHom F p q = Pseudofunctor.id (F p ⟶ F q) := rfl

theorem pullbackHom_obj (p q : S) (f : F p ⟶ F q) :
    (pullbackHom F p q).obj f = f := rfl

@[simp] theorem pullbackHom_map (p q : S) {f g : F p ⟶ F q} (η : f ⟶ g) :
    (pullbackHom F p q).map (X := f) (Y := g) η = η := rfl

@[simp] theorem pullbackHom_map₂ (p q : S) {f g : F p ⟶ F q}
    {η θ : f ⟶ g} (Γ : η ⟶ θ) : (pullbackHom F p q).map₂
      (a := f) (b := g) (f := η) (g := θ) Γ = Γ := rfl

end PullbackReadbacks

section EndomorphismReadbacks

variable {T : Type u} [TricategoryStruct.{x, w, v, u} T] (a : T)

@[simp] theorem endomorphismStruct_tensor :
    (endomorphismStruct a).tensor =
      TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a) := rfl

@[simp] theorem endomorphismStruct_unit :
    (endomorphismStruct a).tensorUnit = TricategoryStruct.id' a := rfl

theorem endomorphismStruct_tensor_obj (f g : a ⟶ a) :
    (endomorphismStruct a).tensor.obj (f, g) = f ≫ g := rfl

theorem endomorphismStruct_tensor_map {f f' g g' : a ⟶ a}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (endomorphismStruct a).tensor.map (X := (f, g)) (Y := (f', g')) (η, θ) =
      TricategoryStruct.tensor₂ (B := T) (a := a) (b := a) (c := a)
        (f := f) (f' := f') (g := g) (g' := g') η θ := rfl

@[simp] theorem endomorphismStruct_tensor_map₂ {f f' g g' : a ⟶ a}
    {η η' : f ⟶ f'} {θ θ' : g ⟶ g'} (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    (endomorphismStruct a).tensor.map₂
        (a := (f, g)) (b := (f', g')) (f := (η, θ)) (g := (η', θ')) (Γ, Δ) =
      (TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)).map₂
        (a := (f, g)) (b := (f', g')) (f := (η, θ)) (g := (η', θ')) (Γ, Δ) := rfl

@[simp] theorem endomorphismStruct_tensor_mapId (f g : a ⟶ a) :
    (endomorphismStruct a).tensor.mapId (f, g) =
      (TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)).mapId (f, g) := rfl

@[simp] theorem endomorphismStruct_tensor_mapComp
    {f₀ f₁ f₂ g₀ g₁ g₂ : a ⟶ a}
    (η₀ : f₀ ⟶ f₁) (η₁ : f₁ ⟶ f₂) (θ₀ : g₀ ⟶ g₁) (θ₁ : g₁ ⟶ g₂) :
    (endomorphismStruct a).tensor.mapComp
        (a := (f₀, g₀)) (b := (f₁, g₁)) (c := (f₂, g₂)) (η₀, θ₀) (η₁, θ₁) =
      (TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)).mapComp
        (a := (f₀, g₀)) (b := (f₁, g₁)) (c := (f₂, g₂)) (η₀, θ₀) (η₁, θ₁) := rfl

end EndomorphismReadbacks

section DeloopReadbacks

variable (M : Type v) [Bicategory.{x, w} M]
variable [m : MonoidalBicategoryStruct.{x, w, v} M]

@[simp] theorem deloopStruct_hom (p q : PUnit.{u + 1}) :
    (deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).toQuiver.Hom p q =
      M := rfl

@[simp] theorem deloopStruct_homBicategory (p q : PUnit.{u + 1}) :
    (deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).homBicategory p q =
      inferInstanceAs (Bicategory.{x, w} M) := rfl

@[simp] theorem deloopStruct_unit (p : PUnit.{u + 1}) :
    (deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).id' p =
      MonoidalBicategoryStruct.tensorUnit (M := M) := rfl

@[simp] theorem deloopStruct_comp (p q r : PUnit.{u + 1}) :
    (deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).comp'
        (a := p) (b := q) (c := r) =
      MonoidalBicategoryStruct.tensor (M := M) := rfl

theorem deloopStruct_comp_obj (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).comp'
        (a := p) (b := q) (c := r)).obj (f, g) =
      MonoidalBicategoryStruct.ten f g := rfl

theorem deloopStruct_comp_map (p q r : PUnit.{u + 1})
    {f f' g g' : M} (η : f ⟶ f') (θ : g ⟶ g') :
    ((deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).comp'
        (a := p) (b := q) (c := r)).map
        (X := (f, g)) (Y := (f', g')) (η, θ) =
      MonoidalBicategoryStruct.tn (M := M) η θ := rfl

@[simp] theorem deloopStruct_comp_map₂ (p q r : PUnit.{u + 1})
    {f f' g g' : M} {η η' : f ⟶ f'} {θ θ' : g ⟶ g'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    ((deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).comp'
        (a := p) (b := q) (c := r)).map₂
        (a := (f, g)) (b := (f', g')) (f := (η, θ)) (g := (η', θ')) (Γ, Δ) =
      (MonoidalBicategoryStruct.tensor (M := M)).map₂
        (a := (f, g)) (b := (f', g')) (f := (η, θ)) (g := (η', θ')) (Γ, Δ) := rfl

@[simp] theorem deloopStruct_comp_mapId (p q r : PUnit.{u + 1}) (f g : M) :
    ((deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).comp'
        (a := p) (b := q) (c := r)).mapId (f, g) =
      (MonoidalBicategoryStruct.tensor (M := M)).mapId (f, g) := rfl

@[simp] theorem deloopStruct_comp_mapComp (p q r : PUnit.{u + 1})
    {f₀ f₁ f₂ g₀ g₁ g₂ : M}
    (η₀ : f₀ ⟶ f₁) (η₁ : f₁ ⟶ f₂) (θ₀ : g₀ ⟶ g₁) (θ₁ : g₁ ⟶ g₂) :
    ((deloopStruct M : TricategoryStruct.{x, w, v, u} PUnit.{u + 1}).comp'
        (a := p) (b := q) (c := r)).mapComp
        (a := (f₀, g₀)) (b := (f₁, g₁)) (c := (f₂, g₂)) (η₀, θ₀) (η₁, θ₁) =
      (MonoidalBicategoryStruct.tensor (M := M)).mapComp
        (a := (f₀, g₀)) (b := (f₁, g₁)) (c := (f₂, g₂)) (η₀, θ₀) (η₁, θ₁) := rfl

/-- The whole original structural record is recovered, including tensor's
compositor and identity constraint, rather than only its object function. -/
@[simp] theorem endomorphismStruct_deloopStruct :
    letI : TricategoryStruct.{x, w, v, u} PUnit.{u + 1} := deloopStruct M
    endomorphismStruct (PUnit.unit : PUnit.{u + 1}) = m := rfl

end DeloopReadbacks

/-- The other whole round trip is the actual one-object restriction at `a`.
Its comparison sends the unique object to `a`; `pullbackHom` is literally
identity on every original one-, two-, and three-cell. -/
@[simp] theorem deloopStruct_endomorphismStruct {T : Type u}
    [TricategoryStruct.{x, w, v, u} T] (a : T) :
    letI : MonoidalBicategoryStruct.{x, w, v} (a ⟶ a) := endomorphismStruct a
    (deloopStruct (a ⟶ a) : TricategoryStruct.{x, w, v, u'} PUnit.{u' + 1}) =
      pullbackStruct (fun _ : PUnit.{u' + 1} => a) := rfl

end CategoryTheory.Tricategory.Endomorphism
