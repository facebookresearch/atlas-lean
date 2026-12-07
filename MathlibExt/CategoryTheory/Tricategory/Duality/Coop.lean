/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Tricategory.Adjunction
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport

/-!
# `T^{coop}`: reversing the 2-cells and 3-cells of a tricategory

The `T^{coop}` tricategory, reversing 2-cells and 3-cells.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂ x w v u

/-! The pseudofunctor-level duals are in `Bicategory/Pseudofunctor/Duality.lean` and
the transport lemmas in `Bicategory/Pseudofunctor/Equivalence/Transport.lean` — they are
bicategory-level facts and do not belong here. This file is only the tricategory layer. -/

/-! ## `coop` versus the combinators

`Pseudofunctor.coop` commutes with `Pseudofunctor.comp`, `prodMap`, `id` and `unassoc`
definitionally — it changes nothing but a direction and two field names — so `compL` and `compR`
transport by `rfl`.

The **sections do not**. `Prod.sectR x D`'s compositor is stated with `ρ_ (𝟙 x)`, and inside
`Coop C` the right unitor is `(λ_ ·).inv`, so the `Coop`-side section presents `λ_ (𝟙 x)`
where `coop` of the `C`-side section presents `ρ_ (𝟙 x)`. Those are equal only propositionally,
by `Bicategory.unitors_equal`. -/

section Sections

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u} [Bicategory.{w, v} D]

/-- `sectR^{coop} = sectR`. Two `Iso.ext`s and one `Bicategory.unitors_equal`. -/
theorem sectR_coop (x : C) :
    (Bicategory.Prod.sectR (Coop.of x) (Coop D)).toPseudofunctor
      = Pseudofunctor.coop (Bicategory.Prod.sectR x D).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl (fun a => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_)) <;>
  · refine Prod.ext ?_ ?_
    · simp only [Prod.id_eq, prod_Hom, Prod.sectR_mapId_hom]
      first | rfl | exact Bicategory.unitors_equal
    · simp only [prod_comp, prod_Hom, Prod.sectR_mapComp_hom]
      rfl

/-- Mirror of `sectR_coop`. -/
theorem sectL_coop (y : D) :
    (Bicategory.Prod.sectL (Coop C) (Coop.of y)).toPseudofunctor
      = Pseudofunctor.coop (Bicategory.Prod.sectL C y).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl (fun a => heq_of_eq (Iso.ext ?_))
    (fun f g => heq_of_eq (Iso.ext ?_)) <;>
  · refine Prod.ext ?_ ?_
    · simp only [Prod.id_eq, prod_Hom, Prod.sectL_mapId_hom]
      rfl
    · simp only [prod_comp, prod_Hom, Prod.sectL_mapComp_hom]
      rfl

end Sections

/-! ## `T^{coop}` at the `TricategoryStruct` layer -/

namespace TriDual

/-- `Coop B` is `B` with the 2-cells and the 3-cells reversed: objects and 1-cells are `B`'s, the
hom-bicategories are `B`'s hom-bicategories' `Bicategory.Coop`. A plain `def`, per
`Duality/Op.lean`'s design constraint. -/
def Coop (B : Type u) : Type u := B

namespace Coop

variable {B : Type u}

/-- Reinterpret an object of `B` as an object of `Coop B`. -/
@[reducible] def of (a : B) : Coop B := a

/-- Reinterpret an object of `Coop B` as an object of `B`. -/
@[reducible] def unob (a : Coop B) : B := a

section Struct

variable [TricategoryStruct.{x, w, v, u} B]

/-- Explicit `@Quiver.Hom` prevents instance search from recursing through `Coop B`. -/
instance quiver : Quiver.{v} (Coop B) where
  Hom a b := @Quiver.Hom B TricategoryStruct.toQuiver (unob a) (unob b)

/-- `comp'` is given inline so its type elaborates against the already specified hom-bicategories;
a hoisted definition instead acquires `B`'s original hom-bicategory instances. -/
instance tricategoryStruct : TricategoryStruct.{x, w, v, u} (Coop B) where
  homBicategory a b := CategoryTheory.Coop.bicategory (B := ((unob a : B) ⟶ unob b))
  id' a := TricategoryStruct.id' (B := B) (unob a)
  comp' {a b c} :=
    Pseudofunctor.coop
      (TricategoryStruct.comp' (B := B) (a := unob a) (b := unob b) (c := unob c))

/-! ### The transparency tests -/

section Tests

variable {a b c d : B}

/-- Objects are shared. -/
example : Coop B = B := rfl

/-- 1-cells are shared and **not** reversed. -/
example : ((of a : Coop B) ⟶ of b) = (a ⟶ b) := rfl

/-- The hom-bicategory is `B`'s hom-bicategory's `Bicategory.Coop`, on the nose. -/
example : TricategoryStruct.homBicategory (B := Coop B) (of a) (of b)
    = CategoryTheory.Coop.bicategory (B := ((a : B) ⟶ b)) := rfl

/-- **2-cells reverse.** Spelled with an explicit `@Quiver.Hom` at `Coop`'s `CategoryStruct`
because both sides are the same type and instance search would pick one instance for both.

Every test in this section that mentions a 2-cell is written this way. -/
example (f g : a ⟶ b) :
    @Quiver.Hom ((a : B) ⟶ b)
      (@CategoryTheory.Coop.categoryStruct ((a : B) ⟶ b) _).toQuiver f g = (g ⟶ f) := rfl

/-- **3-cells reverse** too. -/
example {f g : a ⟶ b} (η θ : g ⟶ f) :
    @Quiver.Hom _
      (@CategoryTheory.Coop.homCategory ((a : B) ⟶ b) _ f g).toCategoryStruct.toQuiver η θ
      = (θ ⟶ η) := rfl

/-- Composition of 1-cells is unchanged — `Coop` is not `Op`. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    ((f : of a ⟶ of b) ≫ (g : of b ⟶ of c) : of a ⟶ of c) = (f ≫ g) := rfl

/-- Identities agree. -/
example : (𝟙 (of a) : of a ⟶ of a) = (𝟙 a : a ⟶ a) := rfl

/-- `comp'` on 1-cells is shared, at the same arguments (no `Prod.swap`, unlike `Op`). -/
example (a b c : B) (f : (of a : Coop B) ⟶ of b) (g : (of b : Coop B) ⟶ of c) :
    (TricategoryStruct.comp' (B := Coop B)).obj (f, g)
      = (TricategoryStruct.comp' (B := B)).obj (f, g) := rfl

/-- `⊗ₜ` on 2-cells is `B`'s, **with the direction reversed and the slots not exchanged**:
`Coop` reverses the 2-cells but fixes the 1-cells, so unlike `Op` there is no left/right swap. -/
example {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f' ⟶ f) (θ : g' ⟶ g) :
    TricategoryStruct.tensor₂ (B := Coop B) (f := f) (f' := f') (g := g) (g' := g') η θ
      = TricategoryStruct.tensor₂ (B := B) (f := f') (f' := f) (g := g') (g' := g) η θ := rfl

/-- The involution squares to the identity **on the nose**. -/
example : Coop (Coop B) = B := rfl

/-- The two hom-wise duals commute on the nose; their composite reverses only 2-cells. -/
example : Co (Coop B) = Coop (Co B) := rfl

end Tests

/-! ### The four combinator transports

`compL`/`compR` are `rfl`. `unitL`/`unitR` are not, because the section compositors present
`ρ_ (𝟙 x)` and `λ_ (𝟙 x)` respectively. Each follows by one `congrArg` from
`sectR_coop`/`sectL_coop`.

There is **no `l`/`r` exchange** in any of the four — `Coop` fixes the 1-cells, so unlike
Gurski's `T^op` the unitors do not swap. -/

variable {a b c d : B}

/-- `unitL^{coop} = coop (unitL)`. -/
theorem unitL_coop :
    TricategoryStruct.unitL (B := Coop B) (of a) (of b)
      = Pseudofunctor.coop (TricategoryStruct.unitL (B := B) a b) :=
  congrArg (fun F => Pseudofunctor.comp F
    (Pseudofunctor.coop (TricategoryStruct.comp' (B := B) (a := a) (b := a) (c := b))))
    (sectR_coop (𝟙 a))

/-- `unitR^{coop} = coop (unitR)`. -/
theorem unitR_coop :
    TricategoryStruct.unitR (B := Coop B) (of a) (of b)
      = Pseudofunctor.coop (TricategoryStruct.unitR (B := B) a b) :=
  congrArg (fun F => Pseudofunctor.comp F
    (Pseudofunctor.coop (TricategoryStruct.comp' (B := B) (a := a) (b := b) (c := b))))
    (sectL_coop (𝟙 b))

/-- `compL^{coop} = coop (compL)`, on the nose. -/
theorem compL_coop : TricategoryStruct.compL (B := Coop B) (of a) (of b) (of c) (of d)
    = Pseudofunctor.coop (TricategoryStruct.compL (B := B) a b c d) := rfl

/-- `compR^{coop} = coop (compR)`, on the nose. -/
theorem compR_coop : TricategoryStruct.compR (B := Coop B) (of a) (of b) (of c) (of d)
    = Pseudofunctor.coop (TricategoryStruct.compR (B := B) a b c d) := rfl

end Struct

/-! ## `T^{coop}` at the `TricategoryData` layer

The three fields use **`symm'` on every input equivalence**: `coop` reverses the
hom-bicategories' 1-cells, those are the components of `a`, `l`, `r`, so
`Pseudofunctor.equivalenceCoop` turns `Equivalence F G` into `Equivalence G.coop F.coop`
and the argument must be handed to it the other way round.

`associator` needs no transport at all (`compL_coop`/`compR_coop` are `rfl`).
`leftUnitor` and `rightUnitor` carry one `▸` each, from `unitL_coop`/`unitR_coop`. -/

section Data

variable [TricategoryData.{x, w, v, u} B]

/-- `T^{coop}` uses the inverses of `B`'s `a`, `l`, and `r`, as required by the direction of
`equivalenceCoop`. -/
noncomputable instance tricategoryData : TricategoryData.{x, w, v, u} (Coop B) where
  associator {a b c d} :=
    Pseudofunctor.equivalenceCoop
      (TricategoryData.associator (B := B)
        (a := unob a) (b := unob b) (c := unob c) (d := unob d)).symm'
  leftUnitor {a b} :=
    (unitL_coop (a := unob a) (b := unob b)) ▸
      Pseudofunctor.equivalenceCoop
        (TricategoryData.leftUnitor (B := B) (a := unob a) (b := unob b)).symm'
  rightUnitor {a b} :=
    (unitR_coop (a := unob a) (b := unob b)) ▸
      Pseudofunctor.equivalenceCoop
        (TricategoryData.rightUnitor (B := B) (a := unob a) (b := unob b)).symm'

end Data

/-! ## The component API

**The associator is `rfl`.** `assoc₂ (Coop B) f g h = assoc₂Inv B f g h` — same arguments,
and the pseudo-inverse rather than the associator, because `Coop` reverses the 2-cells.
There is no argument reversal, because `Coop` fixes the tricategory's 1-cells.
It is `rfl` because `tricategoryData`'s `associator` field carries no `▸`.

**The unitors are not `rfl`.** Their `tricategoryData` fields carry a `▸` along
`unitL_coop`/`unitR_coop`, so the component is behind an `Eq.rec`. -/

section ComponentAPI

variable [TricategoryData.{x, w, v, u} B]
variable {a b c d : B}

/-- `a^{coop}` is `B`'s **pseudo-inverse associator at the same arguments** — and it is `rfl`. -/
theorem assoc₂_coop (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryData.assoc₂ (B := Coop B) f g h
      = ((TricategoryData.associator (B := B)).inv.app (f, g, h) : _) := rfl

/-- …and so is the other direction. -/
theorem assoc₂Inv_coop (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    TricategoryData.assoc₂Inv (B := Coop B) f g h
      = ((TricategoryData.associator (B := B)).hom.app (f, g, h) : _) := rfl

/-- `l^{coop} = l•`. Note **no `l`/`r` exchange** — that is `Op`'s. -/
theorem lUnit₂_coop (f : a ⟶ b) :
    TricategoryData.lUnit₂ (B := Coop B) f
      = (TricategoryData.lUnit₂Inv (B := B) f : _) :=
  Pseudofunctor.transport₁_hom_app (unitL_coop (a := a) (b := b))
    (Pseudofunctor.equivalenceCoop (TricategoryData.leftUnitor (B := B) (a := a) (b := b)).symm')
    f _ HEq.rfl

theorem lUnit₂Inv_coop (f : a ⟶ b) :
    TricategoryData.lUnit₂Inv (B := Coop B) f
      = (TricategoryData.lUnit₂ (B := B) f : _) :=
  Pseudofunctor.transport₁_inv_app (unitL_coop (a := a) (b := b))
    (Pseudofunctor.equivalenceCoop (TricategoryData.leftUnitor (B := B) (a := a) (b := b)).symm')
    f _ HEq.rfl

/-- `r^{coop} = r•`. -/
theorem rUnit₂_coop (f : a ⟶ b) :
    TricategoryData.rUnit₂ (B := Coop B) f
      = (TricategoryData.rUnit₂Inv (B := B) f : _) :=
  Pseudofunctor.transport₁_hom_app (unitR_coop (a := a) (b := b))
    (Pseudofunctor.equivalenceCoop (TricategoryData.rightUnitor (B := B) (a := a) (b := b)).symm')
    f _ HEq.rfl

theorem rUnit₂Inv_coop (f : a ⟶ b) :
    TricategoryData.rUnit₂Inv (B := Coop B) f
      = (TricategoryData.rUnit₂ (B := B) f : _) :=
  Pseudofunctor.transport₁_inv_app (unitR_coop (a := a) (b := b))
    (Pseudofunctor.equivalenceCoop (TricategoryData.rightUnitor (B := B) (a := a) (b := b)).symm')
    f _ HEq.rfl

end ComponentAPI

end Coop

end TriDual

/-! ## Construction boundary

The file provides the `TricategoryStruct` and `TricategoryData` layers for `T^{coop}`.
It does not provide modification cells or a `Tricategory` instance. -/

end CategoryTheory
