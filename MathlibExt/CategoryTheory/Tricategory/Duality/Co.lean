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
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality

/-!
# `T^{co}`: reversing the 3-cells of a tricategory

Gurski §3.2 of *An Algebraic Theory of Tricategories* explicitly defines the 1-cell opposite;
this module constructs the 3-cell-reversing `T^{co}` dual.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory TricategoryStruct TricategoryData TricategoryCells

open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂ x w v u

/-! The pseudofunctor-level duals are in `Bicategory/Pseudofunctor/Duality.lean` — they are
bicategory-level facts and do not belong here. This file is only the tricategory layer. -/

/-! ## `T^{co}` at the `TricategoryStruct` layer -/

namespace TriDual

/-- `Co B` is `B` with the 3-cells reversed: objects, 1-cells and 2-cells are `B`'s, the
hom-bicategories are `B`'s hom-bicategories' `Bicategory.Co`.

A plain `def` lets `rfl` unfold the carrier without making it reducible during instance search. -/
def Co (B : Type u) : Type u := B

namespace Co

variable {B : Type u}

/-- Reinterpret an object of `B` as an object of `Co B`. -/
@[reducible] def of (a : B) : Co B := a

/-- Reinterpret an object of `Co B` as an object of `B`. -/
@[reducible] def unob (a : Co B) : B := a

section Struct

variable [TricategoryStruct.{x, w, v, u} B]

/-- An explicit `@Quiver.Hom` prevents the elaborator from recursively seeking `Quiver (Co B)`. -/
@[instance 2000] instance quiver : Quiver.{v} (Co B) where
  Hom a b := @Quiver.Hom B TricategoryStruct.toQuiver (unob a) (unob b)

/-- The composition pseudofunctor is inline so its type uses the hom-bicategory instances already
specified by this structure. The body inserts no combinator: it is simply `co comp'`. -/
@[instance 2000] instance tricategoryStruct : TricategoryStruct.{x, w, v, u} (Co B) where
  homBicategory := fun a b => CategoryTheory.Co.bicategory (B := ((unob a : B) ⟶ unob b))
  id' := fun a => TricategoryStruct.id' (B := B) (unob a)
  comp' := fun {a b c} =>
    Pseudofunctor.co
      (TricategoryStruct.comp' (B := B) (a := unob a) (b := unob b) (c := unob c))

/-! ### The transparency tests -/

section Tests

variable {a b c d : B}

/-- Objects are shared. -/
example : Co B = B := rfl

/-- 1-cells are shared, **not** reversed — this is what distinguishes `Co` from `Op`. -/
example : ((of a : Co B) ⟶ of b) = (a ⟶ b) := rfl

/-- The hom-bicategory is `B`'s hom-bicategory's `Bicategory.Co`, on the nose. -/
example : TricategoryStruct.homBicategory (B := Co B) (of a) (of b)
    = CategoryTheory.Co.bicategory (B := ((a : B) ⟶ b)) := rfl

/-- 2-cells are shared, in the same direction. -/
example (f g : a ⟶ b) : ((f : of a ⟶ of b) ⟶ (g : of a ⟶ of b)) = (f ⟶ g) := rfl

/-- **3-cells reverse** — the whole content of the duality. -/
example {f g : a ⟶ b} (η θ : f ⟶ g) :
    @Quiver.Hom (f ⟶ g)
      (@CategoryTheory.Co.homCategory ((a : B) ⟶ b) _ f g).toCategoryStruct.toQuiver η θ
      = (θ ⟶ η) := rfl

/-- Composition of 1-cells is unchanged. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    ((f : of a ⟶ of b) ≫ (g : of b ⟶ of c) : of a ⟶ of c) = (f ≫ g) := rfl

/-- Identities agree. -/
example : (𝟙 (of a) : of a ⟶ of a) = (𝟙 a : a ⟶ a) := rfl

/-- Whiskering of 2-cells by 1-cells does **not** swap sides — that is `Op`'s job. -/
example (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    whiskerLeft₂ (B := Co B) f η = whiskerLeft₂ (B := B) f η := rfl

example {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    whiskerRight₂ (B := Co B) η h = whiskerRight₂ (B := B) η h := rfl

/-- `comp'` on objects agrees definitionally at identical arguments. -/
example (A' B' C' : Co B) (f : A' ⟶ B') (g : B' ⟶ C') :
    (@TricategoryStruct.comp' (Co B) TriDual.Co.tricategoryStruct A' B' C').obj (f, g)
      = (@TricategoryStruct.comp' B _ (unob A') (unob B') (unob C')).obj (f, g) := rfl

/-- The involution squares to the identity **on the nose**, as at the bicategory level. -/
example : Co (Co B) = B := rfl

end Tests

/-! ### The four combinator transports — all `rfl` -/

variable {a b c d : B}

/-- `unitL^{co} = co (unitL)`. Note there is **no** `l`/`r` exchange. -/
theorem unitL_co : TricategoryStruct.unitL (B := Co B) (of a) (of b)
    = Pseudofunctor.co (TricategoryStruct.unitL (B := B) a b) := rfl

/-- `unitR^{co} = co (unitR)`. -/
theorem unitR_co : TricategoryStruct.unitR (B := Co B) (of a) (of b)
    = Pseudofunctor.co (TricategoryStruct.unitR (B := B) a b) := rfl

/-- `compL^{co} = co (compL)`. -/
theorem compL_co : TricategoryStruct.compL (B := Co B) (of a) (of b) (of c) (of d)
    = Pseudofunctor.co (TricategoryStruct.compL (B := B) a b c d) := rfl

/-- `compR^{co} = co (compR)`. -/
theorem compR_co : TricategoryStruct.compR (B := Co B) (of a) (of b) (of c) (of d)
    = Pseudofunctor.co (TricategoryStruct.compR (B := B) a b c d) := rfl

end Struct

/-! ## `T^{co}` at the `TricategoryData` layer -/

section Data

variable [TricategoryData.{x, w, v, u} B]

/-- `T^{co}` uses `B`'s `a`, `l`, and `r`, each through one `equivalenceCo` and no transport. -/
@[instance 2000] noncomputable instance tricategoryData : TricategoryData.{x, w, v, u} (Co B) where
  associator {a b c d} :=
    Pseudofunctor.equivalenceCo
      (TricategoryData.associator (B := B) (a := unob a) (b := unob b) (c := unob c) (d := unob d))
  leftUnitor {a b} :=
    Pseudofunctor.equivalenceCo (TricategoryData.leftUnitor (B := B) (a := unob a) (b := unob b))
  rightUnitor {a b} :=
    Pseudofunctor.equivalenceCo (TricategoryData.rightUnitor (B := B) (a := unob a) (b := unob b))

end Data

/-! ## `T^co` at the `TricategoryCells` layer -/

section Nat

variable [TricategoryData.{x, w, v, u} B]
variable {a b c d e : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}

@[instance 2000] local instance instStructNat : TricategoryStruct (Co B) :=
  TriDual.Co.tricategoryStruct
@[instance 2000] noncomputable local instance instDataNat : TricategoryData (Co B) :=
  TriDual.Co.tricategoryData

/-- Iso mirror of `pentSrcNat`. -/
def pentSrcNatIso' (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ≫ pentSrc f' g' h' i' ≅
      pentSrc f g h i ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (squareTensorRight (assocNat u₁ u₂ u₃) u₄)
      (α_ₜ f' (g' ≫ h') i' ≫ (f' ◁ₜ α_ₜ g' h' i')) ≪⊗≫
    whiskerLeftIso (α_ₜ f g h ▷ₜ i)
      (whiskerRightIso (assocNat u₁ (u₂ ⊗ₜ u₃) u₄) (f' ◁ₜ α_ₜ g' h' i')) ≪⊗≫
    whiskerLeftIso ((α_ₜ f g h ▷ₜ i) ≫ α_ₜ f (g ≫ h) i)
      (squareTensorLeft u₁ (assocNat u₂ u₃ u₄)) ≪⊗≫ Iso.refl _

/-- Iso mirror of `pentTgtNat`. -/
def pentTgtNatIso' (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ≫ pentTgt f' g' h' i' ≅
      pentTgt f g h i ≫ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (u₁ ⊗ₜ u₂) u₃ u₄) (α_ₜ f' g' (h' ≫ i')) ≪⊗≫
    whiskerLeftIso (α_ₜ (f ≫ g) h i) (assocNat u₁ u₂ (u₃ ⊗ₜ u₄)) ≪⊗≫ Iso.refl _

/-- Iso mirror of `unitSrcNat`. -/
def unitSrcNatIso' (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ unitSrc f' g' ≅ unitSrc f g ≫ (u₁ ⊗ₜ u₂) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (squareTensorRight (rUnitInvNat u₁) u₂)
      (α_ₜ f' (𝟙 b) g' ≫ (f' ◁ₜ lUnit₂ g')) ≪⊗≫
    whiskerLeftIso (rUnit₂Inv f ▷ₜ g)
      (whiskerRightIso (assocNat u₁ (𝟙 (𝟙 b)) u₂) (f' ◁ₜ lUnit₂ g')) ≪⊗≫
    whiskerLeftIso ((rUnit₂Inv f ▷ₜ g) ≫ α_ₜ f (𝟙 b) g)
      (squareTensorLeft u₁ (lUnitNat u₂)) ≪⊗≫ Iso.refl _

/-- Iso mirror of `unitTgtNat`. -/
def unitTgtNatIso' (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ 𝟙 (f' ≫ g') ≅ 𝟙 (f ≫ g) ≫ (u₁ ⊗ₜ u₂) :=
  ρ_ (u₁ ⊗ₜ u₂) ≪≫ (λ_ (u₁ ⊗ₜ u₂)).symm

/-- Iso mirror of `lUnitTgtNat`. -/
def lUnitTgtNatIso' (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ≫ lUnitTgt f' g' ≅ lUnitTgt f g ≫ (u₁ ⊗ₜ u₂) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (𝟙 (𝟙 a)) u₁ u₂) (lUnit₂ (f' ≫ g')) ≪⊗≫
    whiskerLeftIso (α_ₜ (𝟙 a) f g) (lUnitNat (u₁ ⊗ₜ u₂)) ≪⊗≫ Iso.refl _

/-- Iso mirror of `rUnitTgtNat`. -/
def rUnitTgtNatIso' (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ≫ rUnitTgt f' g' ≅ rUnitTgt f g ≫ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (rUnitInvNat (u₁ ⊗ₜ u₂)) (α_ₜ f' g' (𝟙 c)) ≪⊗≫
    whiskerLeftIso (rUnit₂Inv (f ≫ g)) (assocNat u₁ u₂ (𝟙 (𝟙 c))) ≪⊗≫ Iso.refl _

/-! Each mirror exposes both definitional equalities used by the construction. -/

example (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (pentSrcNatIso' u₁ u₂ u₃ u₄).hom = pentSrcNat u₁ u₂ u₃ u₄ := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    pentSrcNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) (d := Co.of d)
        (e := Co.of e) (f := f) (f' := f') (g := g) (g' := g') (h := h) (h' := h')
        (i := i) (i' := i') u₁ u₂ u₃ u₄ =
      (pentSrcNatIso' (B := B) u₁ u₂ u₃ u₄).inv := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (pentTgtNatIso' u₁ u₂ u₃ u₄).hom = pentTgtNat u₁ u₂ u₃ u₄ := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    pentTgtNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) (d := Co.of d)
        (e := Co.of e) u₁ u₂ u₃ u₄ =
      (pentTgtNatIso' (B := B) u₁ u₂ u₃ u₄).inv := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') : (unitSrcNatIso' u₁ u₂).hom = unitSrcNat u₁ u₂ := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    unitSrcNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c)
        (f := f) (f' := f') (g := g) (g' := g') u₁ u₂ =
      (unitSrcNatIso' (B := B) u₁ u₂).inv := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') : (unitTgtNatIso' u₁ u₂).hom = unitTgtNat u₁ u₂ := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    unitTgtNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) u₁ u₂ =
      (unitTgtNatIso' (B := B) u₁ u₂).inv := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') : (lUnitTgtNatIso' u₁ u₂).hom = lUnitTgtNat u₁ u₂ := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    lUnitTgtNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) u₁ u₂ =
      (lUnitTgtNatIso' (B := B) u₁ u₂).inv := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') : (rUnitTgtNatIso' u₁ u₂).hom = rUnitTgtNat u₁ u₂ := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    rUnitTgtNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) u₁ u₂ =
      (rUnitTgtNatIso' (B := B) u₁ u₂).inv := rfl

/-- `lUnitSrcNat` and `rUnitSrcNat` are already `.hom`s of a single iso, so they need no mirror. -/
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    lUnitSrcNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) u₁ u₂
      = (squareTensorRight (B := B) (lUnitNat (B := B) u₁) u₂).inv := rfl
example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    rUnitSrcNat (B := Co B) (a := Co.of a) (b := Co.of b) (c := Co.of c) u₁ u₂
      = (squareTensorLeft (B := B) u₁ (rUnitInvNat (B := B) u₂)).inv := rfl

end Nat

section Cells

variable [instB : TricategoryCells.{x, w, v, u} B]
variable {a b c d e : B}

@[instance 2000] local instance instStructCells : TricategoryStruct (Co B) :=
  TriDual.Co.tricategoryStruct
@[instance 2000] noncomputable local instance instDataCells : TricategoryData (Co B) :=
  TriDual.Co.tricategoryData

/-- `π` for `T^co`: `B`'s pentagonator, **inverted** — not its mate. -/
noncomputable def pentagonatorCo (f : (Co.of a : Co B) ⟶ Co.of b)
    (g : (Co.of b : Co B) ⟶ Co.of c) (h : (Co.of c : Co B) ⟶ Co.of d)
    (i : (Co.of d : Co B) ⟶ Co.of e) :
    pentSrc (B := Co B) f g h i ≅ pentTgt (B := Co B) f g h i :=
  { hom := (TricategoryCells.pentagonator (B := B)
      (unob f) (unob g) (unob h) (unob i)).inv
    inv := (TricategoryCells.pentagonator (B := B)
      (unob f) (unob g) (unob h) (unob i)).hom
    hom_inv_id := (TricategoryCells.pentagonator (B := B)
      (unob f) (unob g) (unob h) (unob i)).hom_inv_id
    inv_hom_id := (TricategoryCells.pentagonator (B := B)
      (unob f) (unob g) (unob h) (unob i)).inv_hom_id }

/-- `μ` for `T^co`. -/
noncomputable def unitorCo (f : (Co.of a : Co B) ⟶ Co.of b)
    (g : (Co.of b : Co B) ⟶ Co.of c) :
    unitSrc (B := Co B) f g ≅ 𝟙 (f ≫ g) :=
  { hom := (TricategoryCells.unitor (B := B) (unob f) (unob g)).inv
    inv := (TricategoryCells.unitor (B := B) (unob f) (unob g)).hom
    hom_inv_id := (TricategoryCells.unitor (B := B)
      (unob f) (unob g)).hom_inv_id
    inv_hom_id := (TricategoryCells.unitor (B := B)
      (unob f) (unob g)).inv_hom_id }

/-- `λ` for `T^co`. Note there is **no** `λ`/`ρ` exchange: that is `Op`'s. -/
noncomputable def leftUnitorCompCo (f : (Co.of a : Co B) ⟶ Co.of b)
    (g : (Co.of b : Co B) ⟶ Co.of c) :
    lUnitSrc (B := Co B) f g ≅ lUnitTgt (B := Co B) f g :=
  { hom := (TricategoryCells.leftUnitorComp (B := B)
      (unob f) (unob g)).inv
    inv := (TricategoryCells.leftUnitorComp (B := B)
      (unob f) (unob g)).hom
    hom_inv_id := (TricategoryCells.leftUnitorComp (B := B)
      (unob f) (unob g)).hom_inv_id
    inv_hom_id := (TricategoryCells.leftUnitorComp (B := B)
      (unob f) (unob g)).inv_hom_id }

/-- `ρ` for `T^co`. -/
noncomputable def rightUnitorCompCo (f : (Co.of a : Co B) ⟶ Co.of b)
    (g : (Co.of b : Co B) ⟶ Co.of c) :
    rUnitSrc (B := Co B) f g ≅ rUnitTgt (B := Co B) f g :=
  { hom := (TricategoryCells.rightUnitorComp (B := B)
      (unob f) (unob g)).inv
    inv := (TricategoryCells.rightUnitorComp (B := B)
      (unob f) (unob g)).hom
    hom_inv_id := (TricategoryCells.rightUnitorComp (B := B)
      (unob f) (unob g)).hom_inv_id
    inv_hom_id := (TricategoryCells.rightUnitorComp (B := B)
      (unob f) (unob g)).inv_hom_id }

/-! ### The four modification conditions at `Iso` level -/

section Aux
variable {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}

theorem pentagonatorNatIso (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    whiskerLeftIso (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) (TricategoryCells.pentagonator f' g' h' i')
        ≪≫ pentTgtNatIso' u₁ u₂ u₃ u₄
      = pentSrcNatIso' u₁ u₂ u₃ u₄
        ≪≫ whiskerRightIso (TricategoryCells.pentagonator f g h i)
              (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) :=
  Iso.ext (TricategoryCells.pentagonator_naturality u₁ u₂ u₃ u₄)

theorem unitorNatIso (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    whiskerLeftIso (u₁ ⊗ₜ u₂) (TricategoryCells.unitor f' g') ≪≫ unitTgtNatIso' u₁ u₂
      = unitSrcNatIso' u₁ u₂ ≪≫ whiskerRightIso (TricategoryCells.unitor f g) (u₁ ⊗ₜ u₂) :=
  Iso.ext (TricategoryCells.unitor_naturality u₁ u₂)

theorem leftUnitorCompNatIso (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    whiskerLeftIso ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) (TricategoryCells.leftUnitorComp f' g')
        ≪≫ lUnitTgtNatIso' u₁ u₂
      = squareTensorRight (lUnitNat u₁) u₂
        ≪≫ whiskerRightIso (TricategoryCells.leftUnitorComp f g) (u₁ ⊗ₜ u₂) :=
  Iso.ext (TricategoryCells.leftUnitorComp_naturality u₁ u₂)

theorem rightUnitorCompNatIso (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    whiskerLeftIso (u₁ ⊗ₜ u₂) (TricategoryCells.rightUnitorComp f' g') ≪≫ rUnitTgtNatIso' u₁ u₂
      = squareTensorLeft u₁ (rUnitInvNat u₂)
        ≪≫ whiskerRightIso (TricategoryCells.rightUnitorComp f g) (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) :=
  Iso.ext (TricategoryCells.rightUnitorComp_naturality u₁ u₂)

end Aux

/-- `T^co` as a `TricategoryCells`.

Each modification condition is **one `congrArg Iso.inv`** of `B`'s. -/
@[reducible] noncomputable def tricategoryCells : TricategoryCells.{x, w, v, u} (Co B) where
  __ := TriDual.Co.tricategoryData
  pentagonator := pentagonatorCo (B := B)
  pentagonator_naturality := by
    intro a b c d e f f' g g' h h' i i' u₁ u₂ u₃ u₄
    exact congrArg Iso.inv (pentagonatorNatIso (B := B) u₁ u₂ u₃ u₄)
  unitor := unitorCo (B := B)
  unitor_naturality := by
    intro a b c f f' g g' u₁ u₂
    exact congrArg Iso.inv (unitorNatIso (B := B) u₁ u₂)
  leftUnitorComp := leftUnitorCompCo (B := B)
  leftUnitorComp_naturality := by
    intro a b c f f' g g' u₁ u₂
    exact congrArg Iso.inv (leftUnitorCompNatIso (B := B) u₁ u₂)
  rightUnitorComp := rightUnitorCompCo (B := B)
  rightUnitorComp_naturality := by
    intro a b c f f' g g' u₁ u₂
    exact congrArg Iso.inv (rightUnitorCompNatIso (B := B) u₁ u₂)

end Cells

/-! ## `T^co` as a tricategory — the instance, assembled -/

section Axioms

variable [instB : TricategoryCells.{x, w, v, u} B]
variable {a b c d e z : B}

/-- Iso mirror of `k5Left`. -/
def k5LeftIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    k5Src f g h i j ≅ k5Tgt f g h i j :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((α_ₜ f g h ▷ₜ i) ▷ₜ j) ≫ (α_ₜ f (g ≫ h) i ▷ₜ j))
      (whiskerRightIso (assocNatM f (α_ₜ g h i) j)
        ((f ◁ₜ α_ₜ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ α_ₜ h i j)))) ≪⊗≫
    whiskerLeftIso (((α_ₜ f g h ▷ₜ i) ▷ₜ j) ≫ (α_ₜ f (g ≫ h) i ▷ₜ j) ≫ α_ₜ f ((g ≫ h) ≫ i) j)
      (pentagonatorWhiskerLeft f g h i j) ≪⊗≫
    whiskerLeftIso ((α_ₜ f g h ▷ₜ i) ▷ₜ j)
      (whiskerRightIso (pentagonator f (g ≫ h) i j) (f ◁ₜ α_ₜ g h (i ≫ j))) ≪⊗≫
    whiskerRightIso (assocNatL (α_ₜ f g h) i j)
      (α_ₜ f (g ≫ h) (i ≫ j) ≫ (f ◁ₜ α_ₜ g h (i ≫ j))) ≪⊗≫
    whiskerLeftIso (α_ₜ ((f ≫ g) ≫ h) i j) (pentagonator f g h (i ≫ j)) ≪⊗≫ Iso.refl _

universe xG wG vG uG

/-- The first packing coefficient of the original right K5 pasting, selected
under its generic Cells parent before any specialization. -/
def k5RightJoin12Iso'
    {T : Type uG} [TricategoryCells.{xG, wG, vG, uG} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let U := assoc₂ f g (h ≫ i) ▷ₜ j
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    (p ≫ U) ≫ (V ≫ (W ≫ chi)) ≅ p ≫ ((U ≫ (V ≫ W)) ≫ chi) := by
  intro p U V W chi
  exact BicategoricalCoherence.iso

/-- The selected first packing coefficient has this complete associator expression. -/
theorem k5RightJoin12Iso'_eq
    {T : Type uG} [TricategoryCells.{xG, wG, vG, uG} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let U := assoc₂ f g (h ≫ i) ▷ₜ j
    let V := assoc₂ f (g ≫ (h ≫ i)) j
    let W := f ◁ₜ assoc₂ g (h ≫ i) j
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    k5RightJoin12Iso' f g h i j =
      (α_ p U (V ≫ (W ≫ chi))) ≪≫
        whiskerLeftIso p
          (whiskerLeftIso U (α_ V W chi).symm ≪≫ (α_ U (V ≫ W) chi).symm) := by
  intro p U V W chi
  apply Iso.ext
  dsimp only [k5RightJoin12Iso', BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc',
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.refl,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, id_whiskerRight, Category.id_comp]
  rfl

universe xCoef wCoef vCoef uCoef

/-- The original second-to-third packing coefficient of the right K5 path,
selected before specializing the tricategory. -/
def k5RightJoin23Iso'
    {T : Type uCoef} [TricategoryCells.{xCoef, wCoef, vCoef, uCoef} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    p ≫ ((t0 ≫ t1) ≫ chi) ≅ (p ≫ t0) ≫ (t1 ≫ chi) := by
  intro p t0 t1 chi
  exact BicategoricalCoherence.iso

/-- The selected second-to-third coefficient consists of two associators.
Only true identity-2-cell decorations are removed. -/
theorem k5RightJoin23Iso'_eq
    {T : Type uCoef} [TricategoryCells.{xCoef, wCoef, vCoef, uCoef} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let t1 := assoc₂ f g ((h ≫ i) ≫ j)
    let chi := f ◁ₜ (g ◁ₜ assoc₂ h i j)
    k5RightJoin23Iso' f g h i j =
      whiskerLeftIso p (α_ t0 t1 chi) ≪≫ (α_ p t0 (t1 ≫ chi)).symm := by
  intro p t0 t1 chi
  apply Iso.ext
  dsimp only [k5RightJoin23Iso', BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc',
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.refl, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.comp_id]
  rfl

universe x34 w34 v34 u34

/-- The original third-to-last packing coefficient of the right K5 path,
selected before specializing the tricategory. -/
def k5RightJoin34Iso'
    {T : Type u34} [TricategoryCells.{x34, w34, v34, u34} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let m := (f ≫ g) ◁ₜ assoc₂ h i j
    let s := assoc₂ f g (h ≫ (i ≫ j))
    (p ≫ t0) ≫ (m ≫ s) ≅ (p ≫ (t0 ≫ m)) ≫ s := by
  intro p t0 m s
  exact BicategoricalCoherence.iso

/-- The selected third-to-last coefficient retains its two associator factors. -/
theorem k5RightJoin34Iso'_eq
    {T : Type u34} [TricategoryCells.{x34, w34, v34, u34} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let p := assoc₂ (f ≫ g) h i ▷ₜ j
    let t0 := assoc₂ (f ≫ g) (h ≫ i) j
    let m := (f ≫ g) ◁ₜ assoc₂ h i j
    let s := assoc₂ f g (h ≫ (i ≫ j))
    k5RightJoin34Iso' f g h i j =
      (α_ (p ≫ t0) m s).symm ≪≫ whiskerRightIso (α_ p t0 m) s := by
  intro p t0 m s
  apply Iso.ext
  dsimp only [k5RightJoin34Iso', BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc',
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.refl, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight,
    Category.id_comp, pentagon_hom_inv_inv_inv_hom]
  rfl

universe xR wR vR uR

/-- The original entry coefficient of the right K5 pasting, selected under
the generic Cells parent before specializing the tricategory. -/
def k5RightEntryIso'
    {T : Type uR} [TricategoryCells.{xR, wR, vR, uR} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let q0 := (assoc₂ f g h ▷ₜ i) ▷ₜ j
    let q1 := assoc₂ f (g ≫ h) i ▷ₜ j
    let q2 := (f ◁ₜ assoc₂ g h i) ▷ₜ j
    let sigma := assoc₂ f (g ≫ (h ≫ i)) j ≫
      (f ◁ₜ assoc₂ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ assoc₂ h i j))
    k5Src f g h i j ≅ (q0 ≫ (q1 ≫ q2)) ≫ sigma := by
  intro q0 q1 q2 sigma
  exact BicategoricalCoherence.iso

/-- The selected entry coefficient retains both inverse associator factors. -/
theorem k5RightEntryIso'_eq
    {T : Type uR} [TricategoryCells.{xR, wR, vR, uR} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let q0 := (assoc₂ f g h ▷ₜ i) ▷ₜ j
    let q1 := assoc₂ f (g ≫ h) i ▷ₜ j
    let q2 := (f ◁ₜ assoc₂ g h i) ▷ₜ j
    let sigma := assoc₂ f (g ≫ (h ≫ i)) j ≫
      (f ◁ₜ assoc₂ g (h ≫ i) j) ≫ (f ◁ₜ (g ◁ₜ assoc₂ h i j))
    k5RightEntryIso' f g h i j =
      whiskerLeftIso q0 (α_ q1 q2 sigma).symm ≪≫
        (α_ q0 (q1 ≫ q2) sigma).symm := by
  intro q0 q1 q2 sigma
  apply Iso.ext
  dsimp only [k5RightEntryIso', k5Src, BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc',
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.refl, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp]
  all_goals rfl

/-- The original terminal coefficient of the right K5 pasting, selected
under the generic Cells parent before specializing the tricategory. -/
def k5RightTerminalIso'
    {T : Type uR} [TricategoryCells.{xR, wR, vR, uR} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let z0 := assoc₂ ((f ≫ g) ≫ h) i j
    let z1 := assoc₂ (f ≫ g) h (i ≫ j)
    let s := assoc₂ f g (h ≫ (i ≫ j))
    (z0 ≫ z1) ≫ s ≅ k5Tgt f g h i j := by
  intro z0 z1 s
  exact BicategoricalCoherence.iso

/-- The selected terminal coefficient is the positive associator. -/
theorem k5RightTerminalIso'_eq
    {T : Type uR} [TricategoryCells.{xR, wR, vR, uR} T]
    {a b c d e z : T} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (i : d ⟶ e) (j : e ⟶ z) :
    let z0 := assoc₂ ((f ≫ g) ≫ h) i j
    let z1 := assoc₂ (f ≫ g) h (i ≫ j)
    let s := assoc₂ f g (h ≫ (i ≫ j))
    k5RightTerminalIso' f g h i j = α_ z0 z1 s := by
  intro z0 z1 s
  apply Iso.ext
  dsimp only [k5RightTerminalIso', k5Tgt, BicategoricalCoherence.iso,
    BicategoricalCoherence.assoc, BicategoricalCoherence.assoc',
    BicategoricalCoherence.whiskerLeft, BicategoricalCoherence.whiskerRight,
    BicategoricalCoherence.refl, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [Iso.refl_hom, whiskerRightIso_hom, id_whiskerRight,
    Category.comp_id]
  all_goals rfl

/-- Iso mirror of `k5Right`. -/
def k5RightIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    k5Src f g h i j ≅ k5Tgt f g h i j :=
  Iso.refl _ ≪≫ k5RightEntryIso' f g h i j ≪≫
    (whiskerRightIso (pentagonatorWhiskerRight f g h i j)
      (α_ₜ f (g ≫ (h ≫ i)) j ≫ (f ◁ₜ α_ₜ g (h ≫ i) j) ≫
        (f ◁ₜ (g ◁ₜ α_ₜ h i j))) ≪≫ k5RightJoin12Iso' f g h i j ≪≫
      (whiskerLeftIso (α_ₜ (f ≫ g) h i ▷ₜ j)
        (whiskerRightIso (pentagonator f g (h ≫ i) j)
          (f ◁ₜ (g ◁ₜ α_ₜ h i j))) ≪≫ k5RightJoin23Iso' f g h i j ≪≫
        (whiskerLeftIso ((α_ₜ (f ≫ g) h i ▷ₜ j) ≫ α_ₜ (f ≫ g) (h ≫ i) j)
          (assocNatR f g (α_ₜ h i j)).symm ≪≫ k5RightJoin34Iso' f g h i j ≪≫
          (whiskerRightIso (pentagonator (f ≫ g) h i j)
            (α_ₜ f g (h ≫ (i ≫ j))) ≪≫
              k5RightTerminalIso' f g h i j ≪≫ Iso.refl _))))

/-- The original identity-padded terminal of `unit₂Left`, elaborated under its
generic Cells parent. Sharing this value avoids re-inferring its coherence
choice after specializing the tricategory. -/
def unit₂LeftTerminalIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ₜ f g h ≫ unitSrc f (g ≫ h) ≅ α_ₜ f g h :=
  whiskerLeftIso (α_ₜ f g h) (unitor f (g ≫ h)) ≪⊗≫ Iso.refl _

/-- The shared terminal retains the original default right/refl choice. This
is a whole-Iso equality, including the same inverse. -/
theorem unit₂LeftTerminalIso'_eq (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    unit₂LeftTerminalIso' f g h =
      whiskerLeftIso (α_ₜ f g h) (unitor f (g ≫ h)) ≪≫ ρ_ (α_ₜ f g h) := by
  dsimp only [unit₂LeftTerminalIso', bicategoricalIsoComp, BicategoricalCoherence.iso,
    BicategoricalCoherence.right, BicategoricalCoherence.refl]
  simp only [Iso.trans_refl]

/-- Iso mirror of `unit₂Left`. -/
def unit₂LeftIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : unit₂Src f g h ≅ α_ₜ f g h :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h))
      (assocNatM f (lUnit₂ g) h) ≪⊗≫
    whiskerLeftIso (((rUnit₂Inv f ▷ₜ g) ▷ₜ h) ≫ (α_ₜ f (𝟙 b) g ▷ₜ h) ≫ α_ₜ f (𝟙 b ≫ g) h)
      (leftUnitorCompWhiskerLeft f g h) ≪⊗≫
    whiskerLeftIso ((rUnit₂Inv f ▷ₜ g) ▷ₜ h)
      (whiskerRightIso (pentagonator f (𝟙 b) g h) (f ◁ₜ lUnit₂ (g ≫ h))) ≪⊗≫
    whiskerRightIso (assocNatL (rUnit₂Inv f) g h)
      (α_ₜ f (𝟙 b) (g ≫ h) ≫ (f ◁ₜ lUnit₂ (g ≫ h))) ≪⊗≫
    unit₂LeftTerminalIso' f g h

/-- Iso mirror of `unit₂Right`. -/
def unit₂RightIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : unit₂Src f g h ≅ α_ₜ f g h :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (unitorWhiskerRight f g h) (α_ₜ f g h) ≪⊗≫ Iso.refl _

/-- Iso mirror of `unit₃Left`. -/
def unit₃LeftIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : unit₃Src f g h ≅ α_ₜ f g h :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNatM f (rUnit₂Inv g) h).symm
      ((f ◁ₜ α_ₜ g (𝟙 c) h) ≫ (f ◁ₜ (g ◁ₜ lUnit₂ h))) ≪⊗≫
    whiskerRightIso (rightUnitorCompWhiskerRight f g h)
      (α_ₜ f (g ≫ 𝟙 c) h ≫ (f ◁ₜ α_ₜ g (𝟙 c) h) ≫ (f ◁ₜ (g ◁ₜ lUnit₂ h))) ≪⊗≫
    whiskerLeftIso (rUnit₂Inv (f ≫ g) ▷ₜ h)
      (whiskerRightIso (pentagonator f g (𝟙 c) h) (f ◁ₜ (g ◁ₜ lUnit₂ h))) ≪⊗≫
    whiskerLeftIso ((rUnit₂Inv (f ≫ g) ▷ₜ h) ≫ α_ₜ (f ≫ g) (𝟙 c) h)
      (assocNatR f g (lUnit₂ h)).symm ≪⊗≫
    whiskerRightIso (unitor (f ≫ g) h) (α_ₜ f g h) ≪⊗≫ Iso.refl _

/-- Iso mirror of `unit₃Right`. -/
def unit₃RightIso' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : unit₃Src f g h ≅ α_ₜ f g h :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (α_ₜ f g h) (unitorWhiskerLeft f g h) ≪⊗≫ Iso.refl _

/-! The defining forward equalities for the six axiom mirrors. -/

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (k5LeftIso' f g h i j).hom = k5Left f g h i j := rfl
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (k5RightIso' f g h i j).hom = k5Right f g h i j := rfl
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (unit₂LeftIso' f g h).hom = unit₂Left f g h := rfl
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (unit₂RightIso' f g h).hom = unit₂Right f g h := rfl
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (unit₃LeftIso' f g h).hom = unit₃Left f g h := rfl
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (unit₃RightIso' f g h).hom = unit₃Right f g h := rfl

end Axioms

section Instance

variable [instT : Tricategory.{x, w, v, u} B]
variable {a b c d e z : B}

@[instance 2000] local instance instStructInst : TricategoryStruct (Co B) :=
  TriDual.Co.tricategoryStruct
@[instance 2000] noncomputable local instance instDataInst : TricategoryData (Co B) :=
  TriDual.Co.tricategoryData
@[instance 2000] noncomputable local instance instCellsInst : TricategoryCells (Co B) :=
  TriDual.Co.tricategoryCells

/-! The three axioms at `Iso` level, stated purely in `B`. -/

theorem k5Iso (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    k5LeftIso' f g h i j = k5RightIso' f g h i j :=
  Iso.ext (Tricategory.k5 f g h i j)

theorem unit₂Iso (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    unit₂LeftIso' f g h = unit₂RightIso' f g h :=
  Iso.ext (Tricategory.unit_left f g h)

theorem unit₃Iso (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    unit₃LeftIso' f g h = unit₃RightIso' f g h :=
  Iso.ext (Tricategory.unit_right f g h)

/-- `T^co` is a tricategory. Its three axioms are those of `B`, inverted.

A `def` and not a global `instance`, following the design constraint: `Co` is a plain `def`,
so `Co B` is defeq to `B` and instance search will solve `Co ?B ≟ B` and hand back the dual's
structure on `B`'s own side, silently corrupting any two-sided statement. Apply it explicitly. -/
@[reducible] noncomputable def tricategory : Tricategory.{x, w, v, u} (Co B) where
  __ := TriDual.Co.tricategoryCells
  k5 := by
    intro a b c d e z f g h i j
    exact congrArg Iso.inv (k5Iso (B := B) (unob f) (unob g) (unob h) (unob i) (unob j))
  unit_left := by
    intro a b c d f g h
    exact congrArg Iso.inv (unit₂Iso (B := B) (unob f) (unob g) (unob h))
  unit_right := by
    intro a b c d f g h
    exact congrArg Iso.inv (unit₃Iso (B := B) (unob f) (unob g) (unob h))

end Instance

end Co

end TriDual

end CategoryTheory
