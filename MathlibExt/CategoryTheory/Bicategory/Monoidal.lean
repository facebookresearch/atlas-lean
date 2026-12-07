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

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Monoidal bicategories

Monoidal bicategories following Gordon–Power–Street *Coherence for
tricategories* and Gurski *An algebraic theory of tricategories*
Definition 3.1.2 read one dimension down.

A monoidal bicategory `M` has tensor pseudofunctor `⊗ : M×M ⥤ᵖ M`,
unit `I`, associativity and unit adjoint equivalences, and four
invertible modifications `π μ λ ρ` with nonabelian 4-cocycle `K₅`
and two unit axioms. Bicategory-level analogue of `Tricategory.Basic`.

Dictionary: `comp'↔tensor`, `≫↔ten`, `𝟙↔tensorUnit`, `◁ₜ,▷ₜ↔wl,wr`,
`⊗ₜ↔tn`, `αₜ,λₜ,ρₜ↔α₂,l₂,r₂`. Names kept for future unification,
no global instances, universes `Bicategory.{w,v}` objects `Type u`.
`Bicategory.Equivalence` adjoint equivalences (`hom`, `inv`, `unit`,
`counit`), whiskering via `tensor.map`, modifications have explicit
naturality, axioms are fields.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

universe w v u

/-! ## Tensor composition helpers -/


section Helpers

variable {M : Type u} [Bicategory.{w, v} M]

/-- `⊗ ∘ (⊗ × 1)` as a pseudofunctor `M × M × M ⥤ᵖ M`. -/
def tenL (T : (M × M) ⥤ᵖ M) : (M × M × M) ⥤ᵖ M :=
  (Pseudofunctor.unassoc _ _ _).comp ((Pseudofunctor.prodMap T (Pseudofunctor.id _)).comp T)

/-- `⊗ ∘ (1 × ⊗)` as a pseudofunctor. -/
def tenR (T : (M × M) ⥤ᵖ M) : (M × M × M) ⥤ᵖ M :=
  (Pseudofunctor.prodMap (Pseudofunctor.id _) T).comp T

/-- `⊗ ∘ (I × 1)` as a pseudofunctor `M ⥤ᵖ M`. -/
def tenUnitL (T : (M × M) ⥤ᵖ M) (I : M) : M ⥤ᵖ M :=
  (Bicategory.Prod.sectR I M).toPseudofunctor.comp T

/-- `⊗ ∘ (1 × I)` as a pseudofunctor. -/
def tenUnitR (T : (M × M) ⥤ᵖ M) (I : M) : M ⥤ᵖ M :=
  (Bicategory.Prod.sectL M I).toPseudofunctor.comp T

end Helpers

/-! ## Structure class -/

/-- A bicategory with a tensor pseudofunctor and unit object.
The weakness of `tensor` distinguishes this from `MonoidalCategory`. -/
class MonoidalBicategoryStruct (M : Type u) [Bicategory.{w, v} M] where
  /-- Tensor product as pseudofunctor. -/
  tensor : (M × M) ⥤ᵖ M
  /-- Unit object. -/
  tensorUnit : M

namespace MonoidalBicategoryStruct

variable {M : Type u} [Bicategory.{w, v} M] [MonoidalBicategoryStruct.{w, v, u} M]

/-- Tensor product of objects, notation-free abbreviation. -/
abbrev ten (f g : M) : M := tensor.obj (f, g)

/-- Left whiskering of a 1-cell by an object: `f ◁ η`. -/
abbrev wl (f : M) {g h : M} (η : g ⟶ h) : ten f g ⟶ ten f h :=
  tensor.map (𝟙 f, η)

/-- Right whiskering of a 1-cell by an object: `η ▷ h`. -/
abbrev wr {f g : M} (η : f ⟶ g) (h : M) : ten f h ⟶ ten g h :=
  tensor.map (η, 𝟙 h)

/-- Tensor product of 1-cells: `η ⊗ θ`. -/
abbrev tn {f f' g g' : M} (η : f ⟶ f') (θ : g ⟶ g') : ten f g ⟶ ten f' g' :=
  tensor.map (η, θ)

variable (M) in
/-- Triple product domain for associator. -/
abbrev Ten₃ := M × M × M

variable (M) in
/-- Quadruple product domain for pentagonator. -/
abbrev Ten₄ := M × M × M × M

variable (M) in
/-- Left-associated composite pseudofunctor. -/
abbrev compL : Ten₃ M ⥤ᵖ M := tenL tensor

variable (M) in
/-- Right-associated composite pseudofunctor. -/
abbrev compR : Ten₃ M ⥤ᵖ M := tenR tensor

variable (M) in
/-- Left unitor source pseudofunctor. -/
abbrev unitL : M ⥤ᵖ M := tenUnitL tensor tensorUnit

variable (M) in
/-- Right unitor source pseudofunctor. -/
abbrev unitR : M ⥤ᵖ M := tenUnitR tensor tensorUnit

@[simp] lemma compL_obj (f g h : M) : (compL M).obj (f, g, h) = ten (ten f g) h := rfl
@[simp] lemma compR_obj (f g h : M) : (compR M).obj (f, g, h) = ten f (ten g h) := rfl
@[simp] lemma unitL_obj (f : M) : (unitL M).obj f = ten tensorUnit f := rfl
@[simp] lemma unitR_obj (f : M) : (unitR M).obj f = ten f tensorUnit := rfl

end MonoidalBicategoryStruct

/-! ## Data class with adjoint equivalences -/

open MonoidalBicategoryStruct in
/-- Monoidal structure plus associativity and unit adjoint equivalences. -/
class MonoidalBicategoryData (M : Type u) [Bicategory.{w, v} M] extends
    MonoidalBicategoryStruct.{w, v, u} M where
  /-- Associator adjoint equivalence `⊗∘(⊗×1) ≌ ⊗∘(1×⊗)`. -/
  assoc : Bicategory.Equivalence (compL M) (compR M)
  /-- Left unitor adjoint equivalence. -/
  lUnitor : Bicategory.Equivalence (unitL M) (Pseudofunctor.id M)
  /-- Right unitor adjoint equivalence. -/
  rUnitor : Bicategory.Equivalence (unitR M) (Pseudofunctor.id M)

namespace MonoidalBicategoryData

open MonoidalBicategoryStruct

variable {M : Type u} [Bicategory.{w, v} M] [MonoidalBicategoryData.{w, v, u} M]

/-- Component of associator: `α_{f,g,h}`. -/
abbrev α₂ (f g h : M) : ten (ten f g) h ⟶ ten f (ten g h) :=
  (assoc.hom.app (f, g, h) : _)

/-- Component of left unitor. -/
abbrev l₂ (f : M) : ten tensorUnit f ⟶ f := (lUnitor.hom.app f : _)

/-- Chosen inverse of left unitor. -/
abbrev l₂i (f : M) : f ⟶ ten tensorUnit f := (lUnitor.inv.app f : _)

/-- Component of right unitor. -/
abbrev r₂ (f : M) : ten f tensorUnit ⟶ f := (rUnitor.hom.app f : _)

/-- Chosen inverse of right unitor. -/
abbrev r₂i (f : M) : f ⟶ ten f tensorUnit := (rUnitor.inv.app f : _)

end MonoidalBicategoryData

/-! ## Whiskering of 2-cells and tensor constraint cells -/

namespace MonoidalBicategoryStruct

variable {M : Type u} [Bicategory.{w, v} M] [MonoidalBicategoryStruct.{w, v, u} M]

/-- Left whiskering of a 2-cell by an object. -/
abbrev wl₃ (f : M) {g h : M} {η θ : g ⟶ h} (Γ : η ⟶ θ) : wl f η ⟶ wl f θ :=
  tensor.map₂ (𝟙 (𝟙 f), Γ)

/-- Right whiskering of a 2-cell by an object. -/
abbrev wr₃ {f g : M} {η θ : f ⟶ g} (Γ : η ⟶ θ) (h : M) : wr η h ⟶ wr θ h :=
  tensor.map₂ (Γ, 𝟙 (𝟙 h))

/-- `f ◁ 𝟙 ≅ 𝟙`. -/
def wlId (f g : M) : wl f (𝟙 g) ≅ 𝟙 (ten f g) := tensor.mapId (f, g)

/-- `𝟙 ▷ g ≅ 𝟙`. -/
def wrId (f g : M) : wr (𝟙 f) g ≅ 𝟙 (ten f g) := tensor.mapId (f, g)

/-- `f ◁ (u ≫ v) ≅ (f ◁ u) ≫ (f ◁ v)`. -/
def wlComp (f : M) {g h k : M} (u : g ⟶ h) (v : h ⟶ k) :
    wl f (u ≫ v) ≅ wl f u ≫ wl f v :=
  tensor.map₂Iso ((λ_ (𝟙 f)).symm.prod (Iso.refl (u ≫ v))) ≪≫
    tensor.mapComp (a := (f, g)) (b := (f, h)) (c := (f, k)) (𝟙 f, u) (𝟙 f, v)

/-- `(u ≫ v) ▷ h ≅ (u ▷ h) ≫ (v ▷ h)`. -/
def wrComp {f g k : M} (u : f ⟶ g) (v : g ⟶ k) (h : M) :
    wr (u ≫ v) h ≅ wr u h ≫ wr v h :=
  tensor.map₂Iso ((Iso.refl (u ≫ v)).prod (λ_ (𝟙 h)).symm) ≪≫
    tensor.mapComp (a := (f, h)) (b := (g, h)) (c := (k, h)) (u, 𝟙 h) (v, 𝟙 h)

/-- Tensor of a naturality square in first slot with a 1-cell in second. -/
def sqR {m n m' n' : M} {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'}
    (s : p ≫ q ≅ p' ≫ q') {y z : M} (wc : y ⟶ z) :
    tn p wc ≫ wr q z ≅ wr p' y ≫ tn q' wc :=
  (tensor.mapComp (a := (m, y)) (b := (m', z)) (c := (n', z)) (p, wc) (q, 𝟙 z)).symm ≪≫
    tensor.map₂Iso (s.prod (ρ_ wc ≪≫ (λ_ wc).symm)) ≪≫
    tensor.mapComp (a := (m, y)) (b := (n, y)) (c := (n', z)) (p', 𝟙 y) (q', wc)

/-- Tensor of a 1-cell in first slot with a naturality square in second. -/
def sqL {y z : M} (wc : y ⟶ z) {m n m' n' : M}
    {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'} (s : p ≫ q ≅ p' ≫ q') :
    tn wc p ≫ wl z q ≅ wl y p' ≫ tn wc q' :=
  (tensor.mapComp (a := (y, m)) (b := (z, m')) (c := (z, n')) (wc, p) (𝟙 z, q)).symm ≪≫
    tensor.map₂Iso ((ρ_ wc ≪≫ (λ_ wc).symm).prod s) ≪≫
    tensor.mapComp (a := (y, m)) (b := (y, n)) (c := (z, n')) (𝟙 y, p') (wc, q')

end MonoidalBicategoryStruct

/-! ## Naturality of associator and unitors -/

namespace MonoidalBicategoryData

open MonoidalBicategoryStruct

variable {M : Type u} [Bicategory.{w, v} M] [MonoidalBicategoryData.{w, v, u} M]

/-- Naturality of associator in first variable. -/
def assocNatL {f f' : M} (η : f ⟶ f') (g h : M) :
    wr (wr η g) h ≫ α₂ f' g h ≅ α₂ f g h ≫ wr η (ten g h) :=
  have nat : wr (wr η g) h ≫ α₂ f' g h ≅ α₂ f g h ≫ tensor.map (η, wr (𝟙 g) h) :=
    assoc.hom.naturality (a := (f, g, h)) (b := (f', g, h)) (η, 𝟙 g, 𝟙 h)
  nat ≪≫ whiskerLeftIso _ (tensor.map₂Iso ((Iso.refl η).prod (wrId g h)))

/-- Naturality of associator in middle variable. -/
def assocNatM (f : M) {g g' : M} (η : g ⟶ g') (h : M) :
    wr (wl f η) h ≫ α₂ f g' h ≅ α₂ f g h ≫ wl f (wr η h) :=
  assoc.hom.naturality (a := (f, g, h)) (b := (f, g', h)) (𝟙 f, η, 𝟙 h)

/-- Naturality of associator in last variable. -/
def assocNatR (f g : M) {h h' : M} (η : h ⟶ h') :
    wl (ten f g) η ≫ α₂ f g h' ≅ α₂ f g h ≫ wl f (wl g η) :=
  have nat : tensor.map (wr (𝟙 f) g, η) ≫ α₂ f g h' ≅ α₂ f g h ≫ wl f (wl g η) :=
    assoc.hom.naturality (a := (f, g, h)) (b := (f, g, h')) (𝟙 f, 𝟙 g, η)
  whiskerRightIso (tensor.map₂Iso ((wrId f g).prod (Iso.refl η))).symm _ ≪≫ nat

/-- Naturality of associator at arbitrary triple. -/
def assocNat {f f' g g' h h' : M} (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    tn (tn u₁ u₂) u₃ ≫ α₂ f' g' h' ≅ α₂ f g h ≫ tn u₁ (tn u₂ u₃) :=
  assoc.hom.naturality (a := (f, g, h)) (b := (f', g', h')) (u₁, u₂, u₃)

/-- Naturality of left unitor. -/
def lUnitNat {f f' : M} (u : f ⟶ f') : wl tensorUnit u ≫ l₂ f' ≅ l₂ f ≫ u :=
  lUnitor.hom.naturality u

/-- Naturality of right unitor inverse. -/
def rUnitInvNat {f f' : M} (u : f ⟶ f') : u ≫ r₂i f' ≅ r₂i f ≫ wr u tensorUnit :=
  rUnitor.inv.naturality u

/-! ### Sources and targets of modifications -/

/-- Source of pentagonator `π`. -/
abbrev pentSrc (f g h i : M) : ten (ten (ten f g) h) i ⟶ ten f (ten g (ten h i)) :=
  wr (α₂ f g h) i ≫ α₂ f (ten g h) i ≫ wl f (α₂ g h i)

/-- Target of pentagonator `π`. -/
abbrev pentTgt (f g h i : M) : ten (ten (ten f g) h) i ⟶ ten f (ten g (ten h i)) :=
  α₂ (ten f g) h i ≫ α₂ f g (ten h i)

/-- Source of `μ`. -/
abbrev unitSrc (f g : M) : ten f g ⟶ ten f g :=
  wr (r₂i f) g ≫ α₂ f tensorUnit g ≫ wl f (l₂ g)

/-- Source of left unitor modification `λ`. -/
abbrev lUnitSrc (f g : M) : ten (ten tensorUnit f) g ⟶ ten f g := wr (l₂ f) g

/-- Target of left unitor modification. -/
abbrev lUnitTgt (f g : M) : ten (ten tensorUnit f) g ⟶ ten f g :=
  α₂ tensorUnit f g ≫ l₂ (ten f g)

/-- Source of right unitor modification `ρ`. -/
abbrev rUnitSrc (f g : M) : ten f g ⟶ ten f (ten g tensorUnit) := wl f (r₂i g)

/-- Target of right unitor modification. -/
abbrev rUnitTgt (f g : M) : ten f g ⟶ ten f (ten g tensorUnit) :=
  r₂i (ten f g) ≫ α₂ f g tensorUnit

variable {f f' g g' h h' i i' : M}

/-- Naturality of pentagonator source. -/
def pentSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    tn (tn (tn u₁ u₂) u₃) u₄ ≫ pentSrc f' g' h' i' ⟶
      pentSrc f g h i ≫ tn u₁ (tn u₂ (tn u₃ u₄)) :=
  𝟙 _ ⊗≫
    (sqR (assocNat u₁ u₂ u₃) u₄).hom ▷ (α₂ f' (ten g' h') i' ≫ wl f' (α₂ g' h' i')) ⊗≫
    wr (α₂ f g h) i ◁ ((assocNat u₁ (tn u₂ u₃) u₄).hom ▷ wl f' (α₂ g' h' i')) ⊗≫
    (wr (α₂ f g h) i ≫ α₂ f (ten g h) i) ◁ (sqL u₁ (assocNat u₂ u₃ u₄)).hom ⊗≫ 𝟙 _

/-- Naturality of pentagonator target. -/
def pentTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    tn (tn (tn u₁ u₂) u₃) u₄ ≫ pentTgt f' g' h' i' ⟶
      pentTgt f g h i ≫ tn u₁ (tn u₂ (tn u₃ u₄)) :=
  𝟙 _ ⊗≫ (assocNat (tn u₁ u₂) u₃ u₄).hom ▷ α₂ f' g' (ten h' i') ⊗≫
    α₂ (ten f g) h i ◁ (assocNat u₁ u₂ (tn u₃ u₄)).hom ⊗≫ 𝟙 _

/-- Naturality of `μ` source. -/
def unitSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    tn u₁ u₂ ≫ unitSrc f' g' ⟶ unitSrc f g ≫ tn u₁ u₂ :=
  𝟙 _ ⊗≫
    (sqR (rUnitInvNat u₁) u₂).hom ▷ (α₂ f' tensorUnit g' ≫ wl f' (l₂ g')) ⊗≫
    wr (r₂i f) g ◁ ((assocNat u₁ (𝟙 tensorUnit) u₂).hom ▷ wl f' (l₂ g')) ⊗≫
    (wr (r₂i f) g ≫ α₂ f tensorUnit g) ◁ (sqL u₁ (lUnitNat u₂)).hom ⊗≫ 𝟙 _

/-- Naturality of `μ` target (identity). -/
def unitTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    tn u₁ u₂ ≫ 𝟙 (ten f' g') ⟶ 𝟙 (ten f g) ≫ tn u₁ u₂ :=
  (ρ_ (tn u₁ u₂)).hom ≫ (λ_ (tn u₁ u₂)).inv

/-- Naturality of left unitor modification source. -/
def lUnitSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    tn (wl tensorUnit u₁) u₂ ≫ lUnitSrc f' g' ⟶ lUnitSrc f g ≫ tn u₁ u₂ :=
  (sqR (lUnitNat u₁) u₂).hom

/-- Naturality of left unitor modification target. -/
def lUnitTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    tn (wl tensorUnit u₁) u₂ ≫ lUnitTgt f' g' ⟶ lUnitTgt f g ≫ tn u₁ u₂ :=
  𝟙 _ ⊗≫ (assocNat (𝟙 tensorUnit) u₁ u₂).hom ▷ l₂ (ten f' g') ⊗≫
    α₂ tensorUnit f g ◁ (lUnitNat (tn u₁ u₂)).hom ⊗≫ 𝟙 _

/-- Naturality of right unitor modification source. -/
def rUnitSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    tn u₁ u₂ ≫ rUnitSrc f' g' ⟶ rUnitSrc f g ≫ tn u₁ (wr u₂ tensorUnit) :=
  (sqL u₁ (rUnitInvNat u₂)).hom

/-- Naturality of right unitor modification target. -/
def rUnitTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    tn u₁ u₂ ≫ rUnitTgt f' g' ⟶ rUnitTgt f g ≫ tn u₁ (wr u₂ tensorUnit) :=
  𝟙 _ ⊗≫ (rUnitInvNat (tn u₁ u₂)).hom ▷ α₂ f' g' tensorUnit ⊗≫
    r₂i (ten f g) ◁ (assocNat u₁ u₂ (𝟙 tensorUnit)).hom ⊗≫ 𝟙 _

end MonoidalBicategoryData

/-! ## Cells class with four modifications -/

open MonoidalBicategoryStruct MonoidalBicategoryData in
/-- Monoidal data plus the four invertible modifications `π μ λ ρ`. -/
class MonoidalBicategoryCells (M : Type u) [Bicategory.{w, v} M] extends
    MonoidalBicategoryData.{w, v, u} M where
  /-- Pentagonator `π`. -/
  pentagonator (f g h i : M) : pentSrc f g h i ≅ pentTgt f g h i
  /-- `π` naturality as modification. -/
  pentagonator_naturality {f f' g g' h h' i i' : M}
      (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
      tn (tn (tn u₁ u₂) u₃) u₄ ◁ (pentagonator f' g' h' i').hom ≫ pentTgtNat u₁ u₂ u₃ u₄ =
        pentSrcNat u₁ u₂ u₃ u₄ ≫ (pentagonator f g h i).hom ▷ tn u₁ (tn u₂ (tn u₃ u₄))
  /-- Middle unitor `μ`. -/
  unitor (f g : M) : unitSrc f g ≅ 𝟙 (ten f g)
  /-- `μ` naturality. -/
  unitor_naturality {f f' g g' : M} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
      tn u₁ u₂ ◁ (unitor f' g').hom ≫ unitTgtNat u₁ u₂ =
        unitSrcNat u₁ u₂ ≫ (unitor f g).hom ▷ tn u₁ u₂
  /-- Left unitor modification `λ`. -/
  leftUnitorComp (f g : M) : lUnitSrc f g ≅ lUnitTgt f g
  /-- `λ` naturality. -/
  leftUnitorComp_naturality {f f' g g' : M} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
      tn (wl tensorUnit u₁) u₂ ◁ (leftUnitorComp f' g').hom ≫ lUnitTgtNat u₁ u₂ =
        lUnitSrcNat u₁ u₂ ≫ (leftUnitorComp f g).hom ▷ tn u₁ u₂
  /-- Right unitor modification `ρ`. -/
  rightUnitorComp (f g : M) : rUnitSrc f g ≅ rUnitTgt f g
  /-- `ρ` naturality. -/
  rightUnitorComp_naturality {f f' g g' : M} (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
      tn u₁ u₂ ◁ (rightUnitorComp f' g').hom ≫ rUnitTgtNat u₁ u₂ =
        rUnitSrcNat u₁ u₂ ≫ (rightUnitorComp f g).hom ▷ tn u₁ (wr u₂ tensorUnit)

namespace MonoidalBicategoryCells

open MonoidalBicategoryStruct MonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [MonoidalBicategoryCells.{w, v, u} M]

section Whisker

/-- Left whiskering of invertible 2-cell by object. -/
def wlIso₃ (f : M) {g h : M} {η θ : g ⟶ h} (Γ : η ≅ θ) : wl f η ≅ wl f θ :=
  tensor.map₂Iso ((Iso.refl (𝟙 f)).prod Γ)

/-- Right whiskering of invertible 2-cell by object. -/
def wrIso₃ {f g : M} {η θ : f ⟶ g} (Γ : η ≅ θ) (h : M) : wr η h ≅ wr θ h :=
  tensor.map₂Iso (Γ.prod (Iso.refl (𝟙 h)))

/-- Left whisker over threefold composite. -/
def wlComp₃ (f : M) {g h k l : M} (u : g ⟶ h) (v : h ⟶ k) (wc : k ⟶ l) :
    wl f (u ≫ v ≫ wc) ≅ wl f u ≫ wl f v ≫ wl f wc :=
  wlComp f u (v ≫ wc) ≪≫ whiskerLeftIso _ (wlComp f v wc)

/-- Right whisker over threefold composite. -/
def wrComp₃ {f g k l : M} (u : f ⟶ g) (v : g ⟶ k) (wc : k ⟶ l) (h : M) :
    wr (u ≫ v ≫ wc) h ≅ wr u h ≫ wr v h ≫ wr wc h :=
  wrComp u (v ≫ wc) h ≪≫ whiskerLeftIso _ (wrComp v wc h)

end Whisker

section K5

variable (f g h i j : M)

/-- Six-step source path for `K₅`. -/
abbrev k5Src : ten (ten (ten (ten f g) h) i) j ⟶ ten f (ten g (ten h (ten i j))) :=
  wr (wr (α₂ f g h) i) j ≫ wr (α₂ f (ten g h) i) j ≫ wr (wl f (α₂ g h i)) j ≫
    α₂ f (ten g (ten h i)) j ≫ wl f (α₂ g (ten h i) j) ≫ wl f (wl g (α₂ h i j))

/-- Three-step target path for `K₅`. -/
abbrev k5Tgt : ten (ten (ten (ten f g) h) i) j ⟶ ten f (ten g (ten h (ten i j))) :=
  α₂ (ten (ten f g) h) i j ≫ α₂ (ten f g) h (ten i j) ≫ α₂ f g (ten h (ten i j))

/-- Pentagonator whiskered on left. -/
def pentagonatorWhiskerLeft :
    wl f (wr (α₂ g h i) j) ≫ wl f (α₂ g (ten h i) j) ≫ wl f (wl g (α₂ h i j)) ≅
      wl f (α₂ (ten g h) i j) ≫ wl f (α₂ g h (ten i j)) :=
  (wlComp₃ f _ _ _).symm ≪≫ wlIso₃ f (pentagonator g h i j) ≪≫ wlComp f _ _

/-- Pentagonator whiskered on right. -/
def pentagonatorWhiskerRight :
    wr (wr (α₂ f g h) i) j ≫ wr (α₂ f (ten g h) i) j ≫ wr (wl f (α₂ g h i)) j ≅
      wr (α₂ (ten f g) h i) j ≫ wr (α₂ f g (ten h i)) j :=
  (wrComp₃ _ _ _ j).symm ≪≫ wrIso₃ (pentagonator f g h i) j ≪≫ wrComp _ _ j

/-- Left pasting for `K₅` axiom. -/
def k5Left : k5Src f g h i j ⟶ k5Tgt f g h i j :=
  𝟙 _ ⊗≫
    ((wr (wr (α₂ f g h) i) j ≫ wr (α₂ f (ten g h) i) j)) ◁
      ((assocNatM f (α₂ g h i) j).hom ▷
        (wl f (α₂ g (ten h i) j) ≫ wl f (wl g (α₂ h i j)))) ⊗≫
    (wr (wr (α₂ f g h) i) j ≫ wr (α₂ f (ten g h) i) j ≫ α₂ f (ten (ten g h) i) j) ◁
      (pentagonatorWhiskerLeft f g h i j).hom ⊗≫
    wr (wr (α₂ f g h) i) j ◁
      ((pentagonator f (ten g h) i j).hom ▷ wl f (α₂ g h (ten i j))) ⊗≫
    (assocNatL (α₂ f g h) i j).hom ▷
      (α₂ f (ten g h) (ten i j) ≫ wl f (α₂ g h (ten i j))) ⊗≫
    α₂ (ten (ten f g) h) i j ◁ (pentagonator f g h (ten i j)).hom ⊗≫ 𝟙 _

/-- Right pasting for `K₅` axiom. -/
def k5Right : k5Src f g h i j ⟶ k5Tgt f g h i j :=
  𝟙 _ ⊗≫
    (pentagonatorWhiskerRight f g h i j).hom ▷
      (α₂ f (ten g (ten h i)) j ≫ wl f (α₂ g (ten h i) j) ≫ wl f (wl g (α₂ h i j))) ⊗≫
    wr (α₂ (ten f g) h i) j ◁
      ((pentagonator f g (ten h i) j).hom ▷ wl f (wl g (α₂ h i j))) ⊗≫
    (wr (α₂ (ten f g) h i) j ≫ α₂ (ten f g) (ten h i) j) ◁
      (assocNatR f g (α₂ h i j)).inv ⊗≫
    (pentagonator (ten f g) h i j).hom ▷ α₂ f g (ten h (ten i j)) ⊗≫ 𝟙 _

end K5

section Units

variable (f g h : M)

/-- `μ` whiskered right. -/
def unitorWhiskerRight :
    wr (wr (r₂i f) g) h ≫ wr (α₂ f tensorUnit g) h ≫ wr (wl f (l₂ g)) h ≅
      𝟙 (ten (ten f g) h) :=
  (wrComp₃ _ _ _ h).symm ≪≫ wrIso₃ (unitor f g) h ≪≫ wrId (ten f g) h

/-- `μ` whiskered left. -/
def unitorWhiskerLeft :
    wl f (wr (r₂i g) h) ≫ wl f (α₂ g tensorUnit h) ≫ wl f (wl g (l₂ h)) ≅
      𝟙 (ten f (ten g h)) :=
  (wlComp₃ f _ _ _).symm ≪≫ wlIso₃ f (unitor g h) ≪≫ wlId f (ten g h)

/-- `λ` whiskered left. -/
def leftUnitorCompWhiskerLeft :
    wl f (wr (l₂ g) h) ≅ wl f (α₂ tensorUnit g h) ≫ wl f (l₂ (ten g h)) :=
  wlIso₃ f (leftUnitorComp g h) ≪≫ wlComp f _ _

/-- `ρ` whiskered right. -/
def rightUnitorCompWhiskerRight :
    wr (wl f (r₂i g)) h ≅ wr (r₂i (ten f g)) h ≫ wr (α₂ f g tensorUnit) h :=
  wrIso₃ (rightUnitorComp f g) h ≪≫ wrComp _ _ h

/-- Common source for second unit axiom. -/
abbrev unit₂Src : ten (ten f g) h ⟶ ten f (ten g h) :=
  wr (wr (r₂i f) g) h ≫ wr (α₂ f tensorUnit g) h ≫ wr (wl f (l₂ g)) h ≫ α₂ f g h

/-- Left pasting for second unit axiom. -/
def unit₂Left : unit₂Src f g h ⟶ α₂ f g h :=
  𝟙 _ ⊗≫
    (wr (wr (r₂i f) g) h ≫ wr (α₂ f tensorUnit g) h) ◁ (assocNatM f (l₂ g) h).hom ⊗≫
    (wr (wr (r₂i f) g) h ≫ wr (α₂ f tensorUnit g) h ≫ α₂ f (ten tensorUnit g) h) ◁
      (leftUnitorCompWhiskerLeft f g h).hom ⊗≫
    wr (wr (r₂i f) g) h ◁ ((pentagonator f tensorUnit g h).hom ▷ wl f (l₂ (ten g h))) ⊗≫
    (assocNatL (r₂i f) g h).hom ▷ (α₂ f tensorUnit (ten g h) ≫ wl f (l₂ (ten g h))) ⊗≫
    α₂ f g h ◁ (unitor f (ten g h)).hom ⊗≫ 𝟙 _

/-- Right pasting for second unit axiom. -/
def unit₂Right : unit₂Src f g h ⟶ α₂ f g h :=
  𝟙 _ ⊗≫ (unitorWhiskerRight f g h).hom ▷ α₂ f g h ⊗≫ 𝟙 _

/-- Common source for third unit axiom. -/
abbrev unit₃Src : ten (ten f g) h ⟶ ten f (ten g h) :=
  α₂ f g h ≫ wl f (wr (r₂i g) h) ≫ wl f (α₂ g tensorUnit h) ≫ wl f (wl g (l₂ h))

/-- Left pasting for third unit axiom. -/
def unit₃Left : unit₃Src f g h ⟶ α₂ f g h :=
  𝟙 _ ⊗≫
    (assocNatM f (r₂i g) h).inv ▷ (wl f (α₂ g tensorUnit h) ≫ wl f (wl g (l₂ h))) ⊗≫
    (rightUnitorCompWhiskerRight f g h).hom ▷
      (α₂ f (ten g tensorUnit) h ≫ wl f (α₂ g tensorUnit h) ≫ wl f (wl g (l₂ h))) ⊗≫
    wr (r₂i (ten f g)) h ◁
      ((pentagonator f g tensorUnit h).hom ▷ wl f (wl g (l₂ h))) ⊗≫
    (wr (r₂i (ten f g)) h ≫ α₂ (ten f g) tensorUnit h) ◁ (assocNatR f g (l₂ h)).inv ⊗≫
    (unitor (ten f g) h).hom ▷ α₂ f g h ⊗≫ 𝟙 _

/-- Right pasting for third unit axiom. -/
def unit₃Right : unit₃Src f g h ⟶ α₂ f g h :=
  𝟙 _ ⊗≫ α₂ f g h ◁ (unitorWhiskerLeft f g h).hom ⊗≫ 𝟙 _

end Units

end MonoidalBicategoryCells

/-! ## Monoidal bicategory class -/

open MonoidalBicategoryStruct MonoidalBicategoryData MonoidalBicategoryCells in
/-- A monoidal bicategory with `K₅` and unit axioms. -/
class MonoidalBicategory (M : Type u) [Bicategory.{w, v} M] extends
    MonoidalBicategoryCells.{w, v, u} M where
  /-- Nonabelian 4-cocycle `K₅`. -/
  k5 (f g h i j : M) : k5Left f g h i j = k5Right f g h i j
  /-- Left unit axiom. -/
  unit_left (f g h : M) : unit₂Left f g h = unit₂Right f g h
  /-- Right unit axiom. -/
  unit_right (f g h : M) : unit₃Left f g h = unit₃Right f g h

end CategoryTheory
