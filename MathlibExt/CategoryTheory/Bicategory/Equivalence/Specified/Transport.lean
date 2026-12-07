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

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Functor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Heterogeneous transport by specified equivalences

Specified equivalences at three objects transport arbitrary one-cells between different
hom-categories. The actual middle counit supplies the compositor and counit square,
including arbitrary-two-cell naturality, an ordinary natural isomorphism, and composition
compatibility. No triangle identity is used.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.SpecifiedEquivalence

open Category Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- Transport between two different hom-categories along specified object
equivalences.  The object formula is right-associated:
`f ↦ e₀.hom ≫ (f ≫ e₁.inv)`. -/
def transportFunctor {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) :
    (X ⟶ Y) ⥤ (E₀ ⟶ E₁) :=
  Bicategory.postcomp X e₁.inv ⋙ Bicategory.precomp E₁ e₀.hom

/-- Heterogeneous transport by specified equivalences is an equivalence of
hom categories. No triangle axiom is required from either input. -/
theorem transportFunctor_isEquivalence {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) :
    (transportFunctor e₀ e₁).IsEquivalence := by
  let _ : (postcomp X e₁.inv).IsEquivalence :=
    e₁.isEquivalence_postcomp_inv X
  let _ : (precomp E₁ e₀.hom).IsEquivalence :=
    e₀.isEquivalence_precomp E₁
  change (postcomp X e₁.inv ⋙ precomp E₁ e₀.hom).IsEquivalence
  infer_instance

@[simp]
theorem transportFunctor_obj {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    (transportFunctor e₀ e₁).obj f = e₀.hom ≫ (f ≫ e₁.inv) :=
  rfl

@[simp]
theorem transportFunctor_map {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y)
    {f g : X ⟶ Y} (η : f ⟶ g) :
    (transportFunctor e₀ e₁).map η = e₀.hom ◁ (η ▷ e₁.inv) :=
  rfl

/-- The compositor for heterogeneous transport.  It inserts the inverse of
the actual middle counit and retains every associator and unitor. -/
def transportMapCompIso {E₀ X E₁ Y E₂ Z : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y)
    (e₂ : SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (transportFunctor e₀ e₂).obj (f ≫ g) ≅
      (transportFunctor e₀ e₁).obj f ≫
        (transportFunctor e₁ e₂).obj g := by
  let q := g ≫ e₂.inv
  change e₀.hom ≫ ((f ≫ g) ≫ e₂.inv) ≅
    (e₀.hom ≫ (f ≫ e₁.inv)) ≫ (e₁.hom ≫ q)
  exact
    Bicategory.whiskerLeftIso e₀.hom (α_ f g e₂.inv) ≪≫
    Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f
        ((λ_ q).symm ≪≫
          Bicategory.whiskerRightIso e₁.counit.symm q)) ≪≫
    Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f (α_ e₁.inv e₁.hom q) ≪≫
        (α_ f e₁.inv (e₁.hom ≫ q)).symm) ≪≫
    (α_ e₀.hom (f ≫ e₁.inv) (e₁.hom ≫ q)).symm

@[simp]
theorem transportMapCompIso_hom {E₀ X E₁ Y E₂ Z : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y)
    (e₂ : SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let q := g ≫ e₂.inv
    let s₁ := Bicategory.whiskerLeftIso e₀.hom (α_ f g e₂.inv)
    let s₂ := Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f
        ((λ_ q).symm ≪≫ Bicategory.whiskerRightIso e₁.counit.symm q))
    let s₃ := Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f (α_ e₁.inv e₁.hom q) ≪≫
        (α_ f e₁.inv (e₁.hom ≫ q)).symm)
    let s₄ := (α_ e₀.hom (f ≫ e₁.inv) (e₁.hom ≫ q)).symm
    (transportMapCompIso e₀ e₁ e₂ f g).hom =
      s₁.hom ≫ s₂.hom ≫ s₃.hom ≫ s₄.hom :=
  rfl

@[simp]
theorem transportMapCompIso_inv {E₀ X E₁ Y E₂ Z : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y)
    (e₂ : SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let q := g ≫ e₂.inv
    let s₁ := Bicategory.whiskerLeftIso e₀.hom (α_ f g e₂.inv)
    let s₂ := Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f
        ((λ_ q).symm ≪≫ Bicategory.whiskerRightIso e₁.counit.symm q))
    let s₃ := Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f (α_ e₁.inv e₁.hom q) ≪≫
        (α_ f e₁.inv (e₁.hom ≫ q)).symm)
    let s₄ := (α_ e₀.hom (f ≫ e₁.inv) (e₁.hom ≫ q)).symm
    (transportMapCompIso e₀ e₁ e₂ f g).inv =
      ((s₄.inv ≫ s₃.inv) ≫ s₂.inv) ≫ s₁.inv :=
  rfl

/-- The canonical counit square for a transported one-cell.  It cancels the
chosen target inverse against its forward cell and keeps the source forward
cell fixed. -/
def transportCounitIso {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    (transportFunctor e₀ e₁).obj f ≫ e₁.hom ≅ e₀.hom ≫ f := by
  change (e₀.hom ≫ (f ≫ e₁.inv)) ≫ e₁.hom ≅ e₀.hom ≫ f
  exact
    α_ e₀.hom (f ≫ e₁.inv) e₁.hom ≪≫
    Bicategory.whiskerLeftIso e₀.hom (α_ f e₁.inv e₁.hom) ≪≫
    Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f e₁.counit) ≪≫
    Bicategory.whiskerLeftIso e₀.hom (ρ_ f)

@[simp]
theorem transportCounitIso_hom {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    let s₁ := α_ e₀.hom (f ≫ e₁.inv) e₁.hom
    let s₂ := Bicategory.whiskerLeftIso e₀.hom
      (α_ f e₁.inv e₁.hom)
    let s₃ := Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f e₁.counit)
    let s₄ := Bicategory.whiskerLeftIso e₀.hom (ρ_ f)
    (transportCounitIso e₀ e₁ f).hom =
      s₁.hom ≫ s₂.hom ≫ s₃.hom ≫ s₄.hom :=
  rfl

@[simp]
theorem transportCounitIso_inv {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    let s₁ := α_ e₀.hom (f ≫ e₁.inv) e₁.hom
    let s₂ := Bicategory.whiskerLeftIso e₀.hom
      (α_ f e₁.inv e₁.hom)
    let s₃ := Bicategory.whiskerLeftIso e₀.hom
      (Bicategory.whiskerLeftIso f e₁.counit)
    let s₄ := Bicategory.whiskerLeftIso e₀.hom (ρ_ f)
    (transportCounitIso e₀ e₁ f).inv =
      ((s₄.inv ≫ s₃.inv) ≫ s₂.inv) ≫ s₁.inv :=
  rfl

/-- The canonical counit squares compose through the genuine heterogeneous
transport compositor.  Equivalently, they form a composition-compatible
family of left-adjoint squares. -/
theorem transportCounit_comp {E₀ X E₁ Y E₂ Z : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y)
    (e₂ : SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((transportMapCompIso e₀ e₁ e₂ f g).hom ▷ e₂.hom) ≫
        Bicategory.leftAdjointSquare.vcomp
          (transportCounitIso e₀ e₁ f).hom
          (transportCounitIso e₁ e₂ g).hom =
      (transportCounitIso e₀ e₂ (f ≫ g)).hom := by
  let q := g ≫ e₂.inv
  let θ : q ≫ e₂.hom ⟶ g :=
    (α_ g e₂.inv e₂.hom).hom ≫
      (g ◁ e₂.counit.hom) ≫ (ρ_ g).hom
  have hExchange :
      (e₁.counit.inv ▷ (q ≫ e₂.hom)) ≫
          ((e₁.inv ≫ e₁.hom) ◁ θ) =
        (𝟙 Y ◁ θ) ≫ (e₁.counit.inv ▷ g) :=
    (Bicategory.whisker_exchange e₁.counit.inv θ).symm
  have hCancel :
      (e₁.counit.inv ▷ g) ≫ (e₁.counit.hom ▷ g) =
        𝟙 ((𝟙 Y) ≫ g) := by
    calc
      _ = (e₁.counit.inv ≫ e₁.counit.hom) ▷ g :=
        (Bicategory.comp_whiskerRight
          e₁.counit.inv e₁.counit.hom g).symm
      _ = (𝟙 (𝟙 Y)) ▷ g :=
        congrArg (fun z => z ▷ g) e₁.counit.inv_hom_id
      _ = _ := Bicategory.id_whiskerRight (𝟙 Y) g
  let middleHom : Type v := Y ⟶ Z
  let middleCategory : Category.{w} middleHom := inferInstance
  let exchangeSource : Y ⟶ Z := (𝟙 Y) ≫ (q ≫ e₂.hom)
  let exchangeTarget : Y ⟶ Z := (e₁.inv ≫ e₁.hom) ≫ g
  let cancelObject : Y ⟶ Z := (𝟙 Y) ≫ g
  have hExchangeCancel :
      ((e₁.counit.inv ▷ (q ≫ e₂.hom)) ≫
          ((e₁.inv ≫ e₁.hom) ◁ θ)) ≫
          (e₁.counit.hom ▷ g) =
        𝟙 Y ◁ θ := by
    calc
      _ = ((𝟙 Y ◁ θ) ≫ (e₁.counit.inv ▷ g)) ≫
          (e₁.counit.hom ▷ g) :=
        congrArg
          (fun z : exchangeSource ⟶ exchangeTarget =>
            z ≫ (e₁.counit.hom ▷ g)) hExchange
      _ = (𝟙 Y ◁ θ) ≫
          ((e₁.counit.inv ▷ g) ≫ (e₁.counit.hom ▷ g)) :=
        @Category.assoc middleHom middleCategory _ _ _ _
          (𝟙 Y ◁ θ) (e₁.counit.inv ▷ g) (e₁.counit.hom ▷ g)
      _ = (𝟙 Y ◁ θ) ≫ 𝟙 cancelObject :=
        congrArg (fun z : cancelObject ⟶ cancelObject => (𝟙 Y ◁ θ) ≫ z)
          hCancel
      _ = _ := middleCategory.comp_id (𝟙 Y ◁ θ)
  dsimp only [q, θ, exchangeSource, exchangeTarget, cancelObject] at hExchangeCancel
  simp only [transportMapCompIso_hom, transportCounitIso_hom,
    transportFunctor_obj, Bicategory.leftAdjointSquare.vcomp,
    Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  bicat_rewrite using hExchangeCancel
  bicategory

/-- Naturality of the canonical counit comparison in any original two-cell.
Only associator naturality, whiskering exchange with the actual target
counit, and right-unitor naturality are used; no adjoint triangle is needed. -/
theorem transportCounitIso_naturality {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y)
    {f g : X ⟶ Y} (η : f ⟶ g) :
    ((transportFunctor e₀ e₁).map η ▷ e₁.hom) ≫
        (transportCounitIso e₀ e₁ g).hom =
      (transportCounitIso e₀ e₁ f).hom ≫ e₀.hom ◁ η := by
  let s₁f := (α_ e₀.hom (f ≫ e₁.inv) e₁.hom).hom
  let s₁g := (α_ e₀.hom (g ≫ e₁.inv) e₁.hom).hom
  let s₂f := e₀.hom ◁ (α_ f e₁.inv e₁.hom).hom
  let s₂g := e₀.hom ◁ (α_ g e₁.inv e₁.hom).hom
  let s₃f := e₀.hom ◁ (f ◁ e₁.counit.hom)
  let s₃g := e₀.hom ◁ (g ◁ e₁.counit.hom)
  let s₄f := e₀.hom ◁ (ρ_ f).hom
  let s₄g := e₀.hom ◁ (ρ_ g).hom
  let v₀ := (transportFunctor e₀ e₁).map η ▷ e₁.hom
  let v₁ := e₀.hom ◁ ((η ▷ e₁.inv) ▷ e₁.hom)
  let v₂ := e₀.hom ◁ (η ▷ (e₁.inv ≫ e₁.hom))
  let v₃ := e₀.hom ◁ (η ▷ 𝟙 Y)
  let v₄ := e₀.hom ◁ η
  let targetHom : Type v := E₀ ⟶ Y
  let targetCategory : Category.{w} targetHom := inferInstance
  have h₁ : v₀ ≫ s₁g = s₁f ≫ v₁ := by
    change ((e₀.hom ◁ (η ▷ e₁.inv)) ▷ e₁.hom) ≫
        (α_ e₀.hom (g ≫ e₁.inv) e₁.hom).hom =
      (α_ e₀.hom (f ≫ e₁.inv) e₁.hom).hom ≫
        e₀.hom ◁ ((η ▷ e₁.inv) ▷ e₁.hom)
    exact Bicategory.associator_naturality_middle e₀.hom
      (η ▷ e₁.inv) e₁.hom
  have h₂ : v₁ ≫ s₂g = s₂f ≫ v₂ := by
    dsimp only [v₁, s₂g, s₂f, v₂]
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun z => e₀.hom ◁ z)
      (Bicategory.associator_naturality_left η e₁.inv e₁.hom)
  have h₃ : v₂ ≫ s₃g = s₃f ≫ v₃ := by
    dsimp only [v₂, s₃g, s₃f, v₃]
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun z => e₀.hom ◁ z)
      (Bicategory.whisker_exchange η e₁.counit.hom).symm
  have h₄ : v₃ ≫ s₄g = s₄f ≫ v₄ := by
    dsimp only [v₃, s₄g, s₄f, v₄]
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun z => e₀.hom ◁ z) (Bicategory.rightUnitor_naturality η)
  let Jf := transportCounitIso e₀ e₁ f
  let Jg := transportCounitIso e₀ e₁ g
  have hJf : Jf.hom = s₁f ≫ (s₂f ≫ (s₃f ≫ s₄f)) := by
    change (transportCounitIso e₀ e₁ f).hom =
      s₁f ≫ (s₂f ≫ (s₃f ≫ s₄f))
    exact transportCounitIso_hom e₀ e₁ f
  have hJg : Jg.hom = s₁g ≫ (s₂g ≫ (s₃g ≫ s₄g)) := by
    change (transportCounitIso e₀ e₁ g).hom =
      s₁g ≫ (s₂g ≫ (s₃g ≫ s₄g))
    exact transportCounitIso_hom e₀ e₁ g
  have hPaste :
      v₀ ≫ (s₁g ≫ (s₂g ≫ (s₃g ≫ s₄g))) =
        s₁f ≫ (s₂f ≫ (s₃f ≫ (s₄f ≫ v₄))) := by
    let e₀ := (@Category.assoc targetHom targetCategory _ _ _ _
      v₀ s₁g (s₂g ≫ (s₃g ≫ s₄g))).symm
    let e₁ := congrArg (fun z => z ≫ (s₂g ≫ (s₃g ≫ s₄g))) h₁
    let e₂ := @Category.assoc targetHom targetCategory _ _ _ _
      s₁f v₁ (s₂g ≫ (s₃g ≫ s₄g))
    let e₃ := congrArg (fun z => s₁f ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        v₁ s₂g (s₃g ≫ s₄g)).symm
    let e₄ := congrArg (fun z => s₁f ≫ (z ≫ (s₃g ≫ s₄g))) h₂
    let e₅ := congrArg (fun z => s₁f ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _
        s₂f v₂ (s₃g ≫ s₄g))
    let e₆ := congrArg (fun z => s₁f ≫ (s₂f ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _ v₂ s₃g s₄g).symm
    let e₇ := congrArg (fun z => s₁f ≫ (s₂f ≫ (z ≫ s₄g))) h₃
    let e₈ := congrArg (fun z => s₁f ≫ (s₂f ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _ s₃f v₃ s₄g)
    let e₉ := congrArg (fun z => s₁f ≫ (s₂f ≫ (s₃f ≫ z))) h₄
    exact e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans
      (e₅.trans (e₆.trans (e₇.trans (e₈.trans e₉))))))))
  have hWordLeft :
      ((transportFunctor e₀ e₁).map η ▷ e₁.hom) ≫ Jg.hom =
        v₀ ≫ (s₁g ≫ (s₂g ≫ (s₃g ≫ s₄g))) :=
    congrArg (fun z => v₀ ≫ z) hJg
  have hWordRightRaw :
      Jf.hom ≫ e₀.hom ◁ η =
        (s₁f ≫ (s₂f ≫ (s₃f ≫ s₄f))) ≫ v₄ :=
    congrArg (fun z => z ≫ v₄) hJf
  have hWordRightAssoc :
      (s₁f ≫ (s₂f ≫ (s₃f ≫ s₄f))) ≫ v₄ =
        s₁f ≫ (s₂f ≫ (s₃f ≫ (s₄f ≫ v₄))) := by
    let e₀ := @Category.assoc targetHom targetCategory _ _ _ _
      s₁f (s₂f ≫ (s₃f ≫ s₄f)) v₄
    let e₁ := congrArg (fun z => s₁f ≫ z)
      (@Category.assoc targetHom targetCategory _ _ _ _ s₂f (s₃f ≫ s₄f) v₄)
    let e₂ := congrArg (fun z => s₁f ≫ (s₂f ≫ z))
      (@Category.assoc targetHom targetCategory _ _ _ _ s₃f s₄f v₄)
    exact e₀.trans (e₁.trans e₂)
  exact hWordLeft.trans (hPaste.trans (hWordRightRaw.trans hWordRightAssoc).symm)

/-- The true ordinary natural isomorphism from transport followed by the target
forward cell to precomposition by the source forward cell. -/
def transportCounitNatIso {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) :
    transportFunctor e₀ e₁ ⋙ Bicategory.postcomp E₀ e₁.hom ≅
      Bicategory.precomp Y e₀.hom :=
  NatIso.ofComponents (fun f => transportCounitIso e₀ e₁ f) (by
    intro f g η
    change ((transportFunctor e₀ e₁).map η ▷ e₁.hom) ≫
        (transportCounitIso e₀ e₁ g).hom =
      (transportCounitIso e₀ e₁ f).hom ≫ e₀.hom ◁ η
    exact transportCounitIso_naturality e₀ e₁ η)

/-- Whole component of the canonical counit natural isomorphism; callers do
not need to unfold its constructor to recover the specified four-stage Iso. -/
@[simp]
theorem transportCounitNatIso_app {E₀ X E₁ Y : C}
    (e₀ : SpecifiedEquivalence E₀ X)
    (e₁ : SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    (transportCounitNatIso e₀ e₁).app f = transportCounitIso e₀ e₁ f := by
  apply Iso.ext
  rfl

end CategoryTheory.Bicategory.SpecifiedEquivalence
