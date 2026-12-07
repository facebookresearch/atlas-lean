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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Basic
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Coherence of right-associated hom transport

The chosen four-stage compositor retains the actual middle-object
counit inverse. Its two naturality laws, associativity and both units
are equations of original two-cells in arbitrary weak bicategories.
These laws concern the transport, not a packaged inverse pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Naturality of the chosen transport compositor in its left factor, proved
stage by stage from native associator naturality and fixed-cell exchange. -/
theorem homTransportMapCompIso_naturality_left (hF : F.IsBiequivalence)
    {c d k : C} {f f' : c ⟶ d} (η : f ⟶ f') (g : d ⟶ k) :
    (homTransport hF c k).map (η ▷ g) ≫
        (homTransportMapCompIso hF f' g).hom =
      (homTransportMapCompIso hF f g).hom ≫
        (homTransport hF c d).map η ▷ (homTransport hF d k).obj g := by
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  let ek := objObjPreimageEquivalence hF k
  let q := g ≫ ek.inv
  let P := (ed.inv ≫ ed.hom) ≫ q
  let Q := ed.hom ≫ q
  let U := (λ_ q).symm ≪≫ Bicategory.whiskerRightIso ed.counit.symm q
  -- Stage isomorphisms for f and f'.
  let s₁f := Bicategory.whiskerLeftIso ec.hom (α_ f g ek.inv)
  let s₁f' := Bicategory.whiskerLeftIso ec.hom (α_ f' g ek.inv)
  let s₂f := Bicategory.whiskerLeftIso ec.hom (Bicategory.whiskerLeftIso f U)
  let s₂f' := Bicategory.whiskerLeftIso ec.hom (Bicategory.whiskerLeftIso f' U)
  let s₃f := Bicategory.whiskerLeftIso ec.hom
    (Bicategory.whiskerLeftIso f (α_ ed.inv ed.hom q) ≪≫
      (α_ f ed.inv Q).symm)
  let s₃f' := Bicategory.whiskerLeftIso ec.hom
    (Bicategory.whiskerLeftIso f' (α_ ed.inv ed.hom q) ≪≫
      (α_ f' ed.inv Q).symm)
  let s₄f := (α_ ec.hom (f ≫ ed.inv) Q).symm
  let s₄f' := (α_ ec.hom (f' ≫ ed.inv) Q).symm
  -- Literal vertical maps between corresponding stage endpoints.
  let A₀ := ec.hom ◁ ((η ▷ g) ▷ ek.inv)
  let A₁ := ec.hom ◁ (η ▷ q)
  let A₂ := ec.hom ◁ (η ▷ P)
  let A₃ := ec.hom ◁ (η ▷ (ed.inv ≫ Q))
  let A₄ := ec.hom ◁ ((η ▷ ed.inv) ▷ Q)
  let A₅ := (ec.hom ◁ (η ▷ ed.inv)) ▷ Q
  -- Stage 1: associator naturality in the left factor.
  have h₁ : A₀ ≫ s₁f'.hom = s₁f.hom ≫ A₁ := by
    change (ec.hom ◁ ((η ▷ g) ▷ ek.inv)) ≫
        (ec.hom ◁ (α_ f' g ek.inv).hom) =
      (ec.hom ◁ (α_ f g ek.inv).hom) ≫
        (ec.hom ◁ (η ▷ (g ≫ ek.inv)))
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ Γ)
      (Bicategory.associator_naturality_left η g ek.inv)
  -- Stage 2: exchange past the fixed unitor/counit insertion word U.
  have hU :
      (η ▷ q) ≫ (f' ◁ U.hom) =
        (f ◁ U.hom) ≫ (η ▷ P) := by
    exact (Bicategory.whisker_exchange η U.hom).symm
  have h₂ : A₁ ≫ s₂f'.hom = s₂f.hom ≫ A₂ := by
    change (ec.hom ◁ (η ▷ q)) ≫
        (ec.hom ◁ (f' ◁ U.hom)) =
      (ec.hom ◁ (f ◁ U.hom)) ≫
        (ec.hom ◁ (η ▷ P))
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ Γ) hU
  -- Stage 3a: exchange past the fixed inner associator.
  have h₃aCore :
      (η ▷ P) ≫ (f' ◁ (α_ ed.inv ed.hom q).hom) =
        (f ◁ (α_ ed.inv ed.hom q).hom) ≫
          (η ▷ (ed.inv ≫ Q)) := by
    exact (Bicategory.whisker_exchange η (α_ ed.inv ed.hom q).hom).symm
  have h₃a :
      A₂ ≫ (ec.hom ◁ (f' ◁ (α_ ed.inv ed.hom q).hom)) =
        (ec.hom ◁ (f ◁ (α_ ed.inv ed.hom q).hom)) ≫ A₃ := by
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ Γ) h₃aCore
  -- Stage 3b: inverse associator naturality in the left factor.
  have h₃b :
      A₃ ≫ (ec.hom ◁ (α_ f' ed.inv Q).inv) =
        (ec.hom ◁ (α_ f ed.inv Q).inv) ≫ A₄ := by
    simpa only [A₃, A₄, Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ Γ)
      (Bicategory.associator_inv_naturality_left η ed.inv Q)
  have h₃ : A₂ ≫ s₃f'.hom = s₃f.hom ≫ A₄ := by
    change A₂ ≫
        (ec.hom ◁ ((f' ◁ (α_ ed.inv ed.hom q).hom) ≫
          (α_ f' ed.inv Q).inv)) =
      (ec.hom ◁ ((f ◁ (α_ ed.inv ed.hom q).hom) ≫
          (α_ f ed.inv Q).inv)) ≫ A₄
    rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
    rw [← Category.assoc, h₃a, Category.assoc, h₃b]
    simp only [Category.assoc]
  -- Stage 4: inverse associator naturality in the middle factor.
  have h₄ : A₄ ≫ s₄f'.hom = s₄f.hom ≫ A₅ := by
    exact Bicategory.associator_inv_naturality_middle
      ec.hom (η ▷ ed.inv) Q
  -- Paste the four literal stage squares, retaining the WComp grouping.
  change A₀ ≫
      (s₁f'.hom ≫ s₂f'.hom ≫ s₃f'.hom ≫ s₄f'.hom) =
    (s₁f.hom ≫ s₂f.hom ≫ s₃f.hom ≫ s₄f.hom) ≫ A₅
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

/-- Naturality of the chosen transport compositor in its right factor. -/
theorem homTransportMapCompIso_naturality_right (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) {g h : d ⟶ k} (η : g ⟶ h) :
    (homTransport hF c k).map (f ◁ η) ≫
        (homTransportMapCompIso hF f h).hom =
      (homTransportMapCompIso hF f g).hom ≫
        (homTransport hF c d).obj f ◁ (homTransport hF d k).map η := by
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  let ek := objObjPreimageEquivalence hF k
  let qg := g ≫ ek.inv
  let qh := h ≫ ek.inv
  let θ := η ▷ ek.inv
  -- The four frozen stages.
  let s₁g := Bicategory.whiskerLeftIso ec.hom (α_ f g ek.inv)
  let s₁h := Bicategory.whiskerLeftIso ec.hom (α_ f h ek.inv)
  let uₑ := (λ_ qg).symm ≪≫ Bicategory.whiskerRightIso ed.counit.symm qg
  let uₕ := (λ_ qh).symm ≪≫ Bicategory.whiskerRightIso ed.counit.symm qh
  let s₂g := Bicategory.whiskerLeftIso ec.hom (Bicategory.whiskerLeftIso f uₑ)
  let s₂h := Bicategory.whiskerLeftIso ec.hom (Bicategory.whiskerLeftIso f uₕ)
  let s₃g := Bicategory.whiskerLeftIso ec.hom
    (Bicategory.whiskerLeftIso f (α_ ed.inv ed.hom qg) ≪≫
      (α_ f ed.inv (ed.hom ≫ qg)).symm)
  let s₃h := Bicategory.whiskerLeftIso ec.hom
    (Bicategory.whiskerLeftIso f (α_ ed.inv ed.hom qh) ≪≫
      (α_ f ed.inv (ed.hom ≫ qh)).symm)
  let s₄g := (α_ ec.hom (f ≫ ed.inv) (ed.hom ≫ qg)).symm
  let s₄h := (α_ ec.hom (f ≫ ed.inv) (ed.hom ≫ qh)).symm
  -- Vertical maps between corresponding stage endpoints.
  let A₀ := ec.hom ◁ ((f ◁ η) ▷ ek.inv)
  let A₁ := ec.hom ◁ (f ◁ θ)
  let A₂ := ec.hom ◁ (f ◁ ((ed.inv ≫ ed.hom) ◁ θ))
  let A₃ := ec.hom ◁ (f ◁ (ed.inv ◁ (ed.hom ◁ θ)))
  let A₄ := ec.hom ◁ ((f ≫ ed.inv) ◁ (ed.hom ◁ θ))
  let A₅ := (ec.hom ≫ (f ≫ ed.inv)) ◁ (ed.hom ◁ θ)
  -- Stage 1.
  have h₁ : A₀ ≫ s₁h.hom = s₁g.hom ≫ A₁ := by
    change (ec.hom ◁ ((f ◁ η) ▷ ek.inv)) ≫
        (ec.hom ◁ (α_ f h ek.inv).hom) =
      (ec.hom ◁ (α_ f g ek.inv).hom) ≫
        (ec.hom ◁ (f ◁ (η ▷ ek.inv)))
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ Γ)
      (Bicategory.associator_naturality_middle f η ek.inv)
  -- Stage 2.
  have hInsert :
      θ ≫ ((λ_ qh).inv ≫ (ed.counit.inv ▷ qh)) =
        ((λ_ qg).inv ≫ (ed.counit.inv ▷ qg)) ≫
          ((ed.inv ≫ ed.hom) ◁ θ) := by
    calc
      _ = ((θ ≫ (λ_ qh).inv) ≫ (ed.counit.inv ▷ qh)) :=
        (Category.assoc _ _ _).symm
      _ = (((λ_ qg).inv ≫ (𝟙 d ◁ θ)) ≫
          (ed.counit.inv ▷ qh)) := by
        rw [Bicategory.leftUnitor_inv_naturality]
      _ = ((λ_ qg).inv ≫
          ((𝟙 d ◁ θ) ≫ (ed.counit.inv ▷ qh))) :=
        Category.assoc _ _ _
      _ = ((λ_ qg).inv ≫
          ((ed.counit.inv ▷ qg) ≫ ((ed.inv ≫ ed.hom) ◁ θ))) := by
        rw [Bicategory.whisker_exchange]
      _ = (((λ_ qg).inv ≫ (ed.counit.inv ▷ qg)) ≫
          ((ed.inv ≫ ed.hom) ◁ θ)) :=
        (Category.assoc _ _ _).symm
  have h₂ : A₁ ≫ s₂h.hom = s₂g.hom ≫ A₂ := by
    change (ec.hom ◁ (f ◁ θ)) ≫
        (ec.hom ◁ (f ◁
          ((λ_ qh).inv ≫ (ed.counit.inv ▷ qh)))) =
      (ec.hom ◁ (f ◁
          ((λ_ qg).inv ≫ (ed.counit.inv ▷ qg)))) ≫
        (ec.hom ◁ (f ◁ ((ed.inv ≫ ed.hom) ◁ θ)))
    simpa only [Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ (f ◁ Γ)) hInsert
  -- Stage 3.
  have h₃a :
      A₂ ≫ (ec.hom ◁ (f ◁ (α_ ed.inv ed.hom qh).hom)) =
        (ec.hom ◁ (f ◁ (α_ ed.inv ed.hom qg).hom)) ≫ A₃ := by
    simpa only [A₂, A₃, Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ (f ◁ Γ))
      (Bicategory.associator_naturality_right ed.inv ed.hom θ)
  have h₃b :
      A₃ ≫ (ec.hom ◁ (α_ f ed.inv (ed.hom ≫ qh)).inv) =
        (ec.hom ◁ (α_ f ed.inv (ed.hom ≫ qg)).inv) ≫ A₄ := by
    simpa only [A₃, A₄, Bicategory.whiskerLeft_comp] using congrArg
      (fun Γ => ec.hom ◁ Γ)
      (Bicategory.associator_inv_naturality_right f ed.inv (ed.hom ◁ θ))
  have h₃ : A₂ ≫ s₃h.hom = s₃g.hom ≫ A₄ := by
    change A₂ ≫
        (ec.hom ◁ ((f ◁ (α_ ed.inv ed.hom qh).hom) ≫
          (α_ f ed.inv (ed.hom ≫ qh)).inv)) =
      (ec.hom ◁ ((f ◁ (α_ ed.inv ed.hom qg).hom) ≫
          (α_ f ed.inv (ed.hom ≫ qg)).inv)) ≫ A₄
    rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
    rw [← Category.assoc, h₃a, Category.assoc, h₃b]
    simp only [Category.assoc]
  -- Stage 4 and final grouped paste.
  have h₄ : A₄ ≫ s₄h.hom = s₄g.hom ≫ A₅ := by
    exact Bicategory.associator_inv_naturality_right
      ec.hom (f ≫ ed.inv) (ed.hom ◁ θ)
  change A₀ ≫
      (s₁h.hom ≫ s₂h.hom ≫ s₃h.hom ≫ s₄h.hom) =
    (s₁g.hom ≫ s₂g.hom ≫ s₃g.hom ≫ s₄g.hom) ≫ A₅
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

/-- The right-associated transport comparisons satisfy the left-unit law
before lifting through local full faithfulness. -/
theorem homTransportMapIdIso_leftUnitor (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    (homTransport hF c d).map (λ_ f).hom =
      (homTransportMapCompIso hF (𝟙 c) f).hom ≫
        (homTransportMapIdIso hF c).hom ▷
          (homTransport hF c d).obj f ≫
        (λ_ ((homTransport hF c d).obj f)).hom := by
  let e := objObjPreimageEquivalence hF c
  have hTriangle :
      rightZigzag e.counit.inv e.unit.inv =
        (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
    have hNative :=
      Bicategory.Equivalence.right_triangle_hom e.symm
    change
      rightZigzag e.counit.inv e.unit.inv =
        (ρ_ e.hom).hom ≫ (λ_ e.hom).inv at hNative
    exact hNative
  simp only [homTransport_map, homTransport_obj,
    homTransportMapCompIso_hom, homTransportMapIdIso_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicat_normalize using hTriangle

/-- The chosen transport identity and compositor satisfy the right-unit law
before any oplax or pseudofunctor is assembled. -/
theorem homTransportMapIdIso_rightUnitor (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    (homTransport hF c d).map (ρ_ f).hom =
      (homTransportMapCompIso hF f (𝟙 d)).hom ≫
        (homTransport hF c d).obj f ◁
          (homTransportMapIdIso hF d).hom ≫
        (ρ_ ((homTransport hF c d).obj f)).hom := by
  let e := objObjPreimageEquivalence hF d
  have hTriangle :
      leftZigzag e.counit.inv e.unit.inv =
        (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
    have hNative :=
      Bicategory.Equivalence.left_triangle_hom e.symm
    change
      leftZigzag e.counit.inv e.unit.inv =
        (λ_ e.inv).hom ≫ (ρ_ e.inv).inv at hNative
    exact hNative
  simp only [homTransport_map, homTransport_obj,
    homTransportMapCompIso_hom, homTransportMapIdIso_hom,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicat_normalize using hTriangle

/-- The chosen transport compositor satisfies associativity before any
oplax or pseudofunctor is assembled. After the four defining stages of each
compositor are exposed, the only nonstructural cells are the inverse counits at
the two intermediate objects; their sole crossing is bicategorical exchange,
and the remaining paste is the native pentagon and associator naturality. -/
theorem homTransportMapCompIso_associator (hF : F.IsBiequivalence)
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (homTransport hF a d).map (α_ f g h).hom ≫
        (homTransportMapCompIso hF f (g ≫ h)).hom ≫
        (homTransport hF a b).obj f ◁
          (homTransportMapCompIso hF g h).hom =
      (homTransportMapCompIso hF (f ≫ g) h).hom ≫
        (homTransportMapCompIso hF f g).hom ▷
          (homTransport hF c d).obj h ≫
        (α_ ((homTransport hF a b).obj f)
          ((homTransport hF b c).obj g)
          ((homTransport hF c d).obj h)).hom := by
  let eb := objObjPreimageEquivalence hF b
  let ec := objObjPreimageEquivalence hF c
  let ed := objObjPreimageEquivalence hF d
  let q := h ≫ ed.inv
  let θ : g ≫ (𝟙 c ≫ q) ⟶
      g ≫ ((ec.inv ≫ ec.hom) ≫ q) :=
    g ◁ (ec.counit.inv ▷ q)
  have hExchange :
      (𝟙 b ◁ θ) ≫
          (eb.counit.inv ▷
            (g ≫ ((ec.inv ≫ ec.hom) ≫ q))) =
        (eb.counit.inv ▷ (g ≫ (𝟙 c ≫ q))) ≫
          ((eb.inv ≫ eb.hom) ◁ θ) :=
    Bicategory.whisker_exchange eb.counit.inv θ
  dsimp only [θ, q, eb, ec, ed] at hExchange
  simp only [homTransport_map, homTransport_obj,
    homTransportMapCompIso_hom, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicat_rewrite using hExchange
  bicategory

end CategoryTheory.Pseudofunctor.IsBiequivalence
