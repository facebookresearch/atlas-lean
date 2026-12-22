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

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-!
# Dressed equality of 2-cells and 1-cells in a bicategory

General bicategorical infrastructure for iso-dressed squares of 2-cells and
equivalence-dressed squares of 1-cells, supporting tricategory composition
coherence. The 2-cell notion is a transparent adapter over Mathlib's
`CategoryTheory.CommSq`. No tricategory content appears in any signature.

* `Bicategory.IsoDressedEq₂` — iso-dressed square of 2-cells, with 14 laws
  (`of_eq`, `to_eq`, `refl`, `refl_iff_eq`, `symm`, `trans`, `vcomp`,
  `bicategoricalComp`, `hcomp`, `of_iso`, `whiskerRight`, `whiskerLeft`,
  `cancelR`, `cancelL`).
* `Bicategory.EquivDressedEq₁` — equivalence-dressed square of 1-cells, with
  the `rfl` embedding `of_homs_mid` only. One-cell composition holds merely
  up to the associator, so strict transfer lemmas live at `IsoDressedEq₂`
  (`vcomp`).
-/

@[expose] public section

-- Top-level opens: the inner `open scoped CategoryTheory` raises an
-- `ambiguousOpen` linter warning, and unqualified `Iso`/`Category` fail to
-- resolve without the top-level open.
open CategoryTheory
open scoped CategoryTheory

namespace CategoryTheory.Bicategory

open scoped Bicategory

section DressedEq

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Iso-dressed square of 2-cells: the standard commuting square in the
hom-category whose horizontal sides are the 1-cell isomorphisms `s`, `t`.
Equivalently, `s.hom ≫ θ = η ≫ t.hom`. -/
abbrev IsoDressedEq₂ {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y}
    (s : s₁ ≅ s₂) (t : t₁ ≅ t₂) (η : s₁ ⟶ t₁) (θ : s₂ ⟶ t₂) : Prop :=
  CommSq s.hom η θ t.hom

theorem IsoDressedEq₂.of_eq {x y : B} {s₁ t₁ : x ⟶ y}
    {η θ : s₁ ⟶ t₁} (h : η = θ) :
    IsoDressedEq₂ (Iso.refl s₁) (Iso.refl t₁) η θ :=
  ⟨by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, h]⟩

theorem IsoDressedEq₂.to_eq {x y : B} {s₁ t₁ : x ⟶ y}
    {η θ : s₁ ⟶ t₁}
    (h : IsoDressedEq₂ (Iso.refl s₁) (Iso.refl t₁) η θ) : η = θ := by
  simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using h.w.symm

theorem IsoDressedEq₂.refl {x y : B} {s₁ t₁ : x ⟶ y} (η : s₁ ⟶ t₁) :
    IsoDressedEq₂ (Iso.refl s₁) (Iso.refl t₁) η η :=
  IsoDressedEq₂.of_eq rfl

/-- Dressed squares with refl sides are exactly homogeneous equality, so the
dressed notion conservatively extends `Eq`. -/
theorem IsoDressedEq₂.refl_iff_eq {x y : B} {s₁ t₁ : x ⟶ y}
    {η θ : s₁ ⟶ t₁} :
    IsoDressedEq₂ (Iso.refl s₁) (Iso.refl t₁) η θ ↔ η = θ :=
  ⟨IsoDressedEq₂.to_eq, IsoDressedEq₂.of_eq⟩

theorem IsoDressedEq₂.symm {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y}
    {s : s₁ ≅ s₂} {t : t₁ ≅ t₂} {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂}
    (d : IsoDressedEq₂ s t η θ) :
    IsoDressedEq₂ s.symm t.symm θ η :=
  CommSq.horiz_inv d

theorem IsoDressedEq₂.trans {x y : B} {s₁ t₁ s₂ t₂ s₃ t₃ : x ⟶ y}
    {s : s₁ ≅ s₂} {t : t₁ ≅ t₂} {s' : s₂ ≅ s₃} {t' : t₂ ≅ t₃}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} {κ : s₃ ⟶ t₃}
    (d1 : IsoDressedEq₂ s t η θ)
    (d2 : IsoDressedEq₂ s' t' θ κ) :
    IsoDressedEq₂ (s ≪≫ s') (t ≪≫ t') η κ :=
  CommSq.horiz_comp d1 d2

/-- Vertical pasting of stacked dressed squares sharing the middle side iso:
the transfer workhorse (no endpoint equalities needed). -/
theorem IsoDressedEq₂.vcomp {x y : B} {s₁ t₁ m₁ m₂ s₂ t₂ : x ⟶ y}
    {s : s₁ ≅ s₂} {m : m₁ ≅ m₂} {t : t₁ ≅ t₂}
    {η₁ : s₁ ⟶ m₁} {θ₁ : s₂ ⟶ m₂} {η₂ : m₁ ⟶ t₁} {θ₂ : m₂ ⟶ t₂}
    (d1 : IsoDressedEq₂ s m η₁ θ₁)
    (d2 : IsoDressedEq₂ m t η₂ θ₂) :
    IsoDressedEq₂ s t (η₁ ≫ η₂) (θ₁ ≫ θ₂) :=
  CommSq.vert_comp d1 d2

/-- General 2-block dressed pasting over `bicategoricalComp`: two outer
dressed squares plus one middle dressed square over the two comparison maps
paste (vertically, twice) to a dressed square over the two `⊗≫`-composites.
Proof: `dη.vcomp (dm.vcomp dθ)`; `bicategoricalComp`
(`η ≫ ⊗𝟙.hom ≫ θ`, right-nested) is met by defeq. -/
theorem IsoDressedEq₂.bicategoricalComp {A B : B}
    {f f' g g' h h' i i' : A ⟶ B}
    [BicategoricalCoherence g h] [BicategoricalCoherence g' h']
    {s : f ≅ f'} {t : g ≅ g'} {u : h ≅ h'} {v : i ≅ i'}
    {η : f ⟶ g} {η' : f' ⟶ g'} {θ : h ⟶ i} {θ' : h' ⟶ i'}
    (dη : IsoDressedEq₂ s t η η')
    (dm : IsoDressedEq₂ t u (bicategoricalIso g h).hom
      (bicategoricalIso g' h').hom)
    (dθ : IsoDressedEq₂ u v θ θ') :
    IsoDressedEq₂ s v (η ⊗≫ θ) (η' ⊗≫ θ') := by
  exact dη.vcomp (dm.vcomp dθ)

/-- Horizontal (two-factor) pasting of adjacent dressed squares: sides paste
by `twoFactorComparisonIso`, top/bottom by `twoFactorComparisonHom`. The
middle junction 1-cells are related by the comparison sides themselves, so
this covers the non-refl-side case `vcomp` cannot serve (no endpoint
equalities needed). -/
theorem IsoDressedEq₂.hcomp {o₀ o₂ o₄ : B}
    {A₁ A₂ C₁ C₂ : o₀ ⟶ o₂} {B₁ B₂ D₁ D₂ : o₂ ⟶ o₄}
    {sA : A₁ ≅ A₂} {tA : C₁ ≅ C₂} {sB : B₁ ≅ B₂} {tB : D₁ ≅ D₂}
    {ηA : A₁ ⟶ C₁} {θA : A₂ ⟶ C₂} {ηB : B₁ ⟶ D₁} {θB : B₂ ⟶ D₂}
    (dA : IsoDressedEq₂ sA tA ηA θA)
    (dB : IsoDressedEq₂ sB tB ηB θB) :
    IsoDressedEq₂ (twoFactorComparisonIso sA sB) (twoFactorComparisonIso tA tB)
      (twoFactorComparisonHom ηA ηB) (twoFactorComparisonHom θA θB) := by
  constructor
  simp only [twoFactorComparisonIso, twoFactorComparisonHom,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc ((sA.hom ▷ B₁) ≫ (A₂ ◁ sB.hom)) ≫ ((θA ▷ B₂) ≫ (C₂ ◁ θB))
      = (sA.hom ▷ B₁) ≫ (((A₂ ◁ sB.hom) ≫ (θA ▷ B₂)) ≫ (C₂ ◁ θB)) := by
        simp only [Category.assoc]
    _ = (sA.hom ▷ B₁) ≫ (((θA ▷ B₁) ≫ (C₂ ◁ sB.hom)) ≫ (C₂ ◁ θB)) := by
        rw [Bicategory.whisker_exchange]
    _ = ((sA.hom ▷ B₁) ≫ (θA ▷ B₁)) ≫ ((C₂ ◁ sB.hom) ≫ (C₂ ◁ θB)) := by
        simp only [Category.assoc]
    _ = ((ηA ≫ tA.hom) ▷ B₁) ≫ (C₂ ◁ (ηB ≫ tB.hom)) := by
        rw [← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp,
          dA.w, dB.w]
    _ = ((ηA ▷ B₁) ≫ (tA.hom ▷ B₁)) ≫ ((C₂ ◁ ηB) ≫ (C₂ ◁ tB.hom)) := by
        rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    _ = (ηA ▷ B₁) ≫ (((tA.hom ▷ B₁) ≫ (C₂ ◁ ηB)) ≫ (C₂ ◁ tB.hom)) := by
        simp only [Category.assoc]
    _ = (ηA ▷ B₁) ≫ (((C₁ ◁ ηB) ≫ (tA.hom ▷ D₁)) ≫ (C₂ ◁ tB.hom)) := by
        rw [← Bicategory.whisker_exchange]
    _ = ((ηA ▷ B₁) ≫ (C₁ ◁ ηB)) ≫ ((tA.hom ▷ D₁) ≫ (C₂ ◁ tB.hom)) := by
        simp only [Category.assoc]

/-- Every 2-cell iso is dressed content (source-side embedding): the entry
point used by all tricategory consumers (`mapComp`, `chiNatWhiskerRight`,
`mapId₂`, `mapSquare`). -/
theorem IsoDressedEq₂.of_iso {x y : B} {A B₁ : x ⟶ y} (α : A ≅ B₁) :
    IsoDressedEq₂ α (Iso.refl B₁) α.hom (𝟙 B₁) :=
  ⟨by simp only [Iso.refl_hom, Category.comp_id]⟩

theorem IsoDressedEq₂.whiskerRight {x y z : B}
    {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (k : y ⟶ z)
    (d : IsoDressedEq₂ s t η θ) :
    IsoDressedEq₂ (whiskerRightIso s k) (whiskerRightIso t k)
      (whiskerRight η k) (whiskerRight θ k) := by
  constructor
  rw [whiskerRightIso_hom, whiskerRightIso_hom, ← comp_whiskerRight,
    ← comp_whiskerRight, d.w]

theorem IsoDressedEq₂.whiskerLeft {w x y : B}
    {s₁ t₁ s₂ t₂ : x ⟶ y} {s : s₁ ≅ s₂} {t : t₁ ≅ t₂}
    {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂} (j : w ⟶ x)
    (d : IsoDressedEq₂ s t η θ) :
    IsoDressedEq₂ (whiskerLeftIso j s) (whiskerLeftIso j t)
      (whiskerLeft j η) (whiskerLeft j θ) := by
  constructor
  rw [whiskerLeftIso_hom, whiskerLeftIso_hom, ← whiskerLeft_comp,
    ← whiskerLeft_comp, d.w]

theorem IsoDressedEq₂.cancelR {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y}
    {s : s₁ ≅ s₂} {t : t₁ ≅ t₂} {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂}
    (d : IsoDressedEq₂ s t η θ) : (s.hom ≫ θ) ≫ t.inv = η := by
  calc (s.hom ≫ θ) ≫ t.inv = (η ≫ t.hom) ≫ t.inv := by rw [d.w]
    _ = η ≫ (t.hom ≫ t.inv) := by rw [Category.assoc]
    _ = η ≫ 𝟙 _ := by rw [Iso.hom_inv_id]
    _ = η := by rw [Category.comp_id]

theorem IsoDressedEq₂.cancelL {x y : B} {s₁ t₁ s₂ t₂ : x ⟶ y}
    {s : s₁ ≅ s₂} {t : t₁ ≅ t₂} {η : s₁ ⟶ t₁} {θ : s₂ ⟶ t₂}
    (d : IsoDressedEq₂ s t η θ) : θ = s.inv ≫ η ≫ t.hom := by
  calc θ = (𝟙 _) ≫ θ := (Category.id_comp _).symm
    _ = (s.inv ≫ s.hom) ≫ θ := by rw [Iso.inv_hom_id]
    _ = s.inv ≫ (s.hom ≫ θ) := by rw [Category.assoc]
    _ = s.inv ≫ (η ≫ t.hom) := by rw [d.w]
    _ = s.inv ≫ η ≫ t.hom := by rw [← Category.assoc]

/-- Equivalence-dressed square of 1-cells. Sides are `Bicategory.Equivalence`
data (never `≌`-notation-dependent): ordinary trihom APIs supply `chiEquiv`
equivalences — never 1-cell isos — so this is the sharpest statable 1-cell
notion. Only the `rfl` V-embedding is claimed: 1-cell composition holds
merely up to the associator, so strict transfer lemmas live at D₂
(`IsoDressedEq₂.vcomp`). -/
def EquivDressedEq₁ {a b a' b' : B} (sa : Bicategory.Equivalence a a')
    (tb : Bicategory.Equivalence b b') (f : a ⟶ b) (g : a' ⟶ b') : Prop :=
  sa.hom ≫ g = f ≫ tb.hom

theorem EquivDressedEq₁.of_homs_mid {a m b : B}
    (sa : Bicategory.Equivalence a m) (tb : Bicategory.Equivalence m b) :
    EquivDressedEq₁ sa tb sa.hom tb.hom :=
  rfl

end DressedEq

end CategoryTheory.Bicategory
