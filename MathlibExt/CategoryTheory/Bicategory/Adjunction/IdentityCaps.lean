/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-! Conjugation at a specified identity comparison retains the chosen adjunction counits. -/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

variable {E : Type u} [Bicategory.{w, v} E]

noncomputable section

/-- The counit corridor retains the two independently specified identity comparisons. -/
def counitOfIdentityCaps {x : E} {l r : x ⟶ x}
    (c : l ≅ 𝟙 x) (d : r ≅ 𝟙 x) : r ≫ l ≅ 𝟙 x :=
  whiskerLeftIso r c ≪≫ whiskerRightIso d (𝟙 x) ≪≫ ρ_ (𝟙 x)

/-- The counit corridor when the same one-cell comparison is selected twice. -/
def counitOfIdentityCap {x : E} {p : x ⟶ x} (c : p ≅ 𝟙 x) : p ≫ p ≅ 𝟙 x :=
  counitOfIdentityCaps c c

/-- The complete identity comparison of a composite keeps both specified caps. -/
def compIdentityCap {x : E} {p q : x ⟶ x} (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    p ≫ q ≅ 𝟙 x :=
  whiskerRightIso c q ≪≫ λ_ q ≪≫ d

/-- The two original cap orders agree through the actual interchange and unitor laws. -/
theorem compIdentityCap_eq_other {x : E} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    compIdentityCap c d = whiskerLeftIso p d ≪≫ ρ_ p ≪≫ c := by
  apply Iso.ext
  dsimp only [compIdentityCap]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← leftUnitor_naturality d.hom, ← whisker_exchange_assoc c.hom d.hom, unitors_equal]
  rw [rightUnitor_naturality c.hom]

/-- The composite adjunction retains its actual counit and all four independent identity caps. -/
theorem comp_counit_of_identityCaps {x : E} {l₁ r₁ l₂ r₂ : x ⟶ x}
    (J : l₁ ⊣ r₁) (K : l₂ ⊣ r₂)
    (c : l₁ ≅ 𝟙 x) (d : r₁ ≅ 𝟙 x) (e : l₂ ≅ 𝟙 x) (f : r₂ ≅ 𝟙 x)
    (hJ : J.counit = (counitOfIdentityCaps c d).hom)
    (hK : K.counit = (counitOfIdentityCaps e f).hom) :
    (J.comp K).counit =
      (counitOfIdentityCaps (compIdentityCap c e)
        (whiskerLeftIso r₂ d ≪≫ ρ_ r₂ ≪≫ f)).hom := by
  change Adjunction.compCounit J K = _
  rw [Adjunction.compCounit_eq_explicit, hJ, hK]
  calc
    _ = (α_ r₂ r₁ (l₁ ≫ l₂)).hom ≫ r₂ ◁ (α_ r₁ l₁ l₂).inv ≫
        r₂ ◁ ((r₁ ◁ c.hom) ▷ l₂) ≫ r₂ ◁ ((ρ_ r₁).hom ▷ l₂) ≫
        r₂ ◁ (compIdentityCap d e).hom ≫ (ρ_ r₂).hom ≫ f.hom := by
      dsimp only [counitOfIdentityCaps, compIdentityCap]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = _ := by
      rw [compIdentityCap_eq_other]
      dsimp only [counitOfIdentityCaps, compIdentityCap]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory

/-- The complete conjugate to the identity keeps the selected right-adjoint comparison. -/
theorem conjugateIsoEquiv_id_of_identityCaps {x : E} {l r : x ⟶ x}
    (J : l ⊣ r) (c : l ≅ 𝟙 x) (d : r ≅ 𝟙 x)
    (hJ : J.counit = (counitOfIdentityCaps c d).hom) :
    conjugateIsoEquiv J (Adjunction.id x) c.symm = d := by
  apply Iso.ext
  change conjugateEquiv J (Adjunction.id x) c.inv = d.hom
  rw [conjugateEquiv_adjunction_id, hJ]
  dsimp only [counitOfIdentityCaps]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rw [← rightUnitor_inv_naturality_assoc]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- The conjugate of the inverse identity comparison is the same original comparison. -/
theorem conjugateIsoEquiv_id_of_counitCap {x : E} {p : x ⟶ x}
    (J : p ⊣ p) (c : p ≅ 𝟙 x) (hJ : J.counit = (counitOfIdentityCap c).hom) :
    conjugateIsoEquiv J (Adjunction.id x) c.symm = c :=
  conjugateIsoEquiv_id_of_identityCaps J c c hJ

/-- Conjugation retains independent left and right comparisons and both original counits. -/
theorem conjugateIsoEquiv_of_identityCaps {x : E} {l₁ r₁ l₂ r₂ : x ⟶ x}
    (J : l₁ ⊣ r₁) (K : l₂ ⊣ r₂)
    (c : l₁ ≅ 𝟙 x) (d : r₁ ≅ 𝟙 x) (e : l₂ ≅ 𝟙 x) (f : r₂ ≅ 𝟙 x)
    (hJ : J.counit = (counitOfIdentityCaps c d).hom)
    (hK : K.counit = (counitOfIdentityCaps e f).hom) :
    conjugateIsoEquiv J K (e ≪≫ c.symm) = d ≪≫ f.symm := by
  apply Iso.ext
  change conjugateEquiv J K (e.hom ≫ c.inv) = d.hom ≫ f.inv
  have hLeft : conjugateEquiv J (Adjunction.id x) c.inv = d.hom :=
    congrArg Iso.hom (conjugateIsoEquiv_id_of_identityCaps J c d hJ)
  have hRight : conjugateEquiv (Adjunction.id x) K e.hom = f.inv :=
    congrArg Iso.inv (conjugateIsoEquiv_id_of_identityCaps K e f hK)
  have hComp := conjugateEquiv_comp J (Adjunction.id x) K c.inv e.hom
  exact hComp.symm.trans
    (congrArg₂ (fun (u : r₁ ⟶ 𝟙 x) (v : 𝟙 x ⟶ r₂) => u ≫ v) hLeft hRight)

/-- Composition of the two cap conjugates computes the entire original conjugate Iso. -/
theorem conjugateIsoEquiv_of_counitCaps {x : E} {p q : x ⟶ x}
    (J : p ⊣ p) (K : q ⊣ q) (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x)
    (hJ : J.counit = (counitOfIdentityCap c).hom)
    (hK : K.counit = (counitOfIdentityCap d).hom) :
    conjugateIsoEquiv J K (d ≪≫ c.symm) = c ≪≫ d.symm :=
  conjugateIsoEquiv_of_identityCaps J K c c d d hJ hK

/-- All four adjoint boundaries may be transported independently in the full cap calculation. -/
theorem conjugateIsoEquiv_heq_of_identityCaps {x : E}
    {l₁ r₁ l₂ r₂ l₁' r₁' l₂' r₂' : x ⟶ x}
    (J : l₁ ⊣ r₁) (K : l₂ ⊣ r₂)
    (c : l₁' ≅ 𝟙 x) (d : r₁' ≅ 𝟙 x) (e : l₂' ≅ 𝟙 x) (f : r₂' ≅ 𝟙 x)
    (hl₁ : l₁ = l₁') (hr₁ : r₁ = r₁') (hl₂ : l₂ = l₂') (hr₂ : r₂ = r₂')
    (hJ : HEq J.counit (counitOfIdentityCaps c d).hom)
    (hK : HEq K.counit (counitOfIdentityCaps e f).hom)
    (N : l₂ ≅ l₁) (hN : HEq N (e ≪≫ c.symm)) :
    HEq (conjugateIsoEquiv J K N) (d ≪≫ f.symm) := by
  cases hl₁
  cases hr₁
  cases hl₂
  cases hr₂
  have hNEq : N = e ≪≫ c.symm := eq_of_heq hN
  rw [hNEq]
  exact heq_of_eq
    (conjugateIsoEquiv_of_identityCaps J K c d e f (eq_of_heq hJ) (eq_of_heq hK))

/-- The full cap computation survives the exact changes of all four adjoint one-cells. -/
theorem conjugateIsoEquiv_heq_of_counitCaps {x : E}
    {l₁ r₁ l₂ r₂ p q : x ⟶ x} (J : l₁ ⊣ r₁) (K : l₂ ⊣ r₂)
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x)
    (hl₁ : l₁ = p) (hr₁ : r₁ = p) (hl₂ : l₂ = q) (hr₂ : r₂ = q)
    (hJ : HEq J.counit (counitOfIdentityCap c).hom)
    (hK : HEq K.counit (counitOfIdentityCap d).hom)
    (N : l₂ ≅ l₁) (hN : HEq N (d ≪≫ c.symm)) :
    HEq (conjugateIsoEquiv J K N) (c ≪≫ d.symm) := by
  cases hl₁
  cases hr₁
  cases hl₂
  cases hr₂
  have hNEq : N = d ≪≫ c.symm := eq_of_heq hN
  rw [hNEq]
  exact heq_of_eq (conjugateIsoEquiv_of_counitCaps J K c d (eq_of_heq hJ) (eq_of_heq hK))

end
end CategoryTheory.Bicategory
