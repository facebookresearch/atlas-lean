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

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
public import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized

/-!
# Proved rectangular and naturality pasting lemmas

Generic square pasting for pseudofunctors and their strong transformations.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor
open scoped CategoryTheory.Bicategory

universe uA uB uC vA vB vC wA wB wC

namespace TrimodificationSquares

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- Composition of the two original invertible squares, with every
pseudofunctor compositor and associator kept in its prescribed position. -/
def paste (R : A ⥤ᵖ B) (L : C ⥤ᵖ B)
    {a₀ a₁ a₂ : A} {c₀ c₁ c₂ : C}
    {mA : a₀ ⟶ a₁} {nA : a₁ ⟶ a₂}
    {mC : c₀ ⟶ c₁} {nC : c₁ ⟶ c₂}
    {θ : L.obj c₀ ⟶ R.obj a₀} {φ : L.obj c₁ ⟶ R.obj a₁}
    {ψ : L.obj c₂ ⟶ R.obj a₂}
    (m : θ ≫ R.map mA ≅ L.map mC ≫ φ)
    (n : φ ≫ R.map nA ≅ L.map nC ≫ ψ) :
    θ ≫ R.map (mA ≫ nA) ≅ L.map (mC ≫ nC) ≫ ψ :=
  (θ ◁ᵢ R.mapComp mA nA) ≪≫
    (α_ θ (R.map mA) (R.map nA)).symm ≪≫
    (m ▷ᵢ R.map nA) ≪≫ α_ (L.map mC) φ (R.map nA) ≪≫
    (L.map mC ◁ᵢ n) ≪≫
    (α_ (L.map mC) (L.map nC) ψ).symm ≪≫
    (L.mapComp mC nC).symm ▷ᵢ ψ

/-- The mapped horizontal composite square, derived directly from the two
whiskering laws of a pseudofunctor. -/
theorem mapped_horizontal (K : A ⥤ᵖ B)
    {a₀ a₁ a₂ : A} {f f' : a₀ ⟶ a₁} {g g' : a₁ ⟶ a₂}
    (σ : f ⟶ f') (τ : g ⟶ g') :
    K.map₂ (σ ▷ g ≫ f' ◁ τ) ≫ (K.mapComp f' g').hom =
      (K.mapComp f g).hom ≫
        ((K.map₂ σ ▷ K.map g) ≫ (K.map f' ◁ K.map₂ τ)) := by
  rw [K.map₂_comp, K.map₂_whisker_right, K.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Naturality of the actual seven-region square pasting. The assumptions
are exactly the two original component squares of the input perturbations. -/
theorem paste_naturality (R : A ⥤ᵖ B) (L : C ⥤ᵖ B)
    {a₀ a₁ a₂ : A} {c₀ c₁ c₂ : C}
    {mA mA' : a₀ ⟶ a₁} {nA nA' : a₁ ⟶ a₂}
    {mC mC' : c₀ ⟶ c₁} {nC nC' : c₁ ⟶ c₂}
    {θ : L.obj c₀ ⟶ R.obj a₀} {φ : L.obj c₁ ⟶ R.obj a₁}
    {ψ : L.obj c₂ ⟶ R.obj a₂}
    (m : θ ≫ R.map mA ≅ L.map mC ≫ φ)
    (m' : θ ≫ R.map mA' ≅ L.map mC' ≫ φ)
    (n : φ ≫ R.map nA ≅ L.map nC ≫ ψ)
    (n' : φ ≫ R.map nA' ≅ L.map nC' ≫ ψ)
    (σA : mA ⟶ mA') (σC : mC ⟶ mC')
    (τA : nA ⟶ nA') (τC : nC ⟶ nC')
    (hσ : (θ ◁ R.map₂ σA) ≫ m'.hom =
      m.hom ≫ ((L.map₂ σC) ▷ φ))
    (hτ : (φ ◁ R.map₂ τA) ≫ n'.hom =
      n.hom ≫ ((L.map₂ τC) ▷ ψ)) :
    (θ ◁ R.map₂ (σA ▷ nA ≫ mA' ◁ τA)) ≫ (paste R L m' n').hom =
      (paste R L m n).hom ≫
        ((L.map₂ (σC ▷ nC ≫ mC' ◁ τC)) ▷ ψ) := by
  have hR := congrArg (fun δ => θ ◁ δ) (mapped_horizontal R σA τA)
  have hNcap : n.inv ≫ (φ ◁ R.map₂ τA) ≫ n'.hom = L.map₂ τC ▷ ψ := by
    have h := congrArg (fun δ => n.inv ≫ δ) hτ
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  have hNcapLeft := congrArg (fun δ => L.map mC' ◁ δ) hNcap
  simp only [Bicategory.whiskerLeft_comp] at hNcapLeft
  have hMcap :
      (m'.inv ▷ R.map nA) ≫ ((θ ≫ R.map mA') ◁ R.map₂ τA) ≫
          (m'.hom ▷ R.map nA') =
        (L.map mC' ≫ φ) ◁ R.map₂ τA := by
    have h := congrArg (fun δ => δ ≫ (m'.hom ▷ R.map nA'))
      (Bicategory.whisker_exchange m'.inv (R.map₂ τA)).symm
    simpa only [Category.assoc, ← Bicategory.comp_whiskerRight,
      Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.comp_id] using h
  have hσR := congrArg (fun δ => δ ▷ R.map nA) hσ
  have hτL := congrArg (fun δ => L.map mC' ◁ δ) hτ
  unfold paste
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  bicat_rewrite using hR
  bicat_rewrite using hσR
  bicat_rewrite using hτL
  rw [hNcapLeft]
  bicat_rewrite using hMcap
  bicat_rewrite using hτL
  push_map2
  interchange_normalized

end TrimodificationSquares
end CategoryTheory

namespace CategoryTheory

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans CategoryTheory.Bicategory

universe uA uB vA vB wA wB

namespace TrimodificationSquares

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- The same seven-region composition with independently specified left and
right comparison isos. This preserves the nonliteral paired-identity slot. -/
def rectangle {x₀ x₁ x₂ y₀ y₁ y₂ : B}
    {rM : y₀ ⟶ y₁} {rN : y₁ ⟶ y₂} {rC : y₀ ⟶ y₂}
    {lM : x₀ ⟶ x₁} {lN : x₁ ⟶ x₂} {lC : x₀ ⟶ x₂}
    {θ : x₀ ⟶ y₀} {φ : x₁ ⟶ y₁} {ψ : x₂ ⟶ y₂}
    (eR : rC ≅ rM ≫ rN) (eL : lC ≅ lM ≫ lN)
    (m : θ ≫ rM ≅ lM ≫ φ) (n : φ ≫ rN ≅ lN ≫ ψ) :
    θ ≫ rC ≅ lC ≫ ψ :=
  (θ ◁ᵢ eR) ≪≫ (α_ θ rM rN).symm ≪≫ (m ▷ᵢ rN) ≪≫
    α_ lM φ rN ≪≫ (lM ◁ᵢ n) ≪≫ (α_ lM lN ψ).symm ≪≫
    eL.symm ▷ᵢ ψ

/-- Paste two genuine compatible corner squares. The two assumptions are
exactly the original full input compatibility equations. -/
theorem rectangle_naturality {x₀ x₁ x₂ y₀ y₁ y₂ : B}
    {rM : y₀ ⟶ y₁} {rN : y₁ ⟶ y₂} {rC : y₀ ⟶ y₂}
    {lM : x₀ ⟶ x₁} {lN : x₁ ⟶ x₂} {lC : x₀ ⟶ x₂}
    {θ θ' : x₀ ⟶ y₀} {φ φ' : x₁ ⟶ y₁} {ψ ψ' : x₂ ⟶ y₂}
    (eR : rC ≅ rM ≫ rN) (eL : lC ≅ lM ≫ lN)
    (m : θ ≫ rM ≅ lM ≫ φ) (m' : θ' ≫ rM ≅ lM ≫ φ')
    (n : φ ≫ rN ≅ lN ≫ ψ) (n' : φ' ≫ rN ≅ lN ≫ ψ')
    (η : θ ⟶ θ') (μ : φ ⟶ φ') (ν : ψ ⟶ ψ')
    (hm : (η ▷ rM) ≫ m'.hom = m.hom ≫ (lM ◁ μ))
    (hn : (μ ▷ rN) ≫ n'.hom = n.hom ≫ (lN ◁ ν)) :
    (η ▷ rC) ≫ (rectangle eR eL m' n').hom =
      (rectangle eR eL m n).hom ≫ (lC ◁ ν) := by
  have hR := Bicategory.whisker_exchange η eR.hom
  have hL := Bicategory.whisker_exchange eL.inv ν
  have hmR := congrArg (fun δ => δ ▷ rN) hm
  have hnL := congrArg (fun δ => lM ◁ δ) hn
  unfold rectangle
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  bicat_rewrite using hR.symm
  bicat_rewrite using hmR
  bicat_rewrite using hnL
  bicat_rewrite using hL
  bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]

/-- Transport the actual strong-transformation composition pasting along a
specified source-cell comparison; no new naturality law is assumed. -/
def transportedCompNaturality {P Q : A ⥤ᵖ B} (η : P ⟶ Q)
    {x y z : A} (u : x ⟶ y) (v : y ⟶ z) {k : x ⟶ z}
    (e : u ≫ v ≅ k) : P.map k ≫ η.app z ≅ η.app x ≫ Q.map k :=
  (P.map₂Iso e.symm ▷ᵢ η.app z) ≪≫
    (P.mapComp u v ▷ᵢ η.app z) ≪≫
    α_ (P.map u) (P.map v) (η.app z) ≪≫
    (P.map u ◁ᵢ η.naturality v) ≪≫
    (α_ (P.map u) (η.app y) (Q.map v)).symm ≪≫
    (η.naturality u ▷ᵢ Q.map v) ≪≫
    α_ (η.app x) (Q.map u) (Q.map v) ≪≫
    (η.app x ◁ᵢ (Q.mapComp u v).symm) ≪≫
    (η.app x ◁ᵢ Q.map₂Iso e)

/-- This is the original naturality component, by the two existing Mathlib
iso forms of naturality and composition. -/
theorem transportedCompNaturality_eq {P Q : A ⥤ᵖ B} (η : P ⟶ Q)
    {x y z : A} (u : x ⟶ y) (v : y ⟶ z) {k : x ⟶ z}
    (e : u ≫ v ≅ k) : η.naturality k = transportedCompNaturality η u v e := by
  rw [Pseudofunctor.StrongTrans.naturality_naturality_iso η e,
    Pseudofunctor.StrongTrans.naturality_comp_iso η u v]
  apply Iso.ext
  simp only [transportedCompNaturality, Iso.trans_hom, Category.assoc]

end TrimodificationSquares
end CategoryTheory
