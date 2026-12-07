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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-!
# Horizontal composition of mates

This module packages the horizontal pasting of adjoint squares as an isomorphism
`hcompIso` whose `hom` is `leftAdjointSquare.hcomp` and whose `inv` is
`rightAdjointSquare.hcomp`. It also provides the generic heterogeneous-equality
transport lemmas, the perpendicular mate composition, and the conjugation
lemmas needed by the duality bridge.

`leftAdjointSquare_hcomp_heq_iso` is a wrapper around the more general
`leftAdjointSquare_hcomp_heq` applied to hom components, and
`conj_mate_modification_id` is a specialization of `conj_mate_modification`
using reflexive equalities for already-equal target cells.

All declarations are genuinely generic to bicategories and adjunctions; no
`Op`, tricategory, or unit-specific material appears here.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory Category Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-! ## `hcompIso` -/

section HComp

variable {a b c d e f : B}
variable {g : b ⟶ e} {h : a ⟶ d} {k : c ⟶ f}
variable {r₁ : a ⟶ b} {r₂ : d ⟶ e} {r₃ : c ⟶ a} {r₄ : f ⟶ d}

/-- The iso version of the horizontal pasting of adjoint squares, oriented so that its
`inv` is `rightAdjointSquare.hcomp` of the two `inv`s — the form `mateEquiv_hcomp`
produces — and its `hom` is `leftAdjointSquare.hcomp` of the two `hom`s in the
opposite order. -/
def hcompIso (α : h ≫ r₂ ≅ r₁ ≫ g) (β : k ≫ r₄ ≅ r₃ ≫ h) :
    k ≫ (r₄ ≫ r₂) ≅ (r₃ ≫ r₁) ≫ g :=
  (α_ k r₄ r₂).symm ≪≫ whiskerRightIso β r₂ ≪≫ α_ r₃ h r₂ ≪≫ whiskerLeftIso r₃ α ≪≫
    (α_ r₃ r₁ g).symm

theorem hcompIso_hom (α : h ≫ r₂ ≅ r₁ ≫ g) (β : k ≫ r₄ ≅ r₃ ≫ h) :
    (hcompIso α β).hom = leftAdjointSquare.hcomp β.hom α.hom := by
  simp [hcompIso, leftAdjointSquare.hcomp]

theorem hcompIso_inv (α : h ≫ r₂ ≅ r₁ ≫ g) (β : k ≫ r₄ ≅ r₃ ≫ h) :
    (hcompIso α β).inv = rightAdjointSquare.hcomp α.inv β.inv := by
  simp [hcompIso, rightAdjointSquare.hcomp]

end HComp

/-- `leftAdjointSquare.hcomp` transported along four equalities of 1-cells. -/
theorem leftAdjointSquare_hcomp_heq {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ L₁ : a ⟶ b} {l₂ L₂ : d ⟶ e} {l₃ L₃ : b ⟶ c} {l₄ L₄ : e ⟶ f}
    (h₁ : l₁ = L₁) (h₂ : l₂ = L₂) (h₃ : l₃ = L₃) (h₄ : l₄ = L₄)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (A : g ≫ L₂ ⟶ L₁ ≫ h) (hα : HEq α A)
    (β : h ≫ l₄ ⟶ l₃ ≫ k) (Bb : h ≫ L₄ ⟶ L₃ ≫ k) (hβ : HEq β Bb) :
    leftAdjointSquare.hcomp α β
      = eqToHom (by rw [h₂, h₄]) ≫ leftAdjointSquare.hcomp A Bb ≫ eqToHom (by rw [h₁, h₃]) := by
  subst h₁; subst h₂; subst h₃; subst h₄
  rw [eq_of_heq hα, eq_of_heq hβ]; simp

/-- `leftAdjointSquare.hcomp` transported along four equalities of 1-cells, iso version.
This is a wrapper around the more general `leftAdjointSquare_hcomp_heq` applied to
`hom` components. -/
theorem leftAdjointSquare_hcomp_heq_iso {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
    {l₁ L₁ : a ⟶ b} {l₂ L₂ : d ⟶ e} {l₃ L₃ : b ⟶ c} {l₄ L₄ : e ⟶ f}
    (h₁ : l₁ = L₁) (h₂ : l₂ = L₂) (h₃ : l₃ = L₃) (h₄ : l₄ = L₄)
    (α : g ≫ l₂ ≅ l₁ ≫ h) (A : g ≫ L₂ ≅ L₁ ≫ h) (hα : HEq α A)
    (β : h ≫ l₄ ≅ l₃ ≫ k) (Bb : h ≫ L₄ ≅ L₃ ≫ k) (hβ : HEq β Bb) :
    leftAdjointSquare.hcomp α.hom β.hom
      = eqToHom (by rw [h₂, h₄]) ≫
          leftAdjointSquare.hcomp A.hom Bb.hom ≫ eqToHom (by rw [h₁, h₃]) := by
  have hα_hom : HEq α.hom A.hom := by
    subst h₁; subst h₂; subst h₃; subst h₄
    cases hα
    rfl
  have hβ_hom : HEq β.hom Bb.hom := by
    subst h₁; subst h₂; subst h₃; subst h₄
    cases hβ
    rfl
  exact leftAdjointSquare_hcomp_heq h₁ h₂ h₃ h₄ α.hom A.hom hα_hom β.hom Bb.hom hβ_hom

/-- The three-fold right-nested pasting, transported along six equalities of 1-cells. -/
theorem leftAdjointSquare_hcomp₃_heq_iso {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B}
    {g : a₀ ⟶ b₀} {h : a₁ ⟶ b₁} {k : a₂ ⟶ b₂} {m : a₃ ⟶ b₃}
    {p₁ P₁ : a₀ ⟶ a₁} {q₁ Q₁ : b₀ ⟶ b₁}
    {p₂ P₂ : a₁ ⟶ a₂} {q₂ Q₂ : b₁ ⟶ b₂}
    {p₃ P₃ : a₂ ⟶ a₃} {q₃ Q₃ : b₂ ⟶ b₃}
    (h₁ : p₁ = P₁) (h₂ : q₁ = Q₁) (h₃ : p₂ = P₂) (h₄ : q₂ = Q₂) (h₅ : p₃ = P₃) (h₆ : q₃ = Q₃)
    (α : g ≫ q₁ ≅ p₁ ≫ h) (A : g ≫ Q₁ ≅ P₁ ≫ h) (hα : HEq α A)
    (β : h ≫ q₂ ≅ p₂ ≫ k) (Bb : h ≫ Q₂ ≅ P₂ ≫ k) (hβ : HEq β Bb)
    (γ : k ≫ q₃ ≅ p₃ ≫ m) (C : k ≫ Q₃ ≅ P₃ ≫ m) (hγ : HEq γ C) :
    leftAdjointSquare.hcomp α.hom (leftAdjointSquare.hcomp β.hom γ.hom)
      = eqToHom (by rw [h₂, h₄, h₆]) ≫
          leftAdjointSquare.hcomp A.hom (leftAdjointSquare.hcomp Bb.hom C.hom) ≫
          eqToHom (by rw [h₁, h₃, h₅]) := by
  subst h₁; subst h₂; subst h₃; subst h₄; subst h₅; subst h₆
  rw [eq_of_heq hα, eq_of_heq hβ, eq_of_heq hγ]; simp

/-- `𝟙 ⊗≫ M ▷ A ⊗≫ 𝟙` transported along equalities of its three source factors and of `A`. -/
theorem unitGlue_heq {X Y₁ Y₂ Z : B}
    {P₁ P₁' : X ⟶ Y₁} (h₁ : P₁ = P₁')
    {P₂ P₂' : Y₁ ⟶ Y₂} (h₂ : P₂ = P₂')
    {P₃ P₃' : Y₂ ⟶ X} (h₃ : P₃ = P₃')
    {A A' : X ⟶ Z} (hA : A = A')
    (M : P₁ ≫ P₂ ≫ P₃ ≅ 𝟙 X) (M' : P₁' ≫ P₂' ≫ P₃' ≅ 𝟙 X) (hM : HEq M M') :
    HEq (𝟙 (P₁ ≫ P₂ ≫ P₃ ≫ A) ⊗≫ M.hom ▷ A ⊗≫ 𝟙 A)
        (𝟙 (P₁' ≫ P₂' ≫ P₃' ≫ A') ⊗≫ M'.hom ▷ A' ⊗≫ 𝟙 A') := by
  subst h₁; subst h₂; subst h₃; subst hA
  rw [eq_of_heq hM]

/-- The perpendicular mate: conjugate of a square with respect to composite adjunctions
is the double mate. This is a perpendicular analogue of Gurski Proposition A.2.3. -/
theorem conjugateEquiv_comp_comp {P P' Q Q' : B}
    {S : P ⟶ P'} {S' : P' ⟶ P} (adjS : S ⊣ S')
    {A : P ⟶ Q} {Ai : Q ⟶ P} (adjA : A ⊣ Ai)
    {A' : P' ⟶ Q'} {Ai' : Q' ⟶ P'} (adjA' : A' ⊣ Ai')
    {T : Q ⟶ Q'} {T' : Q' ⟶ Q} (adjT : T ⊣ T')
    (M : S ≫ A' ⟶ A ≫ T) :
    conjugateEquiv (adjA.comp adjT) (adjS.comp adjA') M
      = mateEquiv adjT adjS (mateEquiv adjA adjA' M) := by
  simp only [conjugateEquiv_apply', mateEquiv_apply', Adjunction.comp, Adjunction.compUnit,
    Adjunction.compCounit, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

/-- The conjugate of a modification is a modification. -/
theorem mate_modification {A A' C C' : B} {al : A ⟶ A'} {be : C ⟶ C'}
    {σ τ : C ⟶ A} {σ' τ' : C' ⟶ A'} {s t : A ⟶ C} {s' t' : A' ⟶ C'}
    (adjS : σ ⊣ s) (adjS' : σ' ⊣ s') (adjT : τ ⊣ t) (adjT' : τ' ⊣ t')
    (Mσ : be ≫ σ' ≅ σ ≫ al) (Mτ : be ≫ τ' ≅ τ ≫ al)
    (Ns : al ≫ s' ≅ s ≫ be) (Nt : al ≫ t' ≅ t ≫ be)
    (hs : mateEquiv adjS adjS' Mσ.hom = Ns.inv)
    (ht : mateEquiv adjT adjT' Mτ.hom = Nt.inv)
    (φ : σ ≅ τ) (φ' : σ' ≅ τ')
    (hmod : be ◁ φ'.hom ≫ Mτ.hom = Mσ.hom ≫ φ.hom ▷ al) :
    al ◁ conjugateEquiv adjS' adjT' φ'.inv ≫ Nt.hom
      = Ns.hom ≫ conjugateEquiv adjS adjT φ.inv ▷ be := by
  have key : be ◁ φ'.inv ≫ Mσ.hom = Mτ.hom ≫ φ.inv ▷ al := by
    rw [← cancel_epi (be ◁ φ'.hom)]
    conv_rhs => rw [← Category.assoc, hmod]
    simp [← Bicategory.comp_whiskerRight]
  have h1 := mateEquiv_conjugateEquiv_vcomp adjS adjS' adjT' Mσ.hom φ'.inv
  have h2 := conjugateEquiv_mateEquiv_vcomp adjS adjT adjT' φ.inv Mτ.hom
  dsimp only [leftAdjointSquareConjugate.vcomp, rightAdjointSquareConjugate.vcomp,
    leftAdjointConjugateSquare.vcomp, rightAdjointConjugateSquare.vcomp] at h1 h2
  rw [key, h2, hs, ht] at h1
  calc al ◁ conjugateEquiv adjS' adjT' φ'.inv ≫ Nt.hom
      = (Ns.hom ≫ Ns.inv ≫ al ◁ conjugateEquiv adjS' adjT' φ'.inv) ≫ Nt.hom := by simp
    _ = (Ns.hom ≫ conjugateEquiv adjS adjT φ.inv ▷ be ≫ Nt.inv) ≫ Nt.hom := by rw [← h1]
    _ = Ns.hom ≫ conjugateEquiv adjS adjT φ.inv ▷ be := by simp

/-- `mate_modification`, transported across four equalities of 1-cells. -/
theorem conj_mate_modification {A A' C C' : B} {al : A ⟶ A'} {be : C ⟶ C'}
    {σ τ : C ⟶ A} {σ' τ' : C' ⟶ A'} {s t : A ⟶ C} {s' t' : A' ⟶ C'}
    (adjS : σ ⊣ s) (adjS' : σ' ⊣ s') (adjT : τ ⊣ t) (adjT' : τ' ⊣ t')
    (Mσ : be ≫ σ' ≅ σ ≫ al) (Mτ : be ≫ τ' ≅ τ ≫ al)
    (Ns : al ≫ s' ≅ s ≫ be) (Nt : al ≫ t' ≅ t ≫ be)
    (hs : mateEquiv adjS adjS' Mσ.hom = Ns.inv)
    (ht : mateEquiv adjT adjT' Mτ.hom = Nt.inv)
    (φ : σ ≅ τ) (φ' : σ' ≅ τ')
    (hmod : be ◁ φ'.hom ≫ Mτ.hom = Mσ.hom ≫ φ.hom ▷ al)
    {S T : A ⟶ C} {S' T' : A' ⟶ C'} (hS : S = s) (hT : T = t) (hS' : S' = s') (hT' : T' = t')
    (NsOp : al ≫ S' ⟶ S ≫ be) (NtOp : al ≫ T' ⟶ T ≫ be)
    (hNs : NsOp = eqToHom (by rw [hS']) ≫ Ns.hom ≫ eqToHom (by rw [hS]))
    (hNt : NtOp = eqToHom (by rw [hT']) ≫ Nt.hom ≫ eqToHom (by rw [hT])) :
    al ◁ (eqToHom hS' ≫ conjugateEquiv adjS' adjT' φ'.inv ≫ eqToHom hT'.symm) ≫ NtOp
      = NsOp ≫ (eqToHom hS ≫ conjugateEquiv adjS adjT φ.inv ≫ eqToHom hT.symm) ▷ be := by
  subst hS; subst hT; subst hS'; subst hT'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hNs hNt ⊢
  rw [hNs, hNt]
  exact mate_modification adjS adjS' adjT adjT' Mσ Mτ Ns Nt hs ht φ φ' hmod

/-- `conj_mate_modification` when the two target cells agree on the nose.
Specialization of `conj_mate_modification` using reflexive equalities for the
already-equal target cells. -/
theorem conj_mate_modification_id {A A' C C' : B} {al : A ⟶ A'} {be : C ⟶ C'}
    {σ τ : C ⟶ A} {σ' τ' : C' ⟶ A'} {s t : A ⟶ C} {s' t' : A' ⟶ C'}
    (adjS : σ ⊣ s) (adjS' : σ' ⊣ s') (adjT : τ ⊣ t) (adjT' : τ' ⊣ t')
    (Mσ : be ≫ σ' ≅ σ ≫ al) (Mτ : be ≫ τ' ≅ τ ≫ al)
    (Ns : al ≫ s' ≅ s ≫ be) (Nt : al ≫ t' ≅ t ≫ be)
    (hs : mateEquiv adjS adjS' Mσ.hom = Ns.inv)
    (ht : mateEquiv adjT adjT' Mτ.hom = Nt.inv)
    (φ : σ ≅ τ) (φ' : σ' ≅ τ')
    (hmod : be ◁ φ'.hom ≫ Mτ.hom = Mσ.hom ≫ φ.hom ▷ al)
    {S : A ⟶ C} {S' : A' ⟶ C'} (hS : S = s) (hS' : S' = s')
    (NsOp : al ≫ S' ⟶ S ≫ be) (NtOp : al ≫ t' ⟶ t ≫ be)
    (hNs : NsOp = eqToHom (by rw [hS']) ≫ Ns.hom ≫ eqToHom (by rw [hS]))
    (hNt : NtOp = Nt.hom) :
    al ◁ (eqToHom hS' ≫ conjugateEquiv adjS' adjT' φ'.inv) ≫ NtOp
      = NsOp ≫ (eqToHom hS ≫ conjugateEquiv adjS adjT φ.inv) ▷ be := by
  have hNt' : NtOp = eqToHom (by rw [show t' = t' from rfl]) ≫ Nt.hom ≫
      eqToHom (by rw [show t = t from rfl]) := by
    rw [hNt]
    simp
  have h := conj_mate_modification adjS adjS' adjT adjT' Mσ Mτ Ns Nt hs ht φ φ' hmod
    hS (rfl : t = t) hS' (rfl : t' = t') NsOp NtOp hNs hNt'
  simpa [eqToHom_refl] using h

/-- Mates are unchanged by `Adjunction.ofIsoLeft`, up to conjugating the square. -/
theorem mateEquiv_ofIsoLeft {c d e f : B} {g : c ⟶ e} {h : d ⟶ f}
    {l₁ l₁' : c ⟶ d} {r₁ : d ⟶ c} {l₂ l₂' : e ⟶ f} {r₂ : f ⟶ e}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e₁ : l₁ ≅ l₁') (e₂ : l₂ ≅ l₂')
    (M : g ≫ l₂' ⟶ l₁' ≫ h) :
    mateEquiv (adj₁.ofIsoLeft e₁) (adj₂.ofIsoLeft e₂) M
      = mateEquiv adj₁ adj₂ (g ◁ e₂.hom ≫ M ≫ e₁.inv ▷ h) := by
  simp only [mateEquiv_apply', Adjunction.ofIsoLeft, comp_whiskerRight, whiskerLeft_comp]
  bicategory

/-- The mate of the target square for identity adjunctions. -/
theorem mateEquiv_id_id {A A' : B} (u : A ⟶ A') :
    mateEquiv (Adjunction.id A) (Adjunction.id A') ((ρ_ u).hom ≫ (λ_ u).inv)
      = (λ_ u).hom ≫ (ρ_ u).inv := by
  simp only [mateEquiv_apply', Adjunction.id]
  bicategory

end CategoryTheory.Bicategory
