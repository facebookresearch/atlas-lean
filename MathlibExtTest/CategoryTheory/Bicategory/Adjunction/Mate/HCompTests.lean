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

import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp
import Mathlib.CategoryTheory.Bicategory.Basic
/-!
# Tests for horizontal mate composition

Arbitrary bicategories exercising `hcompIso`, transport lemmas, and mate
conjugation identities. No terminal fixtures, no self-equalities as sole witness.
-/
namespace CategoryTheory.Bicategory.HCompTests

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section HCompIso

variable {a b c d e f : B}
variable {g : b ⟶ e} {h : a ⟶ d} {k : c ⟶ f}
variable {r₁ : a ⟶ b} {r₂ : d ⟶ e} {r₃ : c ⟶ a} {r₄ : f ⟶ d}
variable (α : h ≫ r₂ ≅ r₁ ≫ g) (β : k ≫ r₄ ≅ r₃ ≫ h)

/-- `hcompIso_hom` spells out the hom as `leftAdjointSquare.hcomp`. -/
example : (hcompIso α β).hom = leftAdjointSquare.hcomp β.hom α.hom :=
  hcompIso_hom α β

/-- `hcompIso_inv` spells out the inv as `rightAdjointSquare.hcomp`. -/
example : (hcompIso α β).inv = rightAdjointSquare.hcomp α.inv β.inv :=
  hcompIso_inv α β

end HCompIso

section Transport

variable {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
variable {l₁ L₁ : a ⟶ b} {l₂ L₂ : d ⟶ e} {l₃ L₃ : b ⟶ c} {l₄ L₄ : e ⟶ f}
variable (h₁ : l₁ = L₁) (h₂ : l₂ = L₂) (h₃ : l₃ = L₃) (h₄ : l₄ = L₄)
variable {α : g ≫ l₂ ⟶ l₁ ≫ h} {A : g ≫ L₂ ⟶ L₁ ≫ h} (hα : HEq α A)
variable {β : h ≫ l₄ ⟶ l₃ ≫ k} {Bb : h ≫ L₄ ⟶ L₃ ≫ k} (hβ : HEq β Bb)

/-- `leftAdjointSquare_hcomp_heq` transports along four 1-cell equalities. -/
example :
    leftAdjointSquare.hcomp α β
      = eqToHom (by rw [h₂, h₄]) ≫ leftAdjointSquare.hcomp A Bb ≫ eqToHom (by rw [h₁, h₃]) :=
  leftAdjointSquare_hcomp_heq h₁ h₂ h₃ h₄ α A hα β Bb hβ

end Transport

section TransportIso

variable {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
variable {l₁ L₁ : a ⟶ b} {l₂ L₂ : d ⟶ e} {l₃ L₃ : b ⟶ c} {l₄ L₄ : e ⟶ f}
variable (h₁ : l₁ = L₁) (h₂ : l₂ = L₂) (h₃ : l₃ = L₃) (h₄ : l₄ = L₄)
variable {α : g ≫ l₂ ≅ l₁ ≫ h} {A : g ≫ L₂ ≅ L₁ ≫ h} (hα : HEq α A)
variable {β : h ≫ l₄ ≅ l₃ ≫ k} {Bb : h ≫ L₄ ≅ L₃ ≫ k} (hβ : HEq β Bb)

/-- `leftAdjointSquare_hcomp_heq_iso` transports along four 1-cell equalities with isomorphisms. -/
example :
    leftAdjointSquare.hcomp α.hom β.hom
      = eqToHom (by rw [h₂, h₄]) ≫
          leftAdjointSquare.hcomp A.hom Bb.hom ≫ eqToHom (by rw [h₁, h₃]) :=
  leftAdjointSquare_hcomp_heq_iso h₁ h₂ h₃ h₄ α A hα β Bb hβ

end TransportIso

section HCompThree

variable {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B}
variable {g : a₀ ⟶ b₀} {h : a₁ ⟶ b₁} {k : a₂ ⟶ b₂} {m : a₃ ⟶ b₃}
variable {p₁ P₁ : a₀ ⟶ a₁} {q₁ Q₁ : b₀ ⟶ b₁}
variable {p₂ P₂ : a₁ ⟶ a₂} {q₂ Q₂ : b₁ ⟶ b₂}
variable {p₃ P₃ : a₂ ⟶ a₃} {q₃ Q₃ : b₂ ⟶ b₃}
variable (h₁ : p₁ = P₁) (h₂ : q₁ = Q₁) (h₃ : p₂ = P₂) (h₄ : q₂ = Q₂) (h₅ : p₃ = P₃) (h₆ : q₃ = Q₃)
variable {α : g ≫ q₁ ≅ p₁ ≫ h} {A : g ≫ Q₁ ≅ P₁ ≫ h} (hα : HEq α A)
variable {β : h ≫ q₂ ≅ p₂ ≫ k} {Bb : h ≫ Q₂ ≅ P₂ ≫ k} (hβ : HEq β Bb)
variable {γ : k ≫ q₃ ≅ p₃ ≫ m} {C : k ≫ Q₃ ≅ P₃ ≫ m} (hγ : HEq γ C)

/-- Three-fold version transports along six equalities. -/
example :
    leftAdjointSquare.hcomp α.hom (leftAdjointSquare.hcomp β.hom γ.hom)
      = eqToHom (by rw [h₂, h₄, h₆]) ≫
          leftAdjointSquare.hcomp A.hom (leftAdjointSquare.hcomp Bb.hom C.hom) ≫
          eqToHom (by rw [h₁, h₃, h₅]) :=
  leftAdjointSquare_hcomp₃_heq_iso h₁ h₂ h₃ h₄ h₅ h₆ α A hα β Bb hβ γ C hγ

end HCompThree

section UnitGlue

variable {X Y₁ Y₂ Z : B}
variable {P₁ P₁' : X ⟶ Y₁} (h₁ : P₁ = P₁')
variable {P₂ P₂' : Y₁ ⟶ Y₂} (h₂ : P₂ = P₂')
variable {P₃ P₃' : Y₂ ⟶ X} (h₃ : P₃ = P₃')
variable {A A' : X ⟶ Z} (hA : A = A')
variable {M : P₁ ≫ P₂ ≫ P₃ ≅ 𝟙 X} {M' : P₁' ≫ P₂' ≫ P₃' ≅ 𝟙 X} (hM : HEq M M')

/-- `unitGlue_heq` transports the pasting `𝟙 ⊗≫ M ▷ A ⊗≫ 𝟙`. -/
example : HEq (𝟙 (P₁ ≫ P₂ ≫ P₃ ≫ A) ⊗≫ M.hom ▷ A ⊗≫ 𝟙 A)
    (𝟙 (P₁' ≫ P₂' ≫ P₃' ≫ A') ⊗≫ M'.hom ▷ A' ⊗≫ 𝟙 A') :=
  unitGlue_heq h₁ h₂ h₃ hA M M' hM

end UnitGlue

section Conjugate

variable {P P' Q Q' : B}
variable {S : P ⟶ P'} {S' : P' ⟶ P} (adjS : S ⊣ S')
variable {A : P ⟶ Q} {Ai : Q ⟶ P} (adjA : A ⊣ Ai)
variable {A' : P' ⟶ Q'} {Ai' : Q' ⟶ P'} (adjA' : A' ⊣ Ai')
variable {T : Q ⟶ Q'} {T' : Q' ⟶ Q} (adjT : T ⊣ T')
variable (M : S ≫ A' ⟶ A ≫ T)

/-- Perpendicular mate composition equals double mate. -/
example :
    conjugateEquiv (adjA.comp adjT) (adjS.comp adjA') M
      = mateEquiv adjT adjS (mateEquiv adjA adjA' M) :=
  conjugateEquiv_comp_comp adjS adjA adjA' adjT M

end Conjugate

section MateModification

variable {A A' C C' : B} {al : A ⟶ A'} {be : C ⟶ C'}
variable {σ τ : C ⟶ A} {σ' τ' : C' ⟶ A'} {s t : A ⟶ C} {s' t' : A' ⟶ C'}
variable (adjS : σ ⊣ s) (adjS' : σ' ⊣ s') (adjT : τ ⊣ t) (adjT' : τ' ⊣ t')
variable (Mσ : be ≫ σ' ≅ σ ≫ al) (Mτ : be ≫ τ' ≅ τ ≫ al)
variable (Ns : al ≫ s' ≅ s ≫ be) (Nt : al ≫ t' ≅ t ≫ be)
variable (hs : mateEquiv adjS adjS' Mσ.hom = Ns.inv)
variable (ht : mateEquiv adjT adjT' Mτ.hom = Nt.inv)
variable (φ : σ ≅ τ) (φ' : σ' ≅ τ')
variable (hmod : be ◁ φ'.hom ≫ Mτ.hom = Mσ.hom ≫ φ.hom ▷ al)
variable {S T : A ⟶ C} {S' T' : A' ⟶ C'} (hS : S = s) (hT : T = t) (hS' : S' = s') (hT' : T' = t')
variable (NsOp : al ≫ S' ⟶ S ≫ be) (NtOp : al ≫ T' ⟶ T ≫ be)
variable (hNs : NsOp = eqToHom (by rw [hS']) ≫ Ns.hom ≫ eqToHom (by rw [hS]))
variable (hNt : NtOp = eqToHom (by rw [hT']) ≫ Nt.hom ≫ eqToHom (by rw [hT]))

/-- Transported mate modification across four equalities. -/
example :
    al ◁ (eqToHom hS' ≫ conjugateEquiv adjS' adjT' φ'.inv ≫ eqToHom hT'.symm) ≫ NtOp
      = NsOp ≫ (eqToHom hS ≫ conjugateEquiv adjS adjT φ.inv ≫ eqToHom hT.symm) ▷ be :=
  conj_mate_modification adjS adjS' adjT adjT' Mσ Mτ Ns Nt hs ht φ φ' hmod
    hS hT hS' hT' NsOp NtOp hNs hNt

variable {S₁ : A ⟶ C} {S₁' : A' ⟶ C'} (hS₁ : S₁ = s) (hS₁' : S₁' = s')
variable (NsOp₁ : al ≫ S₁' ⟶ S₁ ≫ be)
variable (hNs₁ : NsOp₁ = eqToHom (by rw [hS₁']) ≫ Ns.hom ≫ eqToHom (by rw [hS₁]))
variable (NtOp₁ : al ≫ t' ⟶ t ≫ be) (hNt₁ : NtOp₁ = Nt.hom)

/-- Identity-target variant. -/
example :
    al ◁ (eqToHom hS₁' ≫ conjugateEquiv adjS' adjT' φ'.inv) ≫ NtOp₁
      = NsOp₁ ≫ (eqToHom hS₁ ≫ conjugateEquiv adjS adjT φ.inv) ▷ be :=
  conj_mate_modification_id adjS adjS' adjT adjT' Mσ Mτ Ns Nt hs ht φ φ' hmod
    hS₁ hS₁' NsOp₁ NtOp₁ hNs₁ hNt₁

end MateModification

section OfIsoLeft

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f}
variable {l₁ l₁' : c ⟶ d} {r₁ : d ⟶ c} {l₂ l₂' : e ⟶ f} {r₂ : f ⟶ e}
variable (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e₁ : l₁ ≅ l₁') (e₂ : l₂ ≅ l₂')
variable (M : g ≫ l₂' ⟶ l₁' ≫ h)

/-- Mate unchanged by `ofIsoLeft` up to square conjugation. -/
example :
    mateEquiv (adj₁.ofIsoLeft e₁) (adj₂.ofIsoLeft e₂) M
      = mateEquiv adj₁ adj₂ (g ◁ e₂.hom ≫ M ≫ e₁.inv ▷ h) :=
  mateEquiv_ofIsoLeft adj₁ adj₂ e₁ e₂ M

end OfIsoLeft

section IdId

variable {A A' : B} (u : A ⟶ A')

/-- Mate of identity adjunction target square. -/
example :
    mateEquiv (Adjunction.id A) (Adjunction.id A') ((ρ_ u).hom ≫ (λ_ u).inv)
      = (λ_ u).hom ≫ (ρ_ u).inv :=
  mateEquiv_id_id u

end IdId

section AxiomChecks

#print axioms CategoryTheory.Bicategory.hcompIso
#print axioms CategoryTheory.Bicategory.hcompIso_hom
#print axioms CategoryTheory.Bicategory.hcompIso_inv
#print axioms CategoryTheory.Bicategory.leftAdjointSquare_hcomp_heq
#print axioms CategoryTheory.Bicategory.leftAdjointSquare_hcomp_heq_iso
#print axioms CategoryTheory.Bicategory.leftAdjointSquare_hcomp₃_heq_iso
#print axioms CategoryTheory.Bicategory.unitGlue_heq
#print axioms CategoryTheory.Bicategory.conjugateEquiv_comp_comp
#print axioms CategoryTheory.Bicategory.conj_mate_modification
#print axioms CategoryTheory.Bicategory.conj_mate_modification_id
#print axioms CategoryTheory.Bicategory.mateEquiv_ofIsoLeft
#print axioms CategoryTheory.Bicategory.mateEquiv_id_id

end AxiomChecks

end CategoryTheory.Bicategory.HCompTests
