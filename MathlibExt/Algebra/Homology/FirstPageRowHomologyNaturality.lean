/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeFirstPageRow
import Mathlib.Tactic

/-! # Naturality of the native homology of a fixed first-page row -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]

local notation "c" => ComplexShape.up' (⟨1, 0⟩ : ℤ × ℤ)
local notation "e" q => productTotalFirstPageRowEmbedding q

/-- The fixed-row cycles retain the original native first-page cycles. -/
def firstPageRowCyclesIso (K : HomologicalComplex C c) (p q : ℤ) :
    (K.restriction (e q)).cycles p ≅ K.cycles (p, q) :=
  K.restrictionCyclesIso (e q) p (p + 1) ((ComplexShape.up ℤ).next_eq' (by rfl))
    (j' := (p, q)) (k' := (p + 1, q)) rfl rfl
    (c.next_eq' (by change (p, q) + (1, 0) = (p + 1, q); ext <;> simp))

/-- The fixed-row homology is the original native first-page homology. -/
def firstPageRowHomologyIso (K : HomologicalComplex C c) (p q : ℤ) :
    (K.restriction (e q)).homology p ≅ K.homology (p, q) :=
  K.restrictionHomologyIso (e q) (p - 1) p (p + 1)
    ((ComplexShape.up ℤ).prev_eq' (by change p - 1 + 1 = p; omega))
    ((ComplexShape.up ℤ).next_eq' (by rfl))
    (i' := (p - 1, q)) (j' := (p, q)) (k' := (p + 1, q)) rfl rfl rfl
    (c.prev_eq' (by change (p - 1, q) + (1, 0) = (p, q); ext <;> simp))
    (c.next_eq' (by change (p, q) + (1, 0) = (p + 1, q); ext <;> simp))

/-- The original row-cycle chart retains the original component at `(p,q)`. -/
@[reassoc (attr := simp)]
theorem firstPageRowCyclesIso_iCycles (K : HomologicalComplex C c) (p q : ℤ) :
    (firstPageRowCyclesIso K p q).hom ≫ K.iCycles (p, q) =
      (K.restriction (e q)).iCycles p := by
  simpa [firstPageRowCyclesIso, HomologicalComplex.restrictionXIso] using
    K.restrictionCyclesIso_hom_iCycles (e q) p (p + 1)
      ((ComplexShape.up ℤ).next_eq' (by rfl))
      (j' := (p, q)) (k' := (p + 1, q)) rfl rfl
      (c.next_eq' (by change (p, q) + (1, 0) = (p + 1, q); ext <;> simp))

/-- The original row homology reader retains the original cycle projection. -/
@[reassoc (attr := simp)]
theorem firstPageRowHomologyIso_homologyπ (K : HomologicalComplex C c) (p q : ℤ) :
    (K.restriction (e q)).homologyπ p ≫ (firstPageRowHomologyIso K p q).hom =
      (firstPageRowCyclesIso K p q).hom ≫ K.homologyπ (p, q) := by
  exact K.homologyπ_restrictionHomologyIso_hom (e q) (p - 1) p (p + 1)
    ((ComplexShape.up ℤ).prev_eq' (by change p - 1 + 1 = p; omega))
    ((ComplexShape.up ℤ).next_eq' (by rfl))
    (i' := (p - 1, q)) (j' := (p, q)) (k' := (p + 1, q)) rfl rfl rfl
    (c.prev_eq' (by change (p - 1, q) + (1, 0) = (p, q); ext <;> simp))
    (c.next_eq' (by change (p, q) + (1, 0) = (p + 1, q); ext <;> simp))

/-- Restriction of an actual first-page map preserves the original cycle chart. -/
theorem firstPageRowCyclesIso_naturality {K L : HomologicalComplex C c}
    (φ : K ⟶ L) (p q : ℤ) :
    cyclesMap (restrictionMap φ (e q)) p ≫ (firstPageRowCyclesIso L p q).hom =
      (firstPageRowCyclesIso K p q).hom ≫ cyclesMap φ (p, q) := by
  apply (cancel_mono (L.iCycles (p, q))).1
  simpa only [Category.assoc, firstPageRowCyclesIso_iCycles,
    cyclesMap_i, firstPageRowCyclesIso_iCycles_assoc]

/-- An arbitrary noninvertible first-page map preserves the original fixed-row homology. -/
@[reassoc]
theorem firstPageRowHomologyIso_naturality {K L : HomologicalComplex C c}
    (φ : K ⟶ L) (p q : ℤ) :
    homologyMap (restrictionMap φ (e q)) p ≫ (firstPageRowHomologyIso L p q).hom =
      (firstPageRowHomologyIso K p q).hom ≫ homologyMap φ (p, q) := by
  apply (cancel_epi ((K.restriction (e q)).homologyπ p)).1
  simp only [Category.assoc, homologyπ_naturality_assoc,
    firstPageRowHomologyIso_homologyπ_assoc, firstPageRowHomologyIso_homologyπ]
  rw [← Category.assoc, firstPageRowCyclesIso_naturality, Category.assoc, homologyπ_naturality]

end HomologicalComplex₂
