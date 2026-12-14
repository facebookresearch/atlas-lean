/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailColumnReader
public import MathlibExt.Algebra.Homology.ProductTotalTailModelSpectralSequence
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntFirstPageRow
public import MathlibExt.Algebra.Homology.SpectralSequence.FirstPageRow

/-!
# Native first-page cochains and original physical rows

The constructed full tail-model isomorphism transports the actual first
page and its integer rows. Composing its inverse with the existing
physical-row untwisting comparison gives an isomorphism of cochain
complexes, with the original native D1 preserved.

The row's native first-to-second-page homology isomorphism then gives the
same actual second-page homology reader. No ordinary right-derived
comparison is reproved and no page or row isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "S₀" => M.dualResolutionTailSpectralSequence
local notation "S₁" => productTotalKernelSpectralSequence M hneg
local notation "R" q => M.dualResolutionHorizontalHomologyComplex q

/-- The actual full model isomorphism induces the original fixed first-page complex isomorphism. -/
def productTotalFirstPageComplexModelIso : S₀.page 1 ≅ S₁.page 1 :=
  (SpectralSequence.pageFunctor C
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 1 le_rfl).mapIso
    (productTotalSpectralSequenceModelIso M hneg)

/-- Restricting the actual native first-page model map gives its row cochain isomorphism. -/
def productTotalFirstPageRowModelIso (q : ℤ) :
    S₀.firstPageRow q ≅ S₁.firstPageRow q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (HomologicalComplex.eval C (ComplexShape.up' ((1, 0) : ℤ × ℤ)) (p, q)).mapIso
      (productTotalFirstPageComplexModelIso M hneg))
    (fun p s _ => by
      change (productTotalFirstPageComplexModelIso M hneg).hom.f (p, q) ≫
          (S₁.page 1).d (p, q) (s, q) =
        (S₀.page 1).d (p, q) (s, q) ≫
          (productTotalFirstPageComplexModelIso M hneg).hom.f (s, q)
      exact (productTotalFirstPageComplexModelIso M hneg).hom.comm (p, q) (s, q))

/-- Every row component is the same original full-sequence map component. -/
@[simp]
theorem productTotalFirstPageRowModelIso_hom_f (p q : ℤ) :
    (productTotalFirstPageRowModelIso M hneg q).hom.f p =
      ((productTotalSpectralSequenceModelIso M hneg).hom.hom 1 le_rfl).f (p, q) := rfl

/-- The inverse row component is the same original full-sequence inverse component. -/
@[simp]
theorem productTotalFirstPageRowModelIso_inv_f (p q : ℤ) :
    (productTotalFirstPageRowModelIso M hneg q).inv.f p =
      ((productTotalSpectralSequenceModelIso M hneg).inv.hom 1 le_rfl).f (p, q) := rfl

/-- The native first-page kernel-model row is the actual original physical homology row. -/
def productTotalKernelFirstPagePhysicalRowIso (q : ℤ) :
    S₁.firstPageRow q ≅ R q :=
  (productTotalFirstPageRowModelIso M hneg q).symm ≪≫
    M.dualResolutionTailFirstPageRowUntwistedIso q

/-- The component retains the actual model map, original row reader and integer untwisting phase. -/
theorem productTotalKernelFirstPagePhysicalRowIso_hom_f (p q : ℤ) :
    (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.f p =
      ((productTotalSpectralSequenceModelIso M hneg).inv.hom 1 le_rfl).f (p, q) ≫
        (M.dualResolutionTailE1TermIso p q).hom ≫
          ((R q).verticalIntegerSignTwistIso q).hom.f p := rfl

/-- The actual native first differential agrees with the original physical cochain differential. -/
theorem productTotalKernelFirstPagePhysicalRowIso_D1 (p q : ℤ) :
    (S₁.page 1).d (p, q) (p + 1, q) ≫
        (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.f (p + 1) =
      (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.f p ≫
        (R q).d p (p + 1) := by
  exact ((productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.comm p (p + 1)).symm

/-- The actual first-page row homology maps to the same original physical-row homology. -/
def productTotalKernelFirstPagePhysicalHomologyIso (p q : ℤ) :
    (S₁.firstPageRow q).homology p ≅ (R q).homology p :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) p).mapIso
    (productTotalKernelFirstPagePhysicalRowIso M hneg q)

/-- The native second page reads the homology of the same original physical row. -/
def productTotalKernelSecondPagePhysicalRowIso (p q : ℤ) :
    (S₁.page 2).X (p, q) ≅ (R q).homology p :=
  (S₁.firstPageRowSecondPageIso p q).symm ≪≫
    productTotalKernelFirstPagePhysicalHomologyIso M hneg p q

/-- The native successor comparison preserves the actual cochain homology map of the reader. -/
theorem productTotalKernelSecondPagePhysicalRowIso_successor (p q : ℤ) :
    (S₁.firstPageRowSecondPageIso p q).hom ≫
        (productTotalKernelSecondPagePhysicalRowIso M hneg p q).hom =
      HomologicalComplex.homologyMap
        (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom p := by
  simp only [productTotalKernelSecondPagePhysicalRowIso,
    productTotalKernelFirstPagePhysicalHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.hom_inv_id_assoc]

end HomologicalComplex₂

