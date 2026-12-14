/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelEInt
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# The original spectral sequence and its native prefix-kernel model

The computed comparison of the original interval diagrams induces the
actual spectral-object isomorphism by native quotient and boundary
naturality. Its native spectral-sequence maps preserve the original
first differential and every successor isomorphism. The full interval
keeps the cohomology of the same actual original total.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian CategoryTheory.Abelian.SpectralObject HomologicalComplex

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- The actual native kernel tails, with their original zero and total endpoints,
give the interval quotient spectral object. -/
def productTotalKernelSpectralObject : SpectralObject C EInt :=
  ofMonicComplexDiagram (productTotalNativeEIntTailFunctor M hneg)
    (fun f => productTotalNativeEIntTailFunctor_map_mono M hneg f)

/-- Original quotient and boundary naturality transport the computed
interval-diagram isomorphism to the actual spectral objects. -/
def productTotalSpectralObjectModelIso :
    M.dualResolutionTailSpectralObject ≅ productTotalKernelSpectralObject M hneg := by
  let e := productTotalEIntTailModelIso M hneg
  let hF := fun {i j} (f : i ⟶ j) => M.dualResolutionTailEIntFunctor_map_mono f
  let hG := fun {i j} (f : i ⟶ j) => productTotalNativeEIntTailFunctor_map_mono M hneg f
  exact
    { hom := ofMonicComplexDiagramMap hF hG e.hom
      inv := ofMonicComplexDiagramMap hG hF e.inv
      hom_inv_id := by
        rw [← ofMonicComplexDiagramMap_comp hF hG hF e.hom e.inv,
          e.hom_inv_id, ofMonicComplexDiagramMap_id]
      inv_hom_id := by
        rw [← ofMonicComplexDiagramMap_comp hG hF hG e.inv e.hom,
          e.inv_hom_id, ofMonicComplexDiagramMap_id] }

/-- The native original recipe constructs the sequence of the actual
prefix-kernel model without changing any degree or endpoint. -/
def productTotalKernelSpectralSequence :
    SpectralSequence C (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 :=
  (productTotalKernelSpectralObject M hneg).spectralSequence coreE₁DecreasingCohomological

/-- The actual spectral-object maps give the native whole-sequence
comparison, with no first-page or successor comparison premise. -/
def productTotalSpectralSequenceModelIso :
    M.dualResolutionTailSpectralSequence ≅ productTotalKernelSpectralSequence M hneg where
  hom := (productTotalSpectralObjectModelIso M hneg).hom.spectralSequenceMap
    coreE₁DecreasingCohomological
  inv := (productTotalSpectralObjectModelIso M hneg).inv.spectralSequenceMap
    coreE₁DecreasingCohomological
  hom_inv_id := by
    rw [← SpectralObject.Hom.spectralSequenceMap_comp, Iso.hom_inv_id,
      SpectralObject.Hom.spectralSequenceMap_id]
  inv_hom_id := by
    rw [← SpectralObject.Hom.spectralSequenceMap_comp, Iso.inv_hom_id,
      SpectralObject.Hom.spectralSequenceMap_id]

/-- The computed model map preserves the actual original first-page differential. -/
@[reassoc]
theorem productTotalSpectralSequenceModelIso_firstDifferential (p q : ℤ) :
    ((productTotalSpectralSequenceModelIso M hneg).hom.hom 1 le_rfl).f (p, q) ≫
        ((productTotalKernelSpectralSequence M hneg).page 1).d (p, q) (p + 1, q) =
      (M.dualResolutionTailSpectralSequence.page 1).d (p, q) (p + 1, q) ≫
        ((productTotalSpectralSequenceModelIso M hneg).hom.hom 1 le_rfl).f (p + 1, q) :=
  ((productTotalSpectralSequenceModelIso M hneg).hom.hom 1 le_rfl).comm (p, q) (p + 1, q)

/-- Every actual native successor square is preserved by the original model map. -/
@[reassoc]
theorem productTotalSpectralSequenceModelIso_successor (r r' : ℤ) (pq : ℤ × ℤ)
    (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    homologyMap ((productTotalSpectralSequenceModelIso M hneg).hom.hom r hr) pq ≫
        ((productTotalKernelSpectralSequence M hneg).iso r r' pq hrr' hr).hom =
      (M.dualResolutionTailSpectralSequence.iso r r' pq hrr' hr).hom ≫
        ((productTotalSpectralSequenceModelIso M hneg).hom.hom r' (by omega)).f pq :=
  (productTotalSpectralSequenceModelIso M hneg).hom.comm r r' pq hrr' hr

/-- The full native interval is the cohomology of the same original total. -/
def productTotalKernelFullHomologyIso (n : ℤ) :
    ((productTotalKernelSpectralObject M hneg).H n).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅ M.dualResolutionTotal.homology n :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
    (cokernelZeroIsoTarget (X := (0 : CochainComplex C ℤ)) (Y := M.dualResolutionTotal))

end HomologicalComplex₂
