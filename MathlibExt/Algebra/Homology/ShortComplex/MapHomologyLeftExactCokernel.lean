/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyLeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The selected boundary-cokernel criterion for the forward edge

Preservation of the cycles kernel already supplies the canonical cycles
isomorphism of a left-exact functor. Preservation of the single native
boundary cokernel then earns the forward homology-edge isomorphism.
The proof uses native cokernel comparisons and the original projection
characteristic. Global preservation of homology is not required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasCokernels D]
  (S : ShortComplex C) [S.HasHomology]

private def homologyBoundaryIso : S.homology ≅ cokernel S.toCycles :=
  IsColimit.coconePointUniqueUpToIso S.homologyIsCokernel (cokernelIsCokernel S.toCycles)

private theorem homologyBoundaryIso_π : S.homologyπ ≫ (homologyBoundaryIso S).hom =
    cokernel.π S.toCycles :=
  IsColimit.comp_coconePointUniqueUpToIso_hom S.homologyIsCokernel
    (cokernelIsCokernel S.toCycles) WalkingParallelPair.one

private theorem homologyBoundaryIso_inv_π :
    cokernel.π S.toCycles ≫ (homologyBoundaryIso S).inv = S.homologyπ := by
  rw [← homologyBoundaryIso_π, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  [(S.map F).HasHomology]

private def boundaryComparisonIso : cokernel (S.map F).toCycles ≅ cokernel (F.map S.toCycles) :=
  asIso (cokernel.map _ _ (𝟙 (F.obj S.X₁)) (leftExactCyclesComparison F S)
    (by simpa only [Category.id_comp] using leftExactCyclesComparison_toCycles F S))

private theorem boundaryComparisonIso_π :
    cokernel.π (S.map F).toCycles ≫ (boundaryComparisonIso S F).hom =
      leftExactCyclesComparison F S ≫ cokernel.π (F.map S.toCycles) := cokernel.π_desc _ _ _

variable [PreservesColimit (parallelPair S.toCycles 0) F]

/-- Preservation of the actual selected boundary cokernel earns this isomorphism. -/
def leftExactHomologyEdgeSelectedIso : (S.map F).homology ≅ F.obj S.homology :=
  homologyBoundaryIso (S.map F) ≪≫ boundaryComparisonIso S F ≪≫
    (PreservesCokernel.iso F S.toCycles).symm ≪≫ F.mapIso ((homologyBoundaryIso S).symm)

/-- The earned isomorphism retains the original genuine forward edge. -/
theorem leftExactHomologyEdgeSelectedIso_hom :
    (leftExactHomologyEdgeSelectedIso S F).hom = leftExactHomologyEdge F S := by
  apply (cancel_epi (S.map F).homologyπ).mp
  rw [leftExactHomologyEdge_characteristic]
  let α := homologyBoundaryIso (S.map F)
  let β := boundaryComparisonIso S F
  let ε := PreservesCokernel.iso F S.toCycles
  let σ := homologyBoundaryIso S
  simp only [leftExactHomologyEdgeSelectedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  change (S.map F).homologyπ ≫ (α.hom ≫ β.hom ≫ ε.inv ≫ F.map σ.inv) = _
  have hπ : cokernel.π (F.map S.toCycles) ≫ ε.inv = F.map (cokernel.π S.toCycles) := by
    rw [ε, PreservesCokernel.iso_inv]
    exact π_comp_cokernelComparison _ _
  calc
    _ = ((S.map F).homologyπ ≫ α.hom) ≫ β.hom ≫ ε.inv ≫ F.map σ.inv := by
      simp only [Category.assoc]
    _ = cokernel.π (S.map F).toCycles ≫ β.hom ≫ ε.inv ≫ F.map σ.inv := by
      rw [homologyBoundaryIso_π]
    _ = (leftExactCyclesComparison F S ≫ cokernel.π (F.map S.toCycles)) ≫
        ε.inv ≫ F.map σ.inv := by
      rw [← Category.assoc, boundaryComparisonIso_π]
    _ = leftExactCyclesComparison F S ≫
        (cokernel.π (F.map S.toCycles) ≫ ε.inv) ≫ F.map σ.inv := by
      simp only [Category.assoc]
    _ = leftExactCyclesComparison F S ≫ F.map (cokernel.π S.toCycles) ≫ F.map σ.inv := by rw [hπ]
    _ = leftExactCyclesComparison F S ≫ F.map (cokernel.π S.toCycles ≫ σ.inv) := by rw [F.map_comp]
    _ = leftExactCyclesComparison F S ≫ F.map S.homologyπ := by rw [homologyBoundaryIso_inv_π]

/-- The actual selected preservation result makes the canonical forward edge invertible. -/
theorem leftExactHomologyEdge_isIso_of_preservesBoundaryCokernel :
    IsIso (leftExactHomologyEdge F S) := by
  rw [← leftExactHomologyEdgeSelectedIso_hom S F]
  infer_instance

end CategoryTheory.ShortComplex
