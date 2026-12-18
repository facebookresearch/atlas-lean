/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.BoundaryCoefficientImages
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Coefficient comparison of the original outgoing cycle kernels

The comparison morphism exists for additive coefficient functors. Its
isomorphism form requires preservation of the actual outgoing kernel. These
equations use the original cycle inclusions and the native chosen kernel chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  (F : C ⥤ D) [F.Additive]

/-- The native kernel comparison transported through the actual cycle charts. -/
def cycleCoefficientComparison (L : HomologicalComplex C c) (j : ι) :
    F.obj (L.cycles j) ⟶ ((F.mapHomologicalComplex c).obj L).cycles j :=
  F.map (L.kernelDFromIsoCycles j).inv ≫ kernelComparison (L.dFrom j) F ≫
    (((F.mapHomologicalComplex c).obj L).kernelDFromIsoCycles j).hom

/-- The coefficient comparison retains the original inclusion into degree `j`. -/
@[reassoc (attr := simp)]
theorem cycleCoefficientComparison_iCycles (L : HomologicalComplex C c) (j : ι) :
    cycleCoefficientComparison F L j ≫ ((F.mapHomologicalComplex c).obj L).iCycles j =
      F.map (L.iCycles j) := by
  simp only [cycleCoefficientComparison, Category.assoc,
    kernelDFromIsoCycles_hom_iCycles, kernelComparison_comp_ι]
  rw [← F.map_comp, kernelDFromIsoCycles_inv_ι]

/-- Naturality follows on the actual original inclusions. -/
@[reassoc]
theorem cycleCoefficientComparison_naturality {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    F.map (cyclesMap f j) ≫ cycleCoefficientComparison F L' j =
      cycleCoefficientComparison F L j ≫ cyclesMap ((F.mapHomologicalComplex c).map f) j := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj L').iCycles j)).1
  simp only [Category.assoc, cycleCoefficientComparison_iCycles, cyclesMap_i,
    cycleCoefficientComparison_iCycles_assoc]
  change F.map (cyclesMap f j) ≫ F.map (L'.iCycles j) =
    F.map (L.iCycles j) ≫ F.map (f.f j)
  rw [← F.map_comp, cyclesMap_i, F.map_comp]

/-- The canonical cycle comparison is a natural transformation without exactness. -/
def cycleCoefficientNatTrans (c : ComplexShape ι) (j : ι) :
    cyclesFunctor C c j ⋙ F ⟶ F.mapHomologicalComplex c ⋙ cyclesFunctor D c j where
  app L := cycleCoefficientComparison F L j
  naturality _ _ f := cycleCoefficientComparison_naturality F f j

/-- Compatibility with the native chosen kernel chart, before any homology quotient. -/
@[reassoc]
theorem map_kernelChart_cycleCoefficientComparison (L : HomologicalComplex C c) (j : ι) :
    F.map (L.kernelDFromIsoCycles j).hom ≫ cycleCoefficientComparison F L j =
      kernelComparison (L.dFrom j) F ≫
        (((F.mapHomologicalComplex c).obj L).kernelDFromIsoCycles j).hom := by
  simp only [cycleCoefficientComparison, ← Category.assoc, ← F.map_comp,
    Iso.hom_inv_id, Functor.map_id, Category.id_comp]

/-- Preservation of this specific outgoing kernel earns the cycle isomorphism. -/
def cycleCoefficientIso (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F] :
    F.obj (L.cycles j) ≅ ((F.mapHomologicalComplex c).obj L).cycles j :=
  F.mapIso (L.kernelDFromIsoCycles j).symm ≪≫
    PreservesKernel.iso F (L.dFrom j) ≪≫
    ((F.mapHomologicalComplex c).obj L).kernelDFromIsoCycles j

@[simp] theorem cycleCoefficientIso_hom (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F] :
    (cycleCoefficientIso F L j).hom = cycleCoefficientComparison F L j := by
  simp only [cycleCoefficientIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, PreservesKernel.iso_hom, cycleCoefficientComparison, Category.assoc]

@[reassoc (attr := simp)]
theorem cycleCoefficientIso_hom_iCycles (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F] :
    (cycleCoefficientIso F L j).hom ≫ ((F.mapHomologicalComplex c).obj L).iCycles j =
      F.map (L.iCycles j) := by
  rw [cycleCoefficientIso_hom, cycleCoefficientComparison_iCycles]

@[reassoc (attr := simp)]
theorem cycleCoefficientIso_inv_map_iCycles (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F] :
    (cycleCoefficientIso F L j).inv ≫ F.map (L.iCycles j) =
      ((F.mapHomologicalComplex c).obj L).iCycles j := by
  rw [← cycleCoefficientIso_hom_iCycles, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- The isomorphism retains the same actual map naturality as the raw comparison. -/
@[reassoc]
theorem cycleCoefficientIso_naturality {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F]
    [PreservesLimit (parallelPair (L'.dFrom j) 0) F] :
    F.map (cyclesMap f j) ≫ (cycleCoefficientIso F L' j).hom =
      (cycleCoefficientIso F L j).hom ≫ cyclesMap ((F.mapHomologicalComplex c).map f) j := by
  simpa only [cycleCoefficientIso_hom] using cycleCoefficientComparison_naturality F f j

/-- Finite-limit preservation supplies every kernel needed by the natural cycle isomorphism. -/
def cycleCoefficientNatIso [PreservesFiniteLimits F] (c : ComplexShape ι) (j : ι) :
    cyclesFunctor C c j ⋙ F ≅ F.mapHomologicalComplex c ⋙ cyclesFunctor D c j :=
  NatIso.ofComponents (fun L => cycleCoefficientIso F L j)
    (fun f => cycleCoefficientIso_naturality F f j)

section CoefficientNaturality

variable {F} {G : C ⥤ D} [G.Additive]

/-- The actual coefficient transformation commutes with cycle comparison. -/
@[reassoc]
theorem cycleCoefficientComparison_coefficient_naturality (α : F ⟶ G)
    (L : HomologicalComplex C c) (j : ι) :
    α.app (L.cycles j) ≫ cycleCoefficientComparison G L j =
      cycleCoefficientComparison F L j ≫
        cyclesMap ((NatTrans.mapHomologicalComplex α c).app L) j := by
  apply (cancel_mono (((G.mapHomologicalComplex c).obj L).iCycles j)).1
  simp only [Category.assoc, cycleCoefficientComparison_iCycles, cyclesMap_i,
    cycleCoefficientComparison_iCycles_assoc]
  exact (α.naturality (L.iCycles j)).symm

end CoefficientNaturality

section Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (G : D ⥤ E) [G.Additive]

/-- Raw cycle comparisons compose through the native complex-composition chart. -/
@[reassoc]
theorem cycleCoefficientComparison_comp (L : HomologicalComplex C c) (j : ι) :
    G.map (cycleCoefficientComparison F L j) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj L) j ≫
        cyclesMap (coefficientComplexCompIso F G L).hom j =
      cycleCoefficientComparison (F ⋙ G) L j := by
  apply (cancel_mono ((((F ⋙ G).mapHomologicalComplex c).obj L).iCycles j)).1
  simp only [Category.assoc, cyclesMap_i, coefficientComplexCompIso_hom_f,
    Category.comp_id, cycleCoefficientComparison_iCycles,
    cycleCoefficientComparison_iCycles_assoc]
  rw [← G.map_comp, cycleCoefficientComparison_iCycles]
  rfl

end Composition

/-- The raw identity comparison agrees with the original cycles through the native chart. -/
@[reassoc]
theorem cycleCoefficientComparison_id (L : HomologicalComplex C c) (j : ι) :
    cycleCoefficientComparison (𝟭 C) L j ≫
        cyclesMap ((Functor.mapHomologicalComplexIdIso C c).app L).hom j =
      𝟙 (L.cycles j) := by
  apply (cancel_mono (L.iCycles j)).1
  rw [Category.assoc, cyclesMap_i]
  change cycleCoefficientComparison (𝟭 C) L j ≫
    (((𝟭 C).mapHomologicalComplex c).obj L).iCycles j ≫ 𝟙 _ = _
  rw [Category.comp_id, cycleCoefficientComparison_iCycles, Category.id_comp]
  rfl

end HomologicalComplex

end
