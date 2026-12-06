/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CycleCoefficientComparisons
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The actual cycles--term--outgoing-image sequence for any shape

The sequence uses the native cycle inclusion and image projection. Coefficient
transport is an isomorphism of these actual short complexes, earned separately
from outgoing-kernel preservation and the mapped image's mono/epi factorization.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The native outgoing short complex exists without a successor relation. -/
def outgoingCycleBoundarySequence (L : HomologicalComplex C c) (j : ι) :
    ShortComplex C :=
  ShortComplex.mk (L.iCycles j) (factorThruImage (L.dFrom j)) (by
    apply (cancel_mono (image.ι (L.dFrom j))).1
    rw [Category.assoc, image.fac, zero_comp]
    exact L.iCycles_d j _)

/-- Native image and kernel universality makes the actual sequence short exact. -/
theorem outgoingCycleBoundarySequence_shortExact (L : HomologicalComplex C c) (j : ι) :
    (outgoingCycleBoundarySequence L j).ShortExact := by
  let S := outgoingCycleBoundarySequence L j
  letI : Mono S.f := by change Mono (L.iCycles j); infer_instance
  letI : Epi S.g := by change Epi (factorThruImage (L.dFrom j)); infer_instance
  have hKernel : IsLimit (KernelFork.ofι S.f S.zero) := by
    dsimp only [S, outgoingCycleBoundarySequence]
    exact isKernelOfComp (image.ι (L.dFrom j)) (L.dFrom j)
      (L.cyclesIsKernel j _ rfl) S.zero (image.fac (L.dFrom j))
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S hKernel) inferInstance inferInstance

/-- The map of actual outgoing sequences induced by a complex map. -/
def outgoingCycleBoundaryMap {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    outgoingCycleBoundarySequence L j ⟶ outgoingCycleBoundarySequence L' j where
  τ₁ := cyclesMap f j
  τ₂ := f.f j
  τ₃ := boundaryFromMap f j
  comm₁₂ := cyclesMap_i f j
  comm₂₃ := (factor_boundaryFromMap f j).symm

/-- All original coordinates form a functor into short complexes. -/
def outgoingCycleBoundaryFunctor (C : Type uC) [Category.{vC} C] [Abelian C]
    (c : ComplexShape ι) (j : ι) : HomologicalComplex C c ⥤ ShortComplex C where
  obj L := outgoingCycleBoundarySequence L j
  map f := outgoingCycleBoundaryMap f j
  map_id L := by
    ext <;> simp [outgoingCycleBoundaryMap, outgoingCycleBoundarySequence]
  map_comp f g := by
    ext <;> simp [outgoingCycleBoundaryMap, outgoingCycleBoundarySequence,
      cyclesMap_comp, boundaryFromMap_comp]

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Actual kernel and image preservation give the full three-coordinate transport. -/
def outgoingCycleBoundaryCoefficientIso (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F]
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    (outgoingCycleBoundarySequence L j).map F ≅
      outgoingCycleBoundarySequence ((F.mapHomologicalComplex c).obj L) j :=
  ShortComplex.isoMk (cycleCoefficientIso F L j) (Iso.refl _)
    (boundaryCoefficientIso F L j)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      cycleCoefficientIso_hom_iCycles F L j)
    (by simpa only [Iso.refl_hom, Category.id_comp] using
      (map_factor_boundaryCoefficientIso F L j).symm)

@[simp] theorem outgoingCycleBoundaryCoefficientIso_τ₁ (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F]
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    (outgoingCycleBoundaryCoefficientIso F L j).hom.τ₁ = (cycleCoefficientIso F L j).hom := rfl

@[simp] theorem outgoingCycleBoundaryCoefficientIso_τ₂ (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F]
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    (outgoingCycleBoundaryCoefficientIso F L j).hom.τ₂ = 𝟙 (F.obj (L.X j)) := rfl

@[simp] theorem outgoingCycleBoundaryCoefficientIso_τ₃ (L : HomologicalComplex C c) (j : ι)
    [PreservesLimit (parallelPair (L.dFrom j) 0) F]
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    (outgoingCycleBoundaryCoefficientIso F L j).hom.τ₃ = (boundaryCoefficientIso F L j).hom := rfl

/-- The full coefficient transport commutes with the actual three maps. -/
@[reassoc]
theorem outgoingCycleBoundaryCoefficientIso_naturality
    [PreservesFiniteLimits F] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    {L L' : HomologicalComplex C c} (f : L ⟶ L') (j : ι) :
    F.mapShortComplex.map (outgoingCycleBoundaryMap f j) ≫
        (outgoingCycleBoundaryCoefficientIso F L' j).hom =
      (outgoingCycleBoundaryCoefficientIso F L j).hom ≫
        outgoingCycleBoundaryMap ((F.mapHomologicalComplex c).map f) j := by
  ext
  · exact cycleCoefficientIso_naturality F f j
  · simp [outgoingCycleBoundaryMap]
  · exact boundaryCoefficientIso_naturality F f j

/-- The natural short-complex transport follows from actual preservation, not an output premise. -/
def outgoingCycleBoundaryCoefficientNatIso
    [PreservesFiniteLimits F] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (c : ComplexShape ι) (j : ι) :
    outgoingCycleBoundaryFunctor C c j ⋙ F.mapShortComplex ≅
      F.mapHomologicalComplex c ⋙ outgoingCycleBoundaryFunctor D c j :=
  NatIso.ofComponents (fun L => outgoingCycleBoundaryCoefficientIso F L j)
    (fun f => outgoingCycleBoundaryCoefficientIso_naturality F f j)

end Coefficients

end HomologicalComplex

end
