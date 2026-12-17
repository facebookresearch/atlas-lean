/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.InitialPageFiniteCycles
public import MathlibExt.Algebra.Homology.ResolutionProductTailIntervalBoundary

/-!
# recursive finite cycles in physical product-tail cohomology

Integer endpoint isomorphisms retain the one-layer interval.
The finite-stage comparison followed by the original
interval-kernel comparison identifies each recursive stage with the
physical finite connecting kernel, preserving its first-page inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject CategoryTheory.SpectralSequence
open CategoryTheory.Abelian.SpectralObject.InitialPageFiniteCycles HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

local notation "X" => K.dualResolutionTailSpectralObject
local notation "S" => K.dualResolutionTailSpectralSequence

private def middleIndexIso (p : ℤ) :
    ((-p - 1 : ℤ) : EInt) ≅ ((-(p + 1) : ℤ) : EInt) :=
  eqToIso (by congr 1; omega)

private def middleIntervalIso (p : ℤ) :
    mk₁ (middleArrow p) ≅
      mk₁ (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega)) :=
  isoMk₁ (middleIndexIso p) (Iso.refl _) (Subsingleton.elim _ _)

/-- The first-page physical comparison is built from the first-page
map, the explicit integer endpoint change, and the interval chart. -/
def finiteStageFirstLayerIso (p q : ℤ) : (S.page 1 le_rfl).X (p, q) ≅ (layer K p).homology (p + q) := by
  exact X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
      ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl ≪≫
    (X.H (p + q)).mapIso (middleIntervalIso p) ≪≫
      K.dualResolutionTailIntervalHomologyIso p (p + 1) (p + q) (by omega)

private theorem firstPageIndexComposition (p q : ℤ) {i j z : EInt}
    (hij : i = j) (hi : i = coreE₁DecreasingCohomological.i₁ (p, q))
    (hj : j = coreE₁DecreasingCohomological.i₁ (p, q))
    (hz : z = coreE₁DecreasingCohomological.i₂ (p, q)) :
    X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        i z hi hz (p + q) rfl ≪≫
      (X.H (p + q)).mapIso
        (isoMk₁ (eqToIso hij) (Iso.refl z) (Subsingleton.elim _ _)) =
      X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        j z hj hz (p + q) rfl := by
  subst j
  have h : isoMk₁ (eqToIso (rfl : i = i)) (Iso.refl z) (Subsingleton.elim _ _) =
      Iso.refl (mk₁ (homOfLE (coreE₁DecreasingCohomological.le₁₂' (p, q) hi hz))) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  rw [h, Functor.mapIso_refl, Iso.trans_refl]

/-- Explicit integer reindexing agrees with the physical first-page
isomorphism, so none of its projection maps is replaced. -/
theorem finiteStageFirstLayerIso_eq_original (p q : ℤ) :
    finiteStageFirstLayerIso K p q = K.dualResolutionTailSpectralSequenceE1PhysicalIso p q := by
  have h := firstPageIndexComposition K p q
    (show ((-p - 1 : ℤ) : EInt) = ((-(p + 1) : ℤ) : EInt) by congr 1; omega)
    rfl (by congr 1; omega) rfl
  dsimp only [finiteStageFirstLayerIso, dualResolutionTailSpectralSequenceE1PhysicalIso]
  rw [← Iso.trans_assoc]
  exact congrArg (fun e => e ≪≫
    K.dualResolutionTailIntervalHomologyIso p (p + 1) (p + q) (by omega)) h

private def leftIndexIso (p : ℤ) (k : ℕ) :
    cycleLeftIndex p k ≅ ((-(p + 1 + (k : ℤ)) : ℤ) : EInt) :=
  eqToIso (by
    cases k <;> dsimp [cycleLeftIndex]
    all_goals congr 1 <;> omega)

private def leftIntervalIso (p : ℤ) (k : ℕ) :
    mk₁ (cycleLeftArrow p k) ≅
      mk₁ (homOfLE (show ((-(p + 1 + (k : ℤ)) : ℤ) : EInt) ≤
        ((-(p + 1) : ℤ) : EInt) by simp; omega)) :=
  isoMk₁ (leftIndexIso p k) (middleIndexIso p) (Subsingleton.elim _ _)

private def cycleIndexIso (p q : ℤ) (k : ℕ) :
    X.cycles (cycleLeftArrow p k) (middleArrow p) (p + q) ≅
      X.cycles
        (homOfLE (show ((-(p + 1 + (k : ℤ)) : ℤ) : EInt) ≤
          ((-(p + 1) : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega))
        (p + q) :=
  kernel.mapIso _ _ ((X.H (p + q)).mapIso (middleIntervalIso p))
    ((X.H (p + q + 1)).mapIso (leftIntervalIso p k))
    (by exact (X.δ_naturality _ _ _ _ (leftIntervalIso p k).hom
      (middleIntervalIso p).hom (p + q) (p + q + 1) (by cat_disch) (by omega)).symm)

@[reassoc]
private theorem cycleIndexIso_ι (p q : ℤ) (k : ℕ) :
    (cycleIndexIso K p q k).hom ≫
      X.iCycles
        (homOfLE (show ((-(p + 1 + (k : ℤ)) : ℤ) : EInt) ≤
          ((-(p + 1) : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega))
        (p + q) =
      X.iCycles (cycleLeftArrow p k) (middleArrow p) (p + q) ≫
        ((X.H (p + q)).mapIso (middleIntervalIso p)).hom :=
  kernel.lift_ι _ _ _

/-- The recursive finite stage computes the physical
finite connecting kernel, with all integer resolution endpoints retained. -/
def finiteStagePhysicalKernelIso (p q : ℤ) (k : ℕ) :
    (initialPageStage S (p, q) k).obj ≅
      kernel (physicalTriangleConnecting K p (p + 1) (p + 1 + (k : ℤ)) (p + q)
        (by omega) (by omega)) := by
  exact initialPageFiniteCycleIso X p q k ≪≫ cycleIndexIso K p q k ≪≫
    intervalCyclesPhysicalIso K p (p + 1) (p + 1 + (k : ℤ)) (p + q)
      (by omega) (by omega)

@[reassoc]
private theorem stage_to_native_layer (p q : ℤ) (k : ℕ) :
    (initialPageFiniteCycleIso X p q k).hom ≫
      X.iCycles (cycleLeftArrow p k) (middleArrow p) (p + q) =
      (initialPageStage S (p, q) k).incl ≫
        (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
          ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom := by
  apply (cancel_mono (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological
    (p, q) ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact initialPageFiniteCycleIso_inclusion X p q k

@[reassoc]
theorem finiteStagePhysicalKernelIso_ι (p q : ℤ) (k : ℕ) :
    (finiteStagePhysicalKernelIso K p q k).hom ≫
      kernel.ι (physicalTriangleConnecting K p (p + 1) (p + 1 + (k : ℤ)) (p + q)
        (by omega) (by omega)) =
      (initialPageStage S (p, q) k).incl ≫ (finiteStageFirstLayerIso K p q).hom := by
  simp only [finiteStagePhysicalKernelIso, Iso.trans_hom, Category.assoc,
    intervalCyclesPhysicalIso_ι]
  rw [cycleIndexIso_ι_assoc, stage_to_native_layer_assoc]
  simp only [finiteStageFirstLayerIso, Iso.trans_hom, Category.assoc]

/-- The recursive cycle subobject, in the physical first layer,
is exactly the finite quotient connecting kernel. -/
theorem finiteStageCycleSubobject_physical (p q : ℤ) (k : ℕ) :
    (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
      (initialPageCycleSubobject S (p, q) k) =
      Subobject.mk (kernel.ι
        (physicalTriangleConnecting K p (p + 1) (p + 1 + (k : ℤ)) (p + q)
          (by omega) (by omega))) := by
  letI := (initialPageStage S (p, q) k).mono_incl
  rw [initialPageCycleSubobject, Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (finiteStagePhysicalKernelIso K p q k)
    (finiteStagePhysicalKernelIso_ι K p q k)

/-- Every positive recursive stage is the kernel detected by the original
finite next-tail quotient projection, with the same total degree `p+q`. -/
theorem finiteStageCycleSubobject_succ_kernel (p q : ℤ) (r : ℕ) :
    (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
      (initialPageCycleSubobject S (p, q) (r + 1)) =
      Subobject.mk (kernel.ι (connecting K p (p + q) ≫ homologyMap (cokernel.π
        (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega)))
        (p + q + 1))) := by
  rw [finiteStageCycleSubobject_physical]
  have h : p + 1 + ((r + 1 : ℕ) : ℤ) = (p + 1) + 1 + (r : ℤ) := by omega
  simp only [h, physicalConnecting_finiteProjection]

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
