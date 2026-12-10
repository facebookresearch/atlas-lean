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

public import MathlibExt.Algebra.Homology.ResolutionProductTailWeakObstructionExact
public import MathlibExt.Algebra.Homology.ResolutionTailFullIntervalBoundary
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Descent of the actual infinite-boundary quotient

Every finite boundary of the original product-tail spectral sequence is an
actual first-layer cycle. This follows from the native `πE`/`ιE` factorization,
and passes to the genuine union of the same finite boundary subobjects.

Quotienting the actual inverse-cycle obstruction sequence by these same
infinite boundaries gives a short exact sequence with the genuine native
infinity page as its middle object. Its first object is the quotient of the
physical actual cycles by those boundaries. No identification of that first
object with a filtration grade is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} [Category ι] (X : SpectralObject C ι)
  {i₀ i₁ i₂ i₃ j₀ : ι} (f : i₀ ⟶ i₁) (g : i₁ ⟶ i₂) (h : i₂ ⟶ i₃)
  (f₀ : j₀ ⟶ i₁) (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- A boundary of a finite page is a cycle for any earlier left endpoint.
The same middle interval and the original page projection are retained. -/
theorem πE_zero_iCycles_δ {A : C} (k : A ⟶ X.cycles f g n₁)
    (hk : k ≫ X.πE f g h n₀ n₁ n₂ hn₁ hn₂ = 0) :
    k ≫ X.iCycles f g n₁ ≫ X.δ f₀ g n₁ n₂ hn₂ = 0 := by
  calc
    k ≫ X.iCycles f g n₁ ≫ X.δ f₀ g n₁ n₂ hn₂ =
        k ≫ (X.iCycles f g n₁ ≫ X.pOpcycles g h n₁) ≫
          X.δFromOpcycles f₀ g h n₁ n₂ hn₂ := by
      simp only [Category.assoc, pOpcycles_δFromOpcycles]
    _ = k ≫ (X.πE f g h n₀ n₁ n₂ hn₁ hn₂ ≫
          X.ιE f g h n₀ n₁ n₂ hn₁ hn₂) ≫
        X.δFromOpcycles f₀ g h n₁ n₂ hn₂ := by rw [πE_ιE]
    _ = 0 := by simp only [← Category.assoc, hk, zero_comp]

end CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  [K.HasTotal (.down ℤ)] [HasCountableProducts D] [CountableAB4Star D]

/-- Every original finite boundary, transported through the original first
page comparison, lies in the actual physical first-layer cycle kernel. -/
theorem dualResolutionFiniteBoundaryConnecting_zero (p q : ℤ) (k : ℕ) :
    kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
        (K.dualResolutionFiniteCycleStage p q k).incl ≫
          (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom ≫
            K.dualResolutionTailFirstLayerConnecting p (p + q) = 0 := by
  let X := K.dualResolutionTailSpectralObject
  let n := p + q
  let f := homOfLE (show ((-p - 1 - (k : ℤ) : ℤ) : EInt) ≤
    ((-p - 1 : ℤ) : EInt) by simp <;> omega)
  let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let f₀ := homOfLE (show (⊥ : EInt) ≤ ((-p - 1 : ℤ) : EInt) from bot_le)
  let z := kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj
  have hz : z ≫ X.πE f g h (n - 1) n (n + 1) (by omega) rfl = 0 := by
    let e := X.spectralSequencePageXIso
      CategoryTheory.Abelian.SpectralObject.coreE₁DecreasingCohomological
      (1 + (k : ℤ)) (by omega) (p, q)
      ((-p - 1 - (k : ℤ) : ℤ) : EInt) ((-p - 1 : ℤ) : EInt)
      ((-p : ℤ) : EInt) ((-p + (k : ℤ) : ℤ) : EInt)
      (by congr 1 <;> omega) rfl rfl (by congr 1 <;> omega)
      (n - 1) n (n + 1) rfl (by omega) rfl
    apply (cancel_mono e.inv).1
    simpa only [z, X, n, f, g, h, e, dualResolutionFiniteCycleStage,
      Category.assoc, zero_comp] using
        kernel.condition (K.dualResolutionFiniteCycleStage p q k).proj
  have hzero := X.πE_zero_iCycles_δ f g h f₀ (n - 1) n (n + 1)
    (by omega) rfl z hz
  have hcut : -(p + 1) = -p - 1 := by omega
  have hδ := K.dualResolutionBottomAdjacentConnecting p n
  simp only [hcut] at hδ
  dsimp only [dualResolutionFiniteCycleStage,
    dualResolutionTailSpectralSequenceE1PhysicalIso, Iso.trans_hom]
  simp only [hcut, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hδ]
  simpa only [X, n, f, g, f₀, hcut, Category.assoc, zero_comp] using
    congrArg (fun a => a ≫
      (K.dualResolutionTailBottomIntervalHomologyIso (p + 1) (n + 1)).hom) hzero

section InfiniteBoundaries

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]

/-- The actual infinite boundaries in physical first-layer cohomology. -/
def dualResolutionInitialBoundariesInfinityPhysical (p q : ℤ) :
    Subobject ((cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q)) :=
  Subobject.mk
    ((CategoryTheory.SpectralSequence.initialPageBoundariesInfinity
      K.dualResolutionTailSpectralSequence (p, q)).arrow ≫
        (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom)

/-- The genuine union of the same finite boundaries is included in the
physical actual-cycle kernel. No endpoint or page stability is used. -/
theorem dualResolutionInitialBoundariesInfinityPhysical_le_actual_cycles (p q : ℤ) :
    K.dualResolutionInitialBoundariesInfinityPhysical p q ≤
      Subobject.mk (kernel.ι (K.dualResolutionTailFirstLayerConnecting p (p + q))) := by
  have h : K.dualResolutionInitialBoundariesInfinityPhysical p q =
      ⨆ k : ℕ, Subobject.mk
        (kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
          (K.dualResolutionFiniteCycleStage p q k).incl ≫
            (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom) := by
    dsimp only [dualResolutionInitialBoundariesInfinityPhysical]
    rw [← Subobject.map_mk, Subobject.mk_arrow]
    exact K.dualResolutionInitialBoundariesInfinity_physical_kernels p q
  rw [h]
  apply iSup_le
  intro k
  exact Subobject.mk_le_mk_of_comm
    (kernel.lift _
      (kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
        (K.dualResolutionFiniteCycleStage p q k).incl ≫
          (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom)
      (K.dualResolutionFiniteBoundaryConnecting_zero p q k)) (kernel.lift_ι _ _ _)

/-- The same genuine infinite boundaries map into physical actual cycles. -/
def dualResolutionInitialBoundariesToActualCycles (p q : ℤ) :
    (CategoryTheory.SpectralSequence.initialPageBoundariesInfinity
      K.dualResolutionTailSpectralSequence (p, q) : D) ⟶
        kernel (K.dualResolutionTailFirstLayerConnecting p (p + q)) :=
  Subobject.ofMkLEMk _ _
    (K.dualResolutionInitialBoundariesInfinityPhysical_le_actual_cycles p q)

@[reassoc]
theorem dualResolutionInitialBoundariesToActualCycles_ι (p q : ℤ) :
    K.dualResolutionInitialBoundariesToActualCycles p q ≫
        kernel.ι (K.dualResolutionTailFirstLayerConnecting p (p + q)) =
      (CategoryTheory.SpectralSequence.initialPageBoundariesInfinity
        K.dualResolutionTailSpectralSequence (p, q)).arrow ≫
          (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom :=
  Subobject.ofMkLEMk_comp _

instance dualResolutionInitialBoundariesToActualCycles_mono (p q : ℤ) :
    Mono (K.dualResolutionInitialBoundariesToActualCycles p q) :=
  mono_of_mono_fac (K.dualResolutionInitialBoundariesToActualCycles_ι p q)

/-- The first quotient is the physical actual cycles modulo the same
genuine infinite boundaries. Its identification with a filtration grade
is a separate theorem, rather than an input to this definition. -/
def dualResolutionActualCyclesModuloInfiniteBoundaries (p q : ℤ) : D :=
  cokernel (K.dualResolutionInitialBoundariesToActualCycles p q)

/-- The actual-cycle inclusion from the retained obstruction sequence
preserves both physical kernel inclusions. -/
@[reassoc]
theorem dualResolutionTailInverseCycleAdjacentObstructionShortComplex_f_inclusion
    (p n : ℤ) :
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p n).f ≫
        kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p n) =
      kernel.ι (K.dualResolutionTailFirstLayerConnecting p n) := by
  dsimp only [dualResolutionTailInverseCycleAdjacentObstructionShortComplex,
    CategoryTheory.ShortComplex.InverseCycle.shortComplex]
  exact CategoryTheory.ShortComplex.InverseCycle.actualToInverse_ι _ _

/-- The genuine native infinite cycles agree with physical inverse cycles
through the original first-page inclusion, with no supplied graded iso. -/
def dualResolutionInitialCyclesInfinityInverseKernelIso (p q : ℤ) :
    (CategoryTheory.SpectralSequence.initialPageCyclesInfinity
      K.dualResolutionTailSpectralSequence (p, q) : D) ≅
        kernel (K.dualResolutionTailFirstLayerInverseConnecting p (p + q)) := by
  let Z := CategoryTheory.SpectralSequence.initialPageCyclesInfinity
    K.dualResolutionTailSpectralSequence (p, q)
  let f := (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom
  have h : Subobject.mk (Z.arrow ≫ f) =
      Subobject.mk (kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p (p + q))) := by
    rw [← Subobject.map_mk, Subobject.mk_arrow]
    exact K.dualResolutionInitialCyclesInfinity_physical_inverse_kernel p q
  exact Subobject.isoOfMkEqMk _ _ h

@[reassoc]
theorem dualResolutionInitialCyclesInfinityInverseKernelIso_ι (p q : ℤ) :
    (K.dualResolutionInitialCyclesInfinityInverseKernelIso p q).hom ≫
        kernel.ι (K.dualResolutionTailFirstLayerInverseConnecting p (p + q)) =
      (CategoryTheory.SpectralSequence.initialPageCyclesInfinity
        K.dualResolutionTailSpectralSequence (p, q)).arrow ≫
          (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom := by
  simp only [dualResolutionInitialCyclesInfinityInverseKernelIso,
    Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]

/-- Both occurrences of the same infinite-boundary object agree after
inclusion into the actual inverse-cycle kernel. -/
theorem dualResolutionInitialBoundariesInfinity_inverse_cycles (p q : ℤ) :
    Subobject.ofLE
        (CategoryTheory.SpectralSequence.initialPageBoundariesInfinity
          K.dualResolutionTailSpectralSequence (p, q))
        (CategoryTheory.SpectralSequence.initialPageCyclesInfinity
          K.dualResolutionTailSpectralSequence (p, q))
        (CategoryTheory.SpectralSequence.initialPageBoundariesInfinity_le_cycles
          K.dualResolutionTailSpectralSequence (p, q)) ≫
      (K.dualResolutionInitialCyclesInfinityInverseKernelIso p q).hom =
    K.dualResolutionInitialBoundariesToActualCycles p q ≫
      (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p (p + q)).f := by
  apply (cancel_mono (kernel.ι
    (K.dualResolutionTailFirstLayerInverseConnecting p (p + q)))).1
  simp only [Category.assoc, dualResolutionInitialCyclesInfinityInverseKernelIso_ι,
    dualResolutionTailInverseCycleAdjacentObstructionShortComplex_f_inclusion,
    dualResolutionInitialBoundariesToActualCycles_ι,
    Subobject.ofLE_arrow_assoc]

/-- The quotient of physical inverse cycles by these same infinite
boundaries is the genuine native infinity page of the unflipped sequence. -/
def dualResolutionInitialPageInfinityBoundaryDescentIso (p q : ℤ) :
    CategoryTheory.SpectralSequence.initialPageInfinity
        K.dualResolutionTailSpectralSequence (p, q) ≅
      cokernel (K.dualResolutionInitialBoundariesToActualCycles p q ≫
        (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p (p + q)).f) :=
  cokernel.mapIso _ _ (Iso.refl _)
    (K.dualResolutionInitialCyclesInfinityInverseKernelIso p q) (by
      simpa only [Iso.refl_hom, Category.id_comp] using
        K.dualResolutionInitialBoundariesInfinity_inverse_cycles p q)

/-- The actual infinity-page obstruction short complex after quotienting
the retained cycle sequence by the same genuine infinite boundaries. -/
def dualResolutionInitialPageInfinityObstructionShortComplex (p q : ℤ) :
    CategoryTheory.ShortComplex D := by
  let β := K.dualResolutionInitialBoundariesToActualCycles p q
  let c := (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p (p + q)).f
  let S := CategoryTheory.cokernelCompShortComplex β c
  let e := K.dualResolutionInitialPageInfinityBoundaryDescentIso p q
  let a := K.dualResolutionTailInverseCycleRawAdjacentObstructionCokernelIso p (p + q)
  exact CategoryTheory.ShortComplex.mk (S.f ≫ e.inv) (e.hom ≫ S.g ≫ a.hom) (by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, S.zero_assoc, zero_comp])

/-- The genuine infinity-page obstruction sequence is short exact.
No Milnor term or boundary quotient is collapsed. -/
theorem dualResolutionInitialPageInfinityObstructionShortComplex_shortExact
    (p q : ℤ) :
    (K.dualResolutionInitialPageInfinityObstructionShortComplex p q).ShortExact := by
  let β := K.dualResolutionInitialBoundariesToActualCycles p q
  let c := (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex p (p + q)).f
  letI : Mono c :=
    (K.dualResolutionTailInverseCycleAdjacentObstructionShortComplex_shortExact
      p (p + q)).mono_f
  let S := CategoryTheory.cokernelCompShortComplex β c
  let e := K.dualResolutionInitialPageInfinityBoundaryDescentIso p q
  let a := K.dualResolutionTailInverseCycleRawAdjacentObstructionCokernelIso p (p + q)
  let iso : S ≅ K.dualResolutionInitialPageInfinityObstructionShortComplex p q :=
    CategoryTheory.ShortComplex.isoMk (Iso.refl _) e.symm a
      (by simp only [dualResolutionInitialPageInfinityObstructionShortComplex,
        Iso.refl_hom, Category.id_comp, Iso.symm_hom])
      (by simp only [dualResolutionInitialPageInfinityObstructionShortComplex,
        Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc])
  exact CategoryTheory.ShortComplex.shortExact_of_iso iso
    (CategoryTheory.cokernelCompShortComplex_shortExact β c)

/-- The first object is the computed actual-cycle boundary quotient. -/
theorem dualResolutionInitialPageInfinityObstructionShortComplex_X₁ (p q : ℤ) :
    (K.dualResolutionInitialPageInfinityObstructionShortComplex p q).X₁ =
      K.dualResolutionActualCyclesModuloInfiniteBoundaries p q := rfl

/-- The middle object is the same genuine unbounded native infinity page. -/
theorem dualResolutionInitialPageInfinityObstructionShortComplex_X₂ (p q : ℤ) :
    (K.dualResolutionInitialPageInfinityObstructionShortComplex p q).X₂ =
      CategoryTheory.SpectralSequence.initialPageInfinity
        K.dualResolutionTailSpectralSequence (p, q) := rfl

/-- The last object is the same original adjacent-tail Milnor kernel. -/
theorem dualResolutionInitialPageInfinityObstructionShortComplex_X₃ (p q : ℤ) :
    (K.dualResolutionInitialPageInfinityObstructionShortComplex p q).X₃ =
      K.dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel p (p + q) := rfl

end InfiniteBoundaries

end HomologicalComplex₂
