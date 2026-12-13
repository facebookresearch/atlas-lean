/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.PositiveStageKernelQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Exact boundary sequences and criteria for finite and infinity quotient maps

The native cokernel sequence of each positive-stage projection kernel is
short exact, and full spectral-sequence morphisms give its actual diagram.
The genuine infinity boundary inclusion has the same native short exact
sequence. Its quotient map is monic exactly when mapped cycles reflect the
target boundary, expressed as exactness of the original boundary and mapped
quotient sequence. Epimorphic cycle maps suffice for epimorphic quotients;
epimorphic boundary maps together with monomorphic cycle maps suffice for
monomorphic quotients. These sufficient conditions are not converse claims
about all page components or about full spectral-sequence morphisms.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence

open CategoryTheory Limits HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {S T U : SpectralSequence C c r₀}

/-- The actual positive finite quotient belongs to its native kernel-cokernel sequence. -/
def positiveBoundaryQuotientSequence (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    ShortComplex C := ShortComplex.cokernelSequence (kernel.ι (initialPageStage S i (k + 1)).proj)

theorem positiveBoundaryQuotientSequence_shortExact (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    (positiveBoundaryQuotientSequence S i k).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance

/-- The finite diagram retains the original kernel, stage and quotient maps. -/
def positiveBoundaryQuotientSequenceMap (φ : S ⟶ T) (i : κ) (k : ℕ) :
    positiveBoundaryQuotientSequence S i k ⟶ positiveBoundaryQuotientSequence T i k where
  τ₁ := positiveStageBoundaryKernelMap φ i k
  τ₂ := (initialPageStageMap φ i (k + 1)).hom
  τ₃ := positiveStageKernelQuotientMap φ i k
  comm₁₂ := positiveStageBoundaryKernelMap_ι φ i k
  comm₂₃ := (positiveStageKernelQuotientMap_π φ i k).symm

/-- Epimorphic actual stage maps give epimorphic finite quotient maps. -/
theorem epi_positiveQuotient_of_epi_stage (φ : S ⟶ T) (i : κ) (k : ℕ)
    [Epi (initialPageStageMap φ i (k + 1)).hom] : Epi (positiveStageKernelQuotientMap φ i k) := by
  exact epi_of_epi_fac (positiveStageKernelQuotientMap_π φ i k)

/-- The native four lemma gives a sufficient finite-boundary reflection condition. -/
theorem mono_positiveQuotient_of_epi_boundary_mono_stage (φ : S ⟶ T) (i : κ) (k : ℕ)
    [Epi (positiveStageBoundaryKernelMap φ i k)] [Mono (initialPageStageMap φ i (k + 1)).hom] :
    Mono (positiveStageKernelQuotientMap φ i k) :=
  ShortComplex.mono_of_epi_of_epi_of_mono (positiveBoundaryQuotientSequenceMap φ i k)
    (positiveBoundaryQuotientSequence_shortExact T i k).exact
    inferInstance inferInstance inferInstance

/-- Exactness here asserts that a stage element mapped to a target boundary was a source boundary. -/
def positiveBoundaryReflectionSequence (φ : S ⟶ T) (i : κ) (k : ℕ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (initialPageStage S i (k + 1)).proj)
    ((initialPageStageMap φ i (k + 1)).hom ≫
      cokernel.π (kernel.ι (initialPageStage T i (k + 1)).proj)) (by
      rw [← Category.assoc, ← positiveStageBoundaryKernelMap_ι,
        Category.assoc, cokernel.condition, comp_zero])

/-- Finite quotient monicity is exactly original-boundary reflection, without a stronger premise. -/
theorem mono_positiveQuotient_iff_boundary_reflection (φ : S ⟶ T) (i : κ) (k : ℕ) :
    Mono (positiveStageKernelQuotientMap φ i k) ↔ (positiveBoundaryReflectionSequence φ i k).Exact := by
  simpa only [positiveBoundaryReflectionSequence, positiveStageKernelQuotientMap, cokernel.map]
    using (ShortComplex.exact_iff_mono_cokernel_desc (positiveBoundaryReflectionSequence φ i k)).symm

/-- The finite quotient criterion concerns its actual current-page component. -/
theorem mono_positiveQuotient_iff_page (φ : S ⟶ T) (i : κ) (k : ℕ) :
    Mono (positiveStageKernelQuotientMap φ i k) ↔
      Mono ((φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i) := by
  let χS := initialPageStageKernelQuotientIso S i (k + 1)
  let χT := initialPageStageKernelQuotientIso T i (k + 1)
  have hmap : positiveStageKernelQuotientMap φ i k = χS.hom ≫
      (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i ≫ χT.inv := by
    apply (cancel_mono χT.hom).1
    simp only [Category.assoc, positiveStageKernelQuotientMap_chart,
      Iso.inv_hom_id, Category.comp_id]
  have hpage : (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i =
      χS.inv ≫ positiveStageKernelQuotientMap φ i k ≫ χT.hom := by
    rw [positiveStageKernelQuotientMap_chart, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    letI := h
    rw [hpage]
    infer_instance
  · intro h
    letI := h
    rw [hmap]
    infer_instance

/-- The same original page-chart calculation gives the epimorphism criterion. -/
theorem epi_positiveQuotient_iff_page (φ : S ⟶ T) (i : κ) (k : ℕ) :
    Epi (positiveStageKernelQuotientMap φ i k) ↔
      Epi ((φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i) := by
  let χS := initialPageStageKernelQuotientIso S i (k + 1)
  let χT := initialPageStageKernelQuotientIso T i (k + 1)
  have hmap : positiveStageKernelQuotientMap φ i k = χS.hom ≫
      (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i ≫ χT.inv := by
    apply (cancel_mono χT.hom).1
    simp only [Category.assoc, positiveStageKernelQuotientMap_chart,
      Iso.inv_hom_id, Category.comp_id]
  have hpage : (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i =
      χS.inv ≫ positiveStageKernelQuotientMap φ i k ≫ χT.hom := by
    rw [positiveStageKernelQuotientMap_chart, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    letI := h
    rw [hpage]
    infer_instance
  · intro h
    letI := h
    rw [hmap]
    infer_instance

/-- Surjectivity modulo boundaries is joint surjectivity of cycles and boundaries. -/
theorem epi_comp_cokernel_iff_epi_coverage {A X Y : C} (f : A ⟶ Y) (m : X ⟶ Y) :
    Epi (m ≫ cokernel.π f) ↔ Epi (biprod.desc m f) := by
  constructor
  · intro h
    letI := h
    apply Preadditive.epi_of_cancel_zero
    intro R g hg
    have hm : m ≫ g = 0 := by
      have t := congrArg (fun u => biprod.inl ≫ u) hg
      simpa only [Category.assoc, biprod.inl_desc_assoc, comp_zero] using t
    have hf : f ≫ g = 0 := by
      have t := congrArg (fun u => biprod.inr ≫ u) hg
      simpa only [Category.assoc, biprod.inr_desc_assoc, comp_zero] using t
    let d := cokernel.desc f g hf
    have hd : (m ≫ cokernel.π f) ≫ d = 0 := by
      rw [Category.assoc, cokernel.π_desc, hm]
    have hd0 : d = 0 := (cancel_epi (m ≫ cokernel.π f)).1 (by simpa only [comp_zero] using hd)
    rw [← cokernel.π_desc f g hf, hd0, comp_zero]
  · intro h
    letI := h
    apply Preadditive.epi_of_cancel_zero
    intro R g hg
    have ht : biprod.desc m f ≫ (cokernel.π f ≫ g) = 0 := by
      apply biprod.hom_ext'
      · simpa only [Category.assoc, biprod.inl_desc_assoc, comp_zero] using hg
      · simp only [Category.assoc, biprod.inr_desc_assoc, cokernel.condition_assoc, comp_zero, zero_comp]
    have hπ : cokernel.π f ≫ g = 0 :=
      (cancel_epi (biprod.desc m f)).1 (by simpa only [comp_zero] using ht)
    exact (cancel_epi (cokernel.π f)).1 (by simpa only [comp_zero] using hπ)

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The native infinity quotient belongs to the original boundary-cycle exact sequence. -/
def infinityBoundaryQuotientSequence (S : SpectralSequence C c r₀) (i : κ) : ShortComplex C :=
  ShortComplex.cokernelSequence (Subobject.ofLE (initialPageBoundariesInfinity S i)
    (initialPageCyclesInfinity S i) (initialPageBoundariesInfinity_le_cycles S i))

theorem infinityBoundaryQuotientSequence_shortExact (S : SpectralSequence C c r₀) (i : κ) :
    (infinityBoundaryQuotientSequence S i).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance

/-- The infinity diagram uses the already-published genuine boundary, cycle and quotient maps. -/
def infinityBoundaryQuotientSequenceMap (φ : S ⟶ T) (i : κ) :
    infinityBoundaryQuotientSequence S i ⟶ infinityBoundaryQuotientSequence T i where
  τ₁ := initialPageBoundariesInfinityMap φ i
  τ₂ := initialPageCyclesInfinityMap φ i
  τ₃ := initialPageInfinityMap φ i
  comm₁₂ := by
    apply (cancel_mono (initialPageCyclesInfinity T i).arrow).1
    simp only [Category.assoc, initialPageBoundariesInfinityMap_arrow,
      initialPageCyclesInfinityMap_arrow, Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc]
  comm₂₃ := (initialPageInfinityMap_π φ i).symm

/-- Epimorphic genuine cycle maps suffice; no inverse-limit epimorphism claim is inferred. -/
theorem epi_infinityQuotient_of_epi_cycles (φ : S ⟶ T) (i : κ)
    [Epi (initialPageCyclesInfinityMap φ i)] : Epi (initialPageInfinityMap φ i) := by
  exact epi_of_epi_fac (initialPageInfinityMap_π φ i)

/-- Coverage of target cycles by mapped source cycles and target boundaries. -/
def infinityCycleBoundaryCoverageMap (φ : S ⟶ T) (i : κ) :
    (initialPageCyclesInfinity S i : C) ⊞ (initialPageBoundariesInfinity T i : C) ⟶
      (initialPageCyclesInfinity T i : C) :=
  biprod.desc (initialPageCyclesInfinityMap φ i)
    (Subobject.ofLE (initialPageBoundariesInfinity T i) (initialPageCyclesInfinity T i)
      (initialPageBoundariesInfinity_le_cycles T i))

/-- Infinity quotient epimorphy is exactly target-cycle coverage modulo its actual boundaries. -/
theorem epi_infinityQuotient_iff_cycle_boundary_coverage (φ : S ⟶ T) (i : κ) :
    Epi (initialPageInfinityMap φ i) ↔ Epi (infinityCycleBoundaryCoverageMap φ i) := by
  rw [infinityCycleBoundaryCoverageMap, ← epi_comp_cokernel_iff_epi_coverage]
  constructor
  · intro h
    letI := h
    rw [← initialPageInfinityMap_π]
    infer_instance
  · intro h
    letI := h
    exact epi_of_epi_fac (initialPageInfinityMap_π φ i)

/-- Epimorphic boundary maps and monomorphic cycle maps suffice for quotient monicity. -/
theorem mono_infinityQuotient_of_epi_boundaries_mono_cycles (φ : S ⟶ T) (i : κ)
    [Epi (initialPageBoundariesInfinityMap φ i)] [Mono (initialPageCyclesInfinityMap φ i)] :
    Mono (initialPageInfinityMap φ i) :=
  ShortComplex.mono_of_epi_of_epi_of_mono (infinityBoundaryQuotientSequenceMap φ i)
    (infinityBoundaryQuotientSequence_shortExact T i).exact
    inferInstance inferInstance inferInstance

/-- This exactness sequence detects original cycles whose image is a target infinity boundary. -/
def infinityBoundaryReflectionSequence (φ : S ⟶ T) (i : κ) : ShortComplex C :=
  ShortComplex.mk (Subobject.ofLE (initialPageBoundariesInfinity S i) (initialPageCyclesInfinity S i)
      (initialPageBoundariesInfinity_le_cycles S i))
    (initialPageCyclesInfinityMap φ i ≫ (infinityBoundaryQuotientSequence T i).g) (by
      rw [← Category.assoc, ← (infinityBoundaryQuotientSequenceMap φ i).comm₁₂,
        Category.assoc, (infinityBoundaryQuotientSequence T i).zero, comp_zero])

/-- Infinity quotient monicity is exactly boundary reflection for the actual source cycles. -/
theorem mono_infinityQuotient_iff_boundary_reflection (φ : S ⟶ T) (i : κ) :
    Mono (initialPageInfinityMap φ i) ↔ (infinityBoundaryReflectionSequence φ i).Exact := by
  simpa only [infinityBoundaryReflectionSequence, infinityBoundaryQuotientSequence,
    ShortComplex.cokernelSequence, initialPageInfinityMap, cokernel.map]
    using (ShortComplex.exact_iff_mono_cokernel_desc (infinityBoundaryReflectionSequence φ i)).symm

/-- Isomorphisms of the actual cycle and boundary maps give an infinity quotient isomorphism. -/
theorem isIso_infinityQuotient_of_isIso_boundaries_cycles (φ : S ⟶ T) (i : κ)
    [IsIso (initialPageBoundariesInfinityMap φ i)] [IsIso (initialPageCyclesInfinityMap φ i)] :
    IsIso (initialPageInfinityMap φ i) := by
  letI := epi_infinityQuotient_of_epi_cycles φ i
  letI := mono_infinityQuotient_of_epi_boundaries_mono_cycles φ i
  exact isIso_of_mono_of_epi _

/-- The published genuine boundary maps preserve identity through their original arrows. -/
theorem infinityBoundaryMap_id (S : SpectralSequence C c r₀) (i : κ) :
    initialPageBoundariesInfinityMap (𝟙 S) i = 𝟙 _ := by
  apply (cancel_mono (initialPageBoundariesInfinity S i).arrow).1
  simp only [initialPageBoundariesInfinityMap_arrow, id_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- Composition of genuine boundary maps is detected by the same initial-page inclusion. -/
theorem infinityBoundaryMap_comp (φ : S ⟶ T) (ψ : T ⟶ U) (i : κ) :
    initialPageBoundariesInfinityMap (φ ≫ ψ) i =
      initialPageBoundariesInfinityMap φ i ≫ initialPageBoundariesInfinityMap ψ i := by
  apply (cancel_mono (initialPageBoundariesInfinity U i).arrow).1
  simp only [Category.assoc, initialPageBoundariesInfinityMap_arrow,
    initialPageBoundariesInfinityMap_arrow_assoc, comp_hom, HomologicalComplex.comp_f]

theorem infinityBoundaryQuotientSequenceMap_id (S : SpectralSequence C c r₀) (i : κ) :
    infinityBoundaryQuotientSequenceMap (𝟙 S) i = 𝟙 _ := by
  ext <;> simp [infinityBoundaryQuotientSequenceMap, infinityBoundaryMap_id,
    initialPageCyclesInfinityMap_id, initialPageInfinityMap_id]

theorem infinityBoundaryQuotientSequenceMap_comp (φ : S ⟶ T) (ψ : T ⟶ U) (i : κ) :
    infinityBoundaryQuotientSequenceMap (φ ≫ ψ) i =
      infinityBoundaryQuotientSequenceMap φ i ≫ infinityBoundaryQuotientSequenceMap ψ i := by
  ext <;> simp [infinityBoundaryQuotientSequenceMap, infinityBoundaryMap_comp,
    initialPageCyclesInfinityMap_comp, initialPageInfinityMap_comp]

/-- Genuine boundary-cycle-quotient short exact sequences are functorial in full morphisms. -/
def infinityBoundaryQuotientSequenceFunctor (C : Type u) [Category.{v} C] [Abelian C]
    [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (c : ℤ → ComplexShape κ) (r₀ : ℤ) (i : κ) : SpectralSequence C c r₀ ⥤ ShortComplex C where
  obj S := infinityBoundaryQuotientSequence S i
  map φ := infinityBoundaryQuotientSequenceMap φ i
  map_id S := infinityBoundaryQuotientSequenceMap_id S i
  map_comp φ ψ := infinityBoundaryQuotientSequenceMap_comp φ ψ i

end CategoryTheory.SpectralSequence
