/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundaryQuotientExactness
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# Native five-term defect sequences for boundary and quotient diagrams

The actual kernel and cokernel of a morphism between short exact complexes
give a native snake input. Its first five terms are exact; the connecting
map compares the quotient-map kernel with the boundary-map cokernel.
A monomorphic middle map gives a monomorphic connecting map, an epimorphic
middle map gives an epimorphic connecting map, and an invertible middle map
gives the corresponding kernel-cokernel isomorphism. Applied to finite or
genuine infinity boundary sequences, these conditions concern the actual
stage/cycle map, with no conclusion inferred from all-page properties.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {R₁ R₂ : ShortComplex C}

/-- All four rows and their universal properties are the actual native kernel/cokernel data. -/
def canonicalSnakeInput (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) : SnakeInput C where
  L₀ := kernel φ
  L₁ := R₁
  L₂ := R₂
  L₃ := cokernel φ
  v₀₁ := kernel.ι φ
  v₁₂ := φ
  v₂₃ := cokernel.π φ
  w₀₂ := kernel.condition φ
  w₁₃ := cokernel.condition φ
  h₀ := kernelIsKernel φ
  h₃ := cokernelIsCokernel φ
  L₁_exact := h₁.exact
  epi_L₁_g := h₁.epi_g
  L₂_exact := h₂.exact
  mono_L₂_f := h₂.mono_f

/-- The first five actual defect terms of the native snake sequence. -/
def canonicalSnakeFiveTerms (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    ComposableArrows C 4 :=
  let I := canonicalSnakeInput φ h₁ h₂
  ComposableArrows.mk₄ I.L₀.f I.L₀.g I.δ I.L₃.f

theorem canonicalSnakeFiveTerms_exact (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    (canonicalSnakeFiveTerms φ h₁ h₂).Exact :=
  ComposableArrows.exact_of_δ₀ (canonicalSnakeInput φ h₁ h₂).L₀_exact.exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀ (canonicalSnakeInput φ h₁ h₂).L₁'_exact.exact_toComposableArrows
      (canonicalSnakeInput φ h₁ h₂).L₂'_exact.exact_toComposableArrows)

/-- Projection of the diagram kernel gives the actual quotient-map kernel. -/
def canonicalSnakeKernelThirdIso (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    (canonicalSnakeInput φ h₁ h₂).L₀.X₃ ≅ kernel φ.τ₃ :=
  (canonicalSnakeInput φ h₁ h₂).h₀τ₃.conePointUniqueUpToIso (kernelIsKernel φ.τ₃)

/-- Projection of the diagram cokernel gives the actual boundary-map cokernel. -/
def canonicalSnakeCokernelFirstIso (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    (canonicalSnakeInput φ h₁ h₂).L₃.X₁ ≅ cokernel φ.τ₁ :=
  (canonicalSnakeInput φ h₁ h₂).h₃τ₁.coconePointUniqueUpToIso (cokernelIsCokernel φ.τ₁)

@[reassoc]
theorem canonicalSnakeKernelThirdIso_hom_ι (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    (canonicalSnakeKernelThirdIso φ h₁ h₂).hom ≫ kernel.ι φ.τ₃ =
      (canonicalSnakeInput φ h₁ h₂).v₀₁.τ₃ :=
  IsLimit.conePointUniqueUpToIso_hom_comp (canonicalSnakeInput φ h₁ h₂).h₀τ₃
    (kernelIsKernel φ.τ₃) WalkingParallelPair.zero

@[reassoc]
theorem canonicalSnakeCokernelFirstIso_π_hom (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    (canonicalSnakeInput φ h₁ h₂).v₂₃.τ₁ ≫ (canonicalSnakeCokernelFirstIso φ h₁ h₂).hom =
      cokernel.π φ.τ₁ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (canonicalSnakeInput φ h₁ h₂).h₃τ₁
    (cokernelIsCokernel φ.τ₁) WalkingParallelPair.one

/-- The connecting map uses native defect charts, not an assumed comparison. -/
def canonicalSnakeConnecting (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    kernel φ.τ₃ ⟶ cokernel φ.τ₁ :=
  (canonicalSnakeKernelThirdIso φ h₁ h₂).inv ≫ (canonicalSnakeInput φ h₁ h₂).δ ≫
    (canonicalSnakeCokernelFirstIso φ h₁ h₂).hom

/-- The actual lift formula retains the original two row maps and cokernel projection. -/
theorem canonicalSnakeConnecting_eq (φ : R₁ ⟶ R₂) (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact)
    {A : C} (x₃ : A ⟶ kernel φ.τ₃) (x₂ : A ⟶ R₁.X₂) (x₁ : A ⟶ R₂.X₁)
    (h₂' : x₂ ≫ R₁.g = x₃ ≫ kernel.ι φ.τ₃) (h₁' : x₁ ≫ R₂.f = x₂ ≫ φ.τ₂) :
    x₃ ≫ canonicalSnakeConnecting φ h₁ h₂ = x₁ ≫ cokernel.π φ.τ₁ := by
  let I := canonicalSnakeInput φ h₁ h₂
  let e := canonicalSnakeKernelThirdIso φ h₁ h₂
  have he : e.inv ≫ I.v₀₁.τ₃ = kernel.ι φ.τ₃ := by
    rw [← canonicalSnakeKernelThirdIso_hom_ι φ h₁ h₂]
    simp only [Iso.inv_hom_id_assoc]
  have h := I.δ_eq (x₃ ≫ e.inv) x₂ x₁ (by rw [Category.assoc, he]; exact h₂') h₁'
  dsimp only [canonicalSnakeConnecting]
  rw [← Category.assoc, ← Category.assoc, h, Category.assoc, canonicalSnakeCokernelFirstIso_π_hom]

/-- A monomorphic actual middle map annihilates the middle kernel defect. -/
theorem canonicalSnake_middle_kernel_isZero (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [Mono φ.τ₂] :
    IsZero (canonicalSnakeInput φ h₁ h₂).L₀.X₂ := by
  let I := canonicalSnakeInput φ h₁ h₂
  have hz : I.v₀₁.τ₂ = 0 := (cancel_mono φ.τ₂).1 (by
    simpa only [zero_comp] using I.w₀₂_τ₂)
  exact IsZero.of_mono_eq_zero I.v₀₁.τ₂ hz

/-- An epimorphic actual middle map annihilates the middle cokernel defect. -/
theorem canonicalSnake_middle_cokernel_isZero (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [Epi φ.τ₂] :
    IsZero (canonicalSnakeInput φ h₁ h₂).L₃.X₂ := by
  let I := canonicalSnakeInput φ h₁ h₂
  have hz : I.v₂₃.τ₂ = 0 := (cancel_epi φ.τ₂).1 (by
    simpa only [comp_zero] using I.w₁₃_τ₂)
  exact IsZero.of_epi_eq_zero I.v₂₃.τ₂ hz

theorem canonicalSnakeConnecting_mono (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [Mono φ.τ₂] :
    Mono (canonicalSnakeConnecting φ h₁ h₂) := by
  letI := (canonicalSnakeInput φ h₁ h₂).mono_δ (canonicalSnake_middle_kernel_isZero φ h₁ h₂)
  dsimp only [canonicalSnakeConnecting]
  infer_instance

theorem canonicalSnakeConnecting_epi (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [Epi φ.τ₂] :
    Epi (canonicalSnakeConnecting φ h₁ h₂) := by
  letI := (canonicalSnakeInput φ h₁ h₂).epi_δ (canonicalSnake_middle_cokernel_isZero φ h₁ h₂)
  dsimp only [canonicalSnakeConnecting]
  infer_instance

/-- An invertible actual middle map earns the kernel-quotient/cokernel-boundary comparison. -/
def canonicalSnakeConnectingIso (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [IsIso φ.τ₂] :
    kernel φ.τ₃ ≅ cokernel φ.τ₁ := by
  letI := canonicalSnakeConnecting_mono φ h₁ h₂
  letI := canonicalSnakeConnecting_epi φ h₁ h₂
  letI := isIso_of_mono_of_epi (canonicalSnakeConnecting φ h₁ h₂)
  exact asIso (canonicalSnakeConnecting φ h₁ h₂)

theorem canonicalSnake_kernelQuotient_isZero_iff (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [IsIso φ.τ₂] :
    IsZero (kernel φ.τ₃) ↔ IsZero (cokernel φ.τ₁) := by
  let e := canonicalSnakeConnectingIso φ h₁ h₂
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

/-- With an invertible actual middle map, quotient monicity is boundary epimorphy. -/
theorem canonicalSnake_monoQuotient_iff_epiBoundary (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) [IsIso φ.τ₂] : Mono φ.τ₃ ↔ Epi φ.τ₁ := by
  rw [Preadditive.mono_iff_isZero_kernel, Preadditive.epi_iff_isZero_cokernel]
  exact canonicalSnake_kernelQuotient_isZero_iff φ h₁ h₂

end CategoryTheory.ShortComplex

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ} {S T : SpectralSequence C c r₀}

/-- The finite snake input retains the actual positive-stage kernel, cycles and quotient maps. -/
def positiveBoundarySnakeInput (φ : S ⟶ T) (i : κ) (k : ℕ) : ShortComplex.SnakeInput C :=
  ShortComplex.canonicalSnakeInput (positiveBoundaryQuotientSequenceMap φ i k)
    (positiveBoundaryQuotientSequence_shortExact S i k) (positiveBoundaryQuotientSequence_shortExact T i k)

def positiveBoundaryFiveTerms (φ : S ⟶ T) (i : κ) (k : ℕ) : ComposableArrows C 4 :=
  ShortComplex.canonicalSnakeFiveTerms (positiveBoundaryQuotientSequenceMap φ i k)
    (positiveBoundaryQuotientSequence_shortExact S i k) (positiveBoundaryQuotientSequence_shortExact T i k)

theorem positiveBoundaryFiveTerms_exact (φ : S ⟶ T) (i : κ) (k : ℕ) :
    (positiveBoundaryFiveTerms φ i k).Exact :=
  ShortComplex.canonicalSnakeFiveTerms_exact _ _ _

def positiveBoundaryConnecting (φ : S ⟶ T) (i : κ) (k : ℕ) :
    kernel (positiveStageKernelQuotientMap φ i k) ⟶ cokernel (positiveStageBoundaryKernelMap φ i k) :=
  ShortComplex.canonicalSnakeConnecting (positiveBoundaryQuotientSequenceMap φ i k)
    (positiveBoundaryQuotientSequence_shortExact S i k) (positiveBoundaryQuotientSequence_shortExact T i k)

def positiveBoundaryConnectingIso (φ : S ⟶ T) (i : κ) (k : ℕ)
    [IsIso (initialPageStageMap φ i (k + 1)).hom] :
    kernel (positiveStageKernelQuotientMap φ i k) ≅ cokernel (positiveStageBoundaryKernelMap φ i k) :=
  ShortComplex.canonicalSnakeConnectingIso (positiveBoundaryQuotientSequenceMap φ i k)
    (positiveBoundaryQuotientSequence_shortExact S i k) (positiveBoundaryQuotientSequence_shortExact T i k)

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The native infinity snake input uses the published genuine maps and native short exact rows. -/
def infinityBoundarySnakeInput (φ : S ⟶ T) (i : κ) : ShortComplex.SnakeInput C :=
  ShortComplex.canonicalSnakeInput (infinityBoundaryQuotientSequenceMap φ i)
    (infinityBoundaryQuotientSequence_shortExact S i) (infinityBoundaryQuotientSequence_shortExact T i)

def infinityBoundaryFiveTerms (φ : S ⟶ T) (i : κ) : ComposableArrows C 4 :=
  ShortComplex.canonicalSnakeFiveTerms (infinityBoundaryQuotientSequenceMap φ i)
    (infinityBoundaryQuotientSequence_shortExact S i) (infinityBoundaryQuotientSequence_shortExact T i)

theorem infinityBoundaryFiveTerms_exact (φ : S ⟶ T) (i : κ) :
    (infinityBoundaryFiveTerms φ i).Exact := ShortComplex.canonicalSnakeFiveTerms_exact _ _ _

def infinityBoundaryConnecting (φ : S ⟶ T) (i : κ) :
    kernel (initialPageInfinityMap φ i) ⟶ cokernel (initialPageBoundariesInfinityMap φ i) :=
  ShortComplex.canonicalSnakeConnecting (infinityBoundaryQuotientSequenceMap φ i)
    (infinityBoundaryQuotientSequence_shortExact S i) (infinityBoundaryQuotientSequence_shortExact T i)

def infinityBoundaryConnectingIso (φ : S ⟶ T) (i : κ)
    [IsIso (initialPageCyclesInfinityMap φ i)] :
    kernel (initialPageInfinityMap φ i) ≅ cokernel (initialPageBoundariesInfinityMap φ i) :=
  ShortComplex.canonicalSnakeConnectingIso (infinityBoundaryQuotientSequenceMap φ i)
    (infinityBoundaryQuotientSequence_shortExact S i) (infinityBoundaryQuotientSequence_shortExact T i)

/-- This converse is conditioned on the actual cycle map, not on all-page mono/epi data. -/
theorem mono_infinityQuotient_iff_epi_boundary_of_cycle_isIso (φ : S ⟶ T) (i : κ)
    [IsIso (initialPageCyclesInfinityMap φ i)] :
    Mono (initialPageInfinityMap φ i) ↔ Epi (initialPageBoundariesInfinityMap φ i) :=
  ShortComplex.canonicalSnake_monoQuotient_iff_epiBoundary (infinityBoundaryQuotientSequenceMap φ i)
    (infinityBoundaryQuotientSequence_shortExact S i) (infinityBoundaryQuotientSequence_shortExact T i)

end CategoryTheory.SpectralSequence
