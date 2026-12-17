/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermPageThree
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exact transgression rows from genuine infinity

The actual third-page kernel and cokernel descriptions give exact rows
involving the original d2 map and genuine infinity. An epimorphic incoming
edge or monomorphic outgoing edge preserves their exactness by the native
short-complex comparison criterion. This supplies the middle two rows of
the five-term sequence without assuming a composition or abutment Iso.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  (E : SpectralSequence C integerCohomologicalShape 2)
  (hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
  (hLow : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))

/-- **Original transgression kernel inclusion.** Genuine infinity at (0,1)
maps to the original E2 term by its earned kernel Iso and native kernel inclusion.

Source: derived here. -/
def nativeFiveTermKernelInclusion :
    nativeInfinityPage E (0, 1) ⟶ (E.page 2 (by decide)).X (0, 1) :=
  (E.nativeFiveTermInfinityKernelIso hNeg hLow).hom ≫
    kernel.ι E.nativeFiveTermTransgression

/-- **Original transgression cokernel projection.** The native quotient
projection maps E2(2,0) to the genuine infinity term at (2,0).

Source: derived here. -/
def nativeFiveTermCokernelProjection :
    (E.page 2 (by decide)).X (2, 0) ⟶ nativeInfinityPage E (2, 0) :=
  cokernel.π E.nativeFiveTermTransgression ≫
    (E.nativeFiveTermInfinityCokernelIso hNeg hLow).inv

/-- **Monic original kernel inclusion.** The earned infinity comparison
is an isomorphism followed by the native kernel inclusion.

Source: derived here. -/
instance nativeFiveTermKernelInclusion_mono :
    Mono (E.nativeFiveTermKernelInclusion hNeg hLow) := by
  unfold nativeFiveTermKernelInclusion
  infer_instance

/-- **Epimorphic original cokernel projection.** The native quotient map
is followed by the inverse earned infinity comparison.

Source: derived here. -/
instance nativeFiveTermCokernelProjection_epi :
    Epi (E.nativeFiveTermCokernelProjection hNeg hLow) := by
  unfold nativeFiveTermCokernelProjection
  infer_instance

/-- **Exact kernel row of d2.** The original transgression follows its
actual genuine-infinity kernel inclusion.

Source: derived here. -/
def nativeFiveTermKernelRow : ShortComplex C :=
  ShortComplex.mk (E.nativeFiveTermKernelInclusion hNeg hLow)
    E.nativeFiveTermTransgression (by
      simp only [nativeFiveTermKernelInclusion, Category.assoc,
        kernel.condition, comp_zero])

/-- **Exact cokernel row of d2.** The original transgression precedes its
actual genuine-infinity quotient projection.

Source: derived here. -/
def nativeFiveTermCokernelRow : ShortComplex C :=
  ShortComplex.mk E.nativeFiveTermTransgression
    (E.nativeFiveTermCokernelProjection hNeg hLow) (by
      simp only [nativeFiveTermCokernelProjection, ← Category.assoc,
        cokernel.condition, zero_comp])

/-- **Kernel-row exactness.** The earned kernel Iso identifies the row
with the native kernel sequence of the original d2 map.

Source: derived here. -/
theorem nativeFiveTermKernelRow_exact : (E.nativeFiveTermKernelRow hNeg hLow).Exact := by
  let e : E.nativeFiveTermKernelRow hNeg hLow ≅
      ShortComplex.kernelSequence E.nativeFiveTermTransgression :=
    ShortComplex.isoMk (E.nativeFiveTermInfinityKernelIso hNeg hLow) (Iso.refl _)
      (Iso.refl _) (by simp [nativeFiveTermKernelRow, nativeFiveTermKernelInclusion])
      (by simp [nativeFiveTermKernelRow])
  exact (ShortComplex.exact_iff_of_iso e).mpr (ShortComplex.kernelSequence_exact _)

/-- **Cokernel-row exactness.** The earned cokernel Iso identifies the row
with the native cokernel sequence of the original d2 map.

Source: derived here. -/
theorem nativeFiveTermCokernelRow_exact : (E.nativeFiveTermCokernelRow hNeg hLow).Exact := by
  let e : E.nativeFiveTermCokernelRow hNeg hLow ≅
      ShortComplex.cokernelSequence E.nativeFiveTermTransgression :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (E.nativeFiveTermInfinityCokernelIso hNeg hLow)
      (by simp [nativeFiveTermCokernelRow])
      (by simp [nativeFiveTermCokernelRow, nativeFiveTermCokernelProjection, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mpr (ShortComplex.cokernelSequence_exact _)

/-- **Epimorphic incoming edge preserves exactness.** Any actual epi to
genuine infinity at (0,1) yields the same exact transgression kernel row.

Source: derived here. -/
theorem nativeFiveTermKernelRow_precompose_epi {A : C}
    (s : A ⟶ nativeInfinityPage E (0, 1)) [Epi s] :
    (ShortComplex.mk (s ≫ E.nativeFiveTermKernelInclusion hNeg hLow)
      E.nativeFiveTermTransgression (by
        simp only [Category.assoc, nativeFiveTermKernelInclusion,
          kernel.condition, comp_zero])).Exact := by
  let S := ShortComplex.mk (s ≫ E.nativeFiveTermKernelInclusion hNeg hLow)
    E.nativeFiveTermTransgression (by
      simp only [Category.assoc, nativeFiveTermKernelInclusion, kernel.condition, comp_zero])
  let φ : S ⟶ E.nativeFiveTermKernelRow hNeg hLow :=
    { τ₁ := s, τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁ := by simp [S, nativeFiveTermKernelRow]
      comm₂ := by simp [S, nativeFiveTermKernelRow] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (E.nativeFiveTermKernelRow_exact hNeg hLow)

/-- **Monomorphic outgoing edge preserves exactness.** Any actual mono
from genuine infinity at (2,0) yields the same exact transgression quotient row.

Source: derived here. -/
theorem nativeFiveTermCokernelRow_postcompose_mono {A : C}
    (t : nativeInfinityPage E (2, 0) ⟶ A) [Mono t] :
    (ShortComplex.mk E.nativeFiveTermTransgression
      (E.nativeFiveTermCokernelProjection hNeg hLow ≫ t) (by
        simp only [← Category.assoc, nativeFiveTermCokernelProjection,
          cokernel.condition, zero_comp])).Exact := by
  let S := ShortComplex.mk E.nativeFiveTermTransgression
    (E.nativeFiveTermCokernelProjection hNeg hLow ≫ t) (by
      simp only [← Category.assoc, nativeFiveTermCokernelProjection, cokernel.condition, zero_comp])
  let φ : E.nativeFiveTermCokernelRow hNeg hLow ⟶ S :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := t
      comm₁ := by simp [S, nativeFiveTermCokernelRow]
      comm₂ := by simp [S, nativeFiveTermCokernelRow] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (E.nativeFiveTermCokernelRow_exact hNeg hLow)

end CategoryTheory.SpectralSequence
