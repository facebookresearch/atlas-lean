/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonSnake
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Balanced

/-!
# Vanishing criteria for a homology comparison

A morphism of short exact sequences of complexes acts on their compressed homology sequences.
If the map on the following homology-kernel terms is monic, the snake kernel row identifies
the extra kernel of the preceding cokernel map with the kernel of first-complex homology.
Consequently, the first-complex homology map is monic exactly when this extra kernel vanishes,
or equivalently when its descended connecting representative is zero.

If the preceding cokernel map and the homology-kernel map are also epic, the first-complex
homology map is epic. Under those structural hypotheses its invertibility has the same vanishing
criterion. The complex shape and the abelian category are arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

/-- A monic homology-kernel comparison makes the extra-kernel morphism onto the
kernel of the first-complex homology comparison. -/
theorem extraKernelToHomologyKernel_epi_of_kernelMap_mono (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Mono (kernelMap φ j)] : Epi (extraKernelToHomologyKernel φ hS hT i j hij) := by
  let K := homologyComparisonSnakeInput φ hS hT i j hij
  have hz : IsZero K.L₀.X₃ := by
    change IsZero (kernel (kernelMap φ j))
    exact isZero_kernel_of_mono (kernelMap φ j)
  have hK : K.L₀.Exact := homologyComparisonSnakeInput_kernel_exact φ hS hT i j hij
  have hf : Epi ((homologyComparisonSnakeInput φ hS hT i j hij).L₀.f) :=
    (K.L₀.exact_iff_epi (hz.eq_of_tgt _ _)).1 hK
  rw [homologyComparisonSnakeInput_first] at hf
  exact hf

/-- When the homology-kernel comparison is monic, the homology map on the first
complex of the source sequence is monic exactly when the extra kernel of the preceding cokernel map is zero. -/
theorem homologyComparison_mono_iff_isZero_extraKernel (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Mono (kernelMap φ j)] :
    Mono (HomologicalComplex.homologyMap φ.τ₁ j) ↔ IsZero (extraKernel φ i) := by
  have : Mono (extraKernelToHomologyKernel φ hS hT i j hij) :=
    extraKernelToHomologyKernel_mono φ hS hT i j hij
  have : Epi (extraKernelToHomologyKernel φ hS hT i j hij) :=
    extraKernelToHomologyKernel_epi_of_kernelMap_mono φ hS hT i j hij
  have : IsIso (extraKernelToHomologyKernel φ hS hT i j hij) :=
    isIso_of_mono_of_epi (extraKernelToHomologyKernel φ hS hT i j hij)
  rw [mono_iff_isZero_kernel]
  exact (asIso (extraKernelToHomologyKernel φ hS hT i j hij)).isZero_iff.symm

/-- The monomorphism criterion can be read on the descended connecting map,
restricted to the kernel of the preceding cokernel comparison. -/
theorem homologyComparison_mono_iff_connectingDesc_zero (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Mono (kernelMap φ j)] :
    Mono (HomologicalComplex.homologyMap φ.τ₁ j) ↔
      kernel.ι (cokernelMap φ i) ≫ connectingDesc S hS i j hij = 0 := by
  rw [homologyComparison_mono_iff_isZero_extraKernel φ hS hT i j hij]
  change IsZero (extraKernel φ i) ↔ extraKernelReader φ hS i j hij = 0
  constructor
  · intro h
    exact h.eq_of_src _ _
  · intro h
    have : Mono (extraKernelReader φ hS i j hij) := extraKernelReader_mono φ hS i j hij
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_mono (extraKernelReader φ hS i j hij)).1
    simpa only [Category.id_comp, zero_comp] using h

/-- Epic maps on both outer terms of the compressed homology sequences give an epic map
on homology of the first complexes of the source sequences. -/
theorem homologyComparison_epi_of_comparison_maps_epi (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Epi (cokernelMap φ i)] [Epi (kernelMap φ j)] :
    Epi (HomologicalComplex.homologyMap φ.τ₁ j) := by
  let μ := extensionSequenceMap φ hS hT i j hij
  have : Epi (extensionSequence S hS i j hij).g :=
    (extensionSequence_shortExact S hS i j hij).epi_g
  have : Epi (extensionSequence T hT i j hij).g :=
    (extensionSequence_shortExact T hT i j hij).epi_g
  have : Epi μ.τ₁ := by
    change Epi (cokernelMap φ i)
    infer_instance
  have : Epi μ.τ₃ := by
    change Epi (kernelMap φ j)
    infer_instance
  have hμ : Epi μ.τ₂ := ShortComplex.epi_τ₂_of_exact_of_epi μ
    (extensionSequence_shortExact T hT i j hij).exact
  change Epi (HomologicalComplex.homologyMap φ.τ₁ j) at hμ
  exact hμ

/-- With epic outer comparison maps and a monic homology-kernel comparison, the first-complex
homology map of the source sequence is invertible exactly when the extra kernel vanishes. -/
theorem homologyComparison_isIso_iff_isZero_extraKernel (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j)
    [Mono (kernelMap φ j)] [Epi (kernelMap φ j)] [Epi (cokernelMap φ i)] :
    IsIso (HomologicalComplex.homologyMap φ.τ₁ j) ↔ IsZero (extraKernel φ i) := by
  have : Epi (HomologicalComplex.homologyMap φ.τ₁ j) :=
    homologyComparison_epi_of_comparison_maps_epi φ hS hT i j hij
  constructor
  · intro h
    have : IsIso (HomologicalComplex.homologyMap φ.τ₁ j) := h
    exact (homologyComparison_mono_iff_isZero_extraKernel φ hS hT i j hij).1 inferInstance
  · intro h
    have : Mono (HomologicalComplex.homologyMap φ.τ₁ j) :=
      (homologyComparison_mono_iff_isZero_extraKernel φ hS hT i j hij).2 h
    exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap φ.τ₁ j)

end HomologicalComplex.HomologySequence.ComparisonKernel
