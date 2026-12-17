/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractSplitHom

/-!
# Whole source comparisons are controlled by their two actual blocks

For a supplied source-retract comparison and arbitrary compatible coefficient
maps, the original larger hom map is injective exactly when its smaller and
kernel component maps are both injective. The corresponding statement holds
for surjectivity and bijectivity.

The proof uses the original source extension and native kernel component.
No faithful coefficient-ring map, expected decomposition or expected whole
comparison is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  (Z : C)

/-- **Injectivity of the original larger source comparison is equivalent to both blocks.**
The actual coefficient-linear map \(v^*\) is injective exactly when
\(u^*\) and its native restriction-kernel map are injective.

Source: derived here.
-/
theorem largerSourceComparison_injective_iff_blocks :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Injective (largerSourceComparison h ρ σ χ hv Z) ↔
      Function.Injective (smallerSourceComparison h ρ σ χ hv Z) ∧
        Function.Injective (sourceKernelComparison Z h ρ σ χ hv) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  constructor
  · intro hi
    constructor
    · intro f g he
      have hef := congrArg (fun t => t f) (extendSourceCoefficients_comparison h ρ σ χ hv Z)
      have heg := congrArg (fun t => t g) (extendSourceCoefficients_comparison h ρ σ χ hv Z)
      have he' := hef.symm.trans
        ((congrArg (extendSourceCoefficients h.left Z ρ) he).trans heg)
      have hfg := congrArg (restrictSourceCoefficients h.right Z (σ.comp χ)) (hi he')
      rw [restrictSourceCoefficients_extend, restrictSourceCoefficients_extend] at hfg
      exact hfg
    · intro f g he
      apply Subtype.ext
      exact hi (congrArg Subtype.val he)
  · rintro ⟨hs, hk⟩ f g he
    apply (sourceHomSplitEquiv h.right Z (σ.comp χ)).injective
    rw [sourceHomSplitEquiv_apply, sourceHomSplitEquiv_apply]
    apply Prod.ext
    · have hr := congrArg (restrictSourceCoefficients h.left Z ρ) he
      have hrf := congrArg (fun t => t f) (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
      have hrg := congrArg (fun t => t g) (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
      exact hs (hrf.symm.trans (hr.trans hrg))
    · have hp := congrArg (sourceKernelPart h.left Z ρ) he
      rw [sourceKernelComparison_part, sourceKernelComparison_part] at hp
      exact hk hp

/-- **Surjectivity of the original larger hom map is equivalent to both component maps.**
For the actual source comparison, every original larger target hom is reached
exactly when both its smaller and native kernel coordinates are reached.

Source: derived here.
-/
theorem largerSourceComparison_surjective_iff_blocks :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Surjective (largerSourceComparison h ρ σ χ hv Z) ↔
      Function.Surjective (smallerSourceComparison h ρ σ χ hv Z) ∧
        Function.Surjective (sourceKernelComparison Z h ρ σ χ hv) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  constructor
  · intro hs
    constructor
    · intro x
      obtain ⟨f, hf⟩ := hs (extendSourceCoefficients h.left Z ρ x)
      refine ⟨restrictSourceCoefficients h.right Z (σ.comp χ) f, ?_⟩
      have hn := congrArg (fun t => t f) (restrictSourceCoefficients_comparison h ρ σ χ hv Z)
      have hr := congrArg (restrictSourceCoefficients h.left Z ρ) hf
      rw [restrictSourceCoefficients_extend] at hr
      exact hn.symm.trans hr
    · intro x
      obtain ⟨f, hf⟩ := hs x.val
      refine ⟨sourceKernelPart h.right Z (σ.comp χ) f, ?_⟩
      rw [← sourceKernelComparison_part, hf, sourceKernelPart_kernel]
  · rintro ⟨hs, hk⟩ y
    obtain ⟨x, hx⟩ := hs (restrictSourceCoefficients h.left Z ρ y)
    obtain ⟨k, hks⟩ := hk (sourceKernelPart h.left Z ρ y)
    refine ⟨extendSourceCoefficients h.right Z (σ.comp χ) x + k.val, ?_⟩
    rw [map_add]
    have he := congrArg (fun t => t x) (extendSourceCoefficients_comparison h ρ σ χ hv Z)
    rw [← he, hx]
    have hkv := congrArg Subtype.val hks
    change largerSourceComparison h ρ σ χ hv Z k.val = (sourceKernelPart h.left Z ρ y).val at hkv
    rw [hkv]
    exact (sourceKernelPart_decomposition h.left Z ρ y).symm

/-- **Bijectivity of the whole original source comparison is detected by its two blocks.**
The actual smaller and restriction-kernel comparisons characterize both
injectivity and surjectivity of the original larger coefficient-linear map.

Source: derived here.
-/
theorem largerSourceComparison_bijective_iff_blocks :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Bijective (largerSourceComparison h ρ σ χ hv Z) ↔
      Function.Bijective (smallerSourceComparison h ρ σ χ hv Z) ∧
        Function.Bijective (sourceKernelComparison Z h ρ σ χ hv) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  rw [Function.Bijective, largerSourceComparison_injective_iff_blocks,
    largerSourceComparison_surjective_iff_blocks]
  constructor
  · rintro ⟨⟨hs, hk⟩, ⟨hs', hk'⟩⟩
    exact ⟨⟨hs, hs'⟩, ⟨hk, hk'⟩⟩
  · rintro ⟨⟨hs, hs'⟩, ⟨hk, hk'⟩⟩
    exact ⟨⟨hs, hk⟩, ⟨hs', hk'⟩⟩

end CategoryTheory.Limits.WeightedKernel
