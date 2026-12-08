/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialTailNativeHolim
public import MathlibExt.Algebra.Homology.SequentialCofinalLimitMaps

/-!
# The inverse-limit augmentation under finite-tail restriction

In an abelian category with countable products, the augmentation from
the degreewise inverse limit of a complex of inverse systems to the
homotopy limit of its associated tower commutes with finite-tail restriction.

Its first fiber coordinate is given by the inverse-limit projections,
and its second is zero. Tail restriction selects coordinates n + k,
while the map on degreewise inverse limits is limit.pre.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialTailStrictSquare

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

@[reassoc]
theorem comparison_first_projection (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) (n : ℕ) :
    (InverseSystemInjectiveModels.comparison I).f q ≫
        NativeKernelFiber.first (sequentialDifference (InverseSystemInjectiveModels.tower I)) q ≫
        (Pi.π (fun n => (InverseSystemInjectiveModels.tower I).obj (op n)) n).f q =
      limit.π (I.X q) (op n) := by
  have he : (InverseSystemInjectiveModels.strictIso I).inv.f q ≫
      (InverseSystemInjectiveModels.strictIso I).hom.f q = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f => f.f q) (InverseSystemInjectiveModels.strictIso I).inv_hom_id
  simp only [InverseSystemInjectiveModels.comparison, HomologicalComplex.comp_f, Category.assoc]
  rw [SequentialStrictHolimComparison.comparison_first_assoc]
  rw [← HomologicalComplex.comp_f, sequentialLimitToProduct_π]
  rw [← InverseSystemInjectiveModels.strictIso_hom_projection]
  rw [← Category.assoc, he, Category.id_comp]

@[reassoc]
theorem comparison_second (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) :
    (InverseSystemInjectiveModels.comparison I).f q ≫
        NativeKernelFiber.second (sequentialDifference (InverseSystemInjectiveModels.tower I)) q = 0 := by
  simp only [InverseSystemInjectiveModels.comparison, HomologicalComplex.comp_f, Category.assoc]
  rw [SequentialStrictHolimComparison.comparison_second]
  simp only [comp_zero]

/-- The augmentation from the degreewise inverse limit to the sequential
homotopy limit commutes with restriction to a finite tail. -/
@[reassoc]
theorem square (k : ℕ) (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    InverseSystemInjectiveModels.comparison I ≫
        SequentialTailNativeHolim.map k (InverseSystemInjectiveModels.tower I) =
      SequentialCofinalLimitMaps.strictMap (SequentialCofinalIndex.tail k) I ≫
        InverseSystemInjectiveModels.comparison
          ((SequentialCofinalReindexing.complexes (SequentialCofinalIndex.tail k)).obj I) := by
  ext q
  apply NativeKernelFiber.ext_to
    (sequentialDifference (SequentialTailNativeHolim.tail k (InverseSystemInjectiveModels.tower I))) q
  · apply (cancel_mono (sequentialProductEvalIso
      (SequentialTailNativeHolim.tail k (InverseSystemInjectiveModels.tower I)) q).hom).1
    apply Pi.hom_ext
    intro n
    simp only [HomologicalComplex.comp_f, Category.assoc, sequentialProductEvalIso_hom_π,
      SequentialTailNativeHolim.map_first]
    have hp := congrArg (fun g => g.f q)
      (SequentialTailDifference.selection_π k (InverseSystemInjectiveModels.tower I) n)
    simp only [HomologicalComplex.comp_f] at hp
    rw [hp, comparison_first_projection, comparison_first_projection,
      SequentialCofinalLimitMaps.strictMap_projection]
    rfl
  · simp only [HomologicalComplex.comp_f, Category.assoc, SequentialTailNativeHolim.map_second,
      comparison_second_assoc, comparison_second, comp_zero, zero_comp]

end CochainComplex.SequentialTailStrictSquare
