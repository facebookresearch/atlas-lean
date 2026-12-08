/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCompletion
public import MathlibExt.Algebra.Homology.SequentialHolimCoefficientTransformation

/-!
# Coefficient functor maps of actual negative-cyclic completion images

A transformation between exact product/limit-preserving functors retains
the actual negative-product to mapped-column holim map. The original
Milnor coefficient isomorphisms preserve the same transformation and its
native mapped tower. No invertibility of the coefficient transformation
is required, and no new target mixed model is chosen.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe uR uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCoefficientNaturality

variable {R : Type uR} [CommRing R]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ Ψ : ModuleCat.{uR} R ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Ψ] [PreservesLimitsOfShape ℕᵒᵖ Ψ]
  (τ : Φ ⟶ Ψ) {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "H" => Ψ.mapHomologicalComplex (.up ℤ)
local notation "t" => τ.mapHomologicalComplex (.up ℤ)
local notation "A" => ColumnTower.tower M

/-- The actual coefficient map on the native mapped-column holims. -/
def map : FunctorImageCompletion.holim Φ M ⟶ FunctorImageCompletion.holim Ψ M :=
  CochainComplex.sequentialHomotopyLimitMap (Functor.whiskerLeft A t)

/-- The actual mapped full negative-product complex and native holim
comparison retain the original coefficient transformation square. -/
@[reassoc]
theorem comparison_square :
    t.app M.complex ≫ FunctorImageCompletion.comparison Ψ M =
      FunctorImageCompletion.comparison Φ M ≫ map Φ Ψ τ M := by
  simp only [FunctorImageCompletion.comparison, map, Category.assoc]
  rw [← Category.assoc, ← t.naturality (HomotopyCompletion.comparison M), Category.assoc,
    CochainComplex.sequentialHomotopyLimitCoefficientIso_hom,
    CochainComplex.sequentialHomotopyLimitCoefficientMap_coefficient_transformation]
  rw [← Category.assoc, CochainComplex.sequentialHomotopyLimitCoefficientIso_hom]

/-- The same actual square is retained after native homology. -/
@[reassoc]
theorem comparison_homology_square (n : ℤ) :
    homologyMap (t.app M.complex) n ≫
        (FunctorImageCompletion.homologyIso Ψ M n).hom =
      (FunctorImageCompletion.homologyIso Φ M n).hom ≫ homologyMap (map Φ Ψ τ M) n := by
  simpa only [FunctorImageCompletion.homologyIso, asIso_hom, ← homologyMap_comp] using
    congrArg (fun f => homologyMap f n) (comparison_square Φ Ψ τ M)

private theorem sourceSequenceIso_naturality (n : ℤ) :
    (CompletionMilnor.sequence M n).mapNatTrans τ ≫
        Ψ.mapShortComplex.map (CompletionMilnor.sequenceIso M n).hom =
      Φ.mapShortComplex.map (CompletionMilnor.sequenceIso M n).hom ≫
        (sequentialMilnorShortComplex A (ColumnDifference.difference_epi M)
          (n - 1) n (by omega)).mapNatTrans τ := by
  apply ShortComplex.hom_ext
  · exact τ.naturality (CompletionMilnor.sequenceIso M n).hom.τ₁
  · exact τ.naturality (CompletionMilnor.sequenceIso M n).hom.τ₂
  · exact τ.naturality (CompletionMilnor.sequenceIso M n).hom.τ₃

/-- The actual Milnor sequence image preserves the same coefficient
transformation and the original native mapped tower morphism. -/
@[reassoc]
theorem milnor_square (n : ℤ) :
    (CompletionMilnor.sequence M n).mapNatTrans τ ≫
        (FunctorImageCompletion.milnorIso Ψ M n).hom =
      (FunctorImageCompletion.milnorIso Φ M n).hom ≫
        sequentialMilnorShortComplexMap
          (FunctorImageCompletion.difference_epi Φ M)
          (FunctorImageCompletion.difference_epi Ψ M)
          (Functor.whiskerLeft A t) (n - 1) n (by omega) := by
  simp only [FunctorImageCompletion.milnorIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom]
  rw [← Category.assoc, sourceSequenceIso_naturality, Category.assoc,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_coefficient_naturality]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageCoefficientNaturality
