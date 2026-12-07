/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorColumnCoefficients
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.HomotopyCompletion
public import MathlibExt.Algebra.Homology.SequentialCompletionCoefficients
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Finite-projective coefficients preserve negative-cyclic completion

Finite-projective tensor coefficients preserve the actual products and
limits of cochain towers. The native limit-post and shifted-cone maps,
followed by the proved finite-column tensor comparison, give the strict
limit and holim coefficient isomorphisms. They commute with the original
negative-product to holim map, retaining the actual truncation projections.
No vanishing of a preceding lim¹ or splitting on homology is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u v w z

namespace ModuleCat.FiniteProjectiveLimits

variable {R : Type u} [CommRing R] (U : ModuleCat.{v} R)
  [Module.Finite R U] [Module.Projective R U]
  {J : Type w} [Category.{w} J]

local notation "F" => (ModuleCat.tensorBifunctorAt.{u, v, max w z} R).obj U

/-- Native degreewise evaluation lifts the earned coefficient limit
preservation to actual cochain complexes. -/
instance cochainPreservesLimitsOfShape :
    PreservesLimitsOfShape J (F.mapHomologicalComplex (.up ℤ)) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ (fun n => by
    change PreservesLimitsOfShape J
      (HomologicalComplex.eval (ModuleCat.{max w z} R) (.up ℤ) n ⋙ F)
    infer_instance)

end ModuleCat.FiniteProjectiveLimits

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCompletionCoefficients

variable {R : Type u} [CommRing R] (U : ModuleCat.{u} R)
  [Module.Finite R U] [Module.Projective R U]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)
  (N : NegativeCyclicModel (TensorCoefficients.graded U G) p)

local notation "F" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "FC" => F.mapHomologicalComplex (.up ℤ)
local notation "A" => ColumnTower.tower M
local notation "B" => ColumnTower.tower N

/-- The strict finite-column limit coefficient isomorphism uses the
native limit-post comparison and the actual earned tower isomorphism. -/
def limitIso : FC.obj (limit A) ≅ limit B :=
  CochainComplex.sequentialLimitCoefficientIso F A ≪≫
    lim.mapIso (TensorColumnCoefficients.towerIso U M N)

/-- Its original width-k component is the native mapped limit projection
followed by the actual finite coefficient chart. -/
@[reassoc]
theorem limitIso_projection (k : ℕᵒᵖ) :
    (limitIso U M N).hom ≫ limit.π B k =
      FC.map (limit.π A k) ≫ (TensorColumnCoefficients.stageIso U M N k.unop).hom := by
  rw [limitIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, limMap_π,
    ← Category.assoc, CochainComplex.sequentialLimitCoefficientIso_hom,
    limit.post_π, TensorColumnCoefficients.towerIso_hom_app]

/-- The strict full-product comparison retains the same actual tensor
map under the two earned limit identifications. -/
@[reassoc]
theorem strict_limit_naturality :
    FC.map (ColumnLimit.productLimitIso M).hom ≫ (limitIso U M N).hom =
      TensorCoefficients.comparison U M N ≫ (ColumnLimit.productLimitIso N).hom := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limitIso_projection, ← Category.assoc, ← FC.map_comp,
    ColumnLimit.productLimitIso_hom_π, Category.assoc,
    ColumnLimit.productLimitIso_hom_π]
  exact TensorColumnCoefficients.projection_naturality U M N k.unop

/-- The native shifted-cone coefficient comparison followed by the
actual finite-column tower comparison gives the holim isomorphism. -/
def holimIso :
    FC.obj (HomotopyCompletion.holim M) ≅ HomotopyCompletion.holim N :=
  CochainComplex.sequentialHomotopyLimitCoefficientIso F A ≪≫
    (CochainComplex.sequentialHomotopyLimitFunctor (C := ModuleCat.{u} R)).mapIso
      (TensorColumnCoefficients.towerIso U M N)

/-- The actual canonical negative-product completion map commutes with
finite-projective tensor coefficients. -/
@[reassoc]
theorem comparison_naturality :
    FC.map (HomotopyCompletion.comparison M) ≫ (holimIso U M N).hom =
      TensorCoefficients.comparison U M N ≫ HomotopyCompletion.comparison N := by
  calc
    FC.map (HomotopyCompletion.comparison M) ≫ (holimIso U M N).hom =
        FC.map (ColumnLimit.productLimitIso M).hom ≫ (limitIso U M N).hom ≫
          CochainComplex.sequentialLimitToHomotopyLimit B := by
      simp only [HomotopyCompletion.comparison, holimIso, limitIso, FC.map_comp,
        Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      rw [CochainComplex.sequentialLimitToHomotopyLimit_coefficient_isos_assoc,
        CochainComplex.sequentialLimitToHomotopyLimit_naturality]
      rfl
    _ = TensorCoefficients.comparison U M N ≫
        (ColumnLimit.productLimitIso N).hom ≫
          CochainComplex.sequentialLimitToHomotopyLimit B := by
      rw [← Category.assoc, strict_limit_naturality, Category.assoc]
    _ = TensorCoefficients.comparison U M N ≫ HomotopyCompletion.comparison N := rfl

/-- Both earned coefficient isomorphisms retain the same completion
square in the inverse direction. -/
@[reassoc]
theorem comparison_inverse :
    (TensorCoefficients.comparisonIso U M N).inv ≫
        FC.map (HomotopyCompletion.comparison M) =
      HomotopyCompletion.comparison N ≫ (holimIso U M N).inv := by
  apply (cancel_epi (TensorCoefficients.comparisonIso U M N).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    TensorCoefficients.comparisonIso_hom, ← comparison_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original native cone first coordinate still recovers each actual
finite tensor quotient of the full negative model. -/
@[reassoc]
theorem completion_first_projection (n : ℤ) (k : ℕ) :
    (FC.map (HomotopyCompletion.comparison M) ≫ (holimIso U M N).hom).f n ≫
        CochainComplex.sequentialHomotopyLimitFirst B n ≫
        (Pi.π (fun k : ℕ => B.obj (op k)) k).f n =
      (FC.map (FiniteColumns.projection M k) ≫
        (TensorColumnCoefficients.stageIso U M N k).hom).f n := by
  rw [comparison_naturality, HomologicalComplex.comp_f, Category.assoc,
    HomotopyCompletion.comparison_first_projection]
  exact congrArg (fun f => f.f n)
    (TensorColumnCoefficients.projection_naturality U M N k).symm

/-- The second native cone coordinate remains zero after the actual
coefficient completion comparison. -/
@[reassoc]
theorem completion_second (n : ℤ) :
    (FC.map (HomotopyCompletion.comparison M) ≫ (holimIso U M N).hom).f n ≫
        CochainComplex.sequentialHomotopyLimitSecond B n = 0 := by
  rw [comparison_naturality, HomologicalComplex.comp_f, Category.assoc,
    HomotopyCompletion.comparison_second, comp_zero]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCompletionCoefficients
