/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientNaturality
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficientNaturality

/-!
# Actual tensor coefficients of the negative-cyclic Milnor sequence

Finite-projective tensor coefficients supply the exactness, countable
product and sequential limit preservation used by the canonical Milnor
coefficient comparison. The actual finite-column tensor isomorphism
identifies the mapped tower with the tower of the tensor product model.
The resulting sequence isomorphism retains the original lim¹ endpoint,
full negative-product homology map and finite homology edge.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorMilnorCoefficients

variable {R : Type u} [CommRing R] (U : ModuleCat.{u} R)
  [Module.Finite R U] [Module.Projective R U]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)
  (N : NegativeCyclicModel (TensorCoefficients.graded U G) p) (n : ℤ)

local notation "Φ" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "A" => ColumnTower.tower M
local notation "B" => ColumnTower.tower N

/-- The finite-column homology coefficient isomorphism uses native
homology and the actual earned finite-column tensor charts. -/
def homologyTowerIso :
    sequentialHomologyTower A n ⋙ Φ ≅ sequentialHomologyTower B n :=
  HomologicalComplex.SequentialMilnorCoefficients.homologyTowerIso Φ A n ≪≫
    Functor.isoWhiskerRight (TensorColumnCoefficients.towerIso U M N)
      (homologyFunctor (ModuleCat.{u} R) (.up ℤ) n)

/-- Its original stage component is the inverse native homology chart
followed by homology of the actual finite-column tensor isomorphism. -/
@[simp]
theorem homologyTowerIso_hom_app (k : ℕᵒᵖ) :
    (homologyTowerIso U M N n).hom.app k =
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app (A.obj k)).inv ≫
        homologyMap (TensorColumnCoefficients.stageIso U M N k.unop).hom n := rfl

/-- The actual preceding-homology lim¹ tensor coefficient isomorphism. -/
def leftIso :
    Φ.obj (sequentialLimOne (CompletionMilnor.precedingTower M n)) ≅
      sequentialLimOne (CompletionMilnor.precedingTower N n) :=
  sequentialLimOneFunctorIso Φ (CompletionMilnor.precedingTower M n) ≪≫
    (sequentialLimOneFunctor (C := ModuleCat.{u} R)).mapIso
      (homologyTowerIso U M N (n - 1))

/-- The actual current-homology limit tensor coefficient isomorphism. -/
def rightIso :
    Φ.obj (limit (CompletionMilnor.currentTower M n)) ≅
      limit (CompletionMilnor.currentTower N n) :=
  preservesLimitIso Φ (CompletionMilnor.currentTower M n) ≪≫
    lim.mapIso (homologyTowerIso U M N n)

/-- The middle comparison is native homology of the original full tensor
comparison, preceded by the native exact-functor homology chart. -/
def middleMap : Φ.obj (M.complex.homology n) ⟶ N.complex.homology n :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).app M.complex).inv ≫
    homologyMap (TensorCoefficients.comparison U M N) n

/-- The original negative-product Milnor sequence has its earned tensor
coefficient isomorphism, using the complete actual finite-column tower. -/
def sequenceIso : (CompletionMilnor.sequence M n).map Φ ≅ CompletionMilnor.sequence N n :=
  Φ.mapShortComplex.mapIso (CompletionMilnor.sequenceIso M n) ≪≫
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso Φ A
      (ColumnDifference.difference_epi M) n ≪≫
    HomologicalComplex.SequentialMilnorCoefficients.milnorTowerIso
      (HomologicalComplex.SequentialMilnorCoefficients.difference_epi Φ A
        (ColumnDifference.difference_epi M)) (ColumnDifference.difference_epi N)
      (TensorColumnCoefficients.towerIso U M N) n ≪≫
    (CompletionMilnor.sequenceIso N n).symm

/-- The left component is exactly the original preceding-homology lim¹
coefficient map, including its actual finite-column homology charts. -/
@[simp]
theorem sequenceIso_first : (sequenceIso U M N n).hom.τ₁ = (leftIso U M N n).hom := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₁,
    CompletionMilnor.sequenceIso, ShortComplex.isoMk_hom_τ₁, ShortComplex.isoMk_inv_τ₁,
    Iso.refl_hom, Φ.map_id, Category.id_comp, Category.comp_id,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_first,
    HomologicalComplex.SequentialMilnorCoefficients.milnorTowerIso,
    sequentialMilnorShortComplexMap_τ₁,
    HomologicalComplex.SequentialMilnorCoefficients.leftMap, leftIso,
    Iso.trans_hom, Functor.mapIso_hom, sequentialLimOneFunctorIso_hom,
    ← sequentialLimOneMap_comp]
  rfl

/-- The current limit component uses the same actual coefficient map and
finite-column homology isomorphism as the named right endpoint. -/
@[simp]
theorem sequenceIso_last : (sequenceIso U M N n).hom.τ₃ = (rightIso U M N n).hom := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₃,
    CompletionMilnor.sequenceIso, ShortComplex.isoMk_hom_τ₃, ShortComplex.isoMk_inv_τ₃,
    Iso.refl_hom, Φ.map_id, Category.id_comp, Category.comp_id,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_last,
    HomologicalComplex.SequentialMilnorCoefficients.milnorTowerIso,
    sequentialMilnorShortComplexMap_τ₃,
    HomologicalComplex.SequentialMilnorCoefficients.rightMap, rightIso,
    Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp]
  rfl

/-- The middle component is the actual full negative-product homology
comparison, not an unspecified isomorphism of the output invariants. -/
@[simp]
theorem sequenceIso_middle : (sequenceIso U M N n).hom.τ₂ = middleMap U M N n := by
  simp only [sequenceIso, Iso.trans_hom, Functor.mapIso_hom, ShortComplex.comp_τ₂,
    CompletionMilnor.sequenceIso, ShortComplex.isoMk_hom_τ₂, ShortComplex.isoMk_inv_τ₂,
    HomologicalComplex.SequentialMilnorCoefficients.milnorIso_hom,
    HomologicalComplex.SequentialMilnorCoefficients.milnorMap_middle,
    HomologicalComplex.SequentialMilnorCoefficients.milnorTowerIso,
    sequentialMilnorShortComplexMap_τ₂, CompletionMilnor.productHomologyIso,
    homologyMapIso_hom, homologyMapIso_inv,
    HomologicalComplex.SequentialMilnorCoefficients.limitHomologyMap, Category.assoc]
  rw [← Category.assoc,
    (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality
      (ColumnLimit.productLimitIso M).hom, Category.assoc]
  simp only [← homologyMap_comp]
  have h : F.map (ColumnLimit.productLimitIso M).hom ≫ limit.post A F ≫
      lim.map (TensorColumnCoefficients.towerIso U M N).hom ≫
        (ColumnLimit.productLimitIso N).inv = TensorCoefficients.comparison U M N := by
    calc
      F.map (ColumnLimit.productLimitIso M).hom ≫ limit.post A F ≫
          lim.map (TensorColumnCoefficients.towerIso U M N).hom ≫
            (ColumnLimit.productLimitIso N).inv =
        (F.map (ColumnLimit.productLimitIso M).hom ≫
          (TensorCompletionCoefficients.limitIso U M N).hom) ≫
            (ColumnLimit.productLimitIso N).inv := by
        simp only [TensorCompletionCoefficients.limitIso, Iso.trans_hom, Functor.mapIso_hom,
          CochainComplex.sequentialLimitCoefficientIso_hom, Category.assoc]
      _ = (TensorCoefficients.comparison U M N ≫ (ColumnLimit.productLimitIso N).hom) ≫
          (ColumnLimit.productLimitIso N).inv := by
        rw [TensorCompletionCoefficients.strict_limit_naturality]
      _ = TensorCoefficients.comparison U M N := by simp only [Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  rw [h]
  rfl

/-- Finite-projective coefficients retain the actual nonzero connecting
map whenever present, with the original preceding lim¹ endpoint. -/
@[reassoc]
theorem injection_square :
    (leftIso U M N n).hom ≫ CompletionMilnor.injection N n =
      Φ.map (CompletionMilnor.injection M n) ≫ middleMap U M N n := by
  have h := (sequenceIso U M N n).hom.comm₁₂
  simpa only [sequenceIso_first, sequenceIso_middle, CompletionMilnor.sequence] using h

/-- The actual full-product coefficient map preserves the finite
homology edge, through the earned current-limit coefficient chart. -/
@[reassoc]
theorem edge_square :
    middleMap U M N n ≫ CompletionMilnor.edge N n =
      Φ.map (CompletionMilnor.edge M n) ≫ (rightIso U M N n).hom := by
  have h := (sequenceIso U M N n).hom.comm₂₃
  simpa only [sequenceIso_middle, sequenceIso_last, CompletionMilnor.sequence] using h

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorMilnorCoefficients
