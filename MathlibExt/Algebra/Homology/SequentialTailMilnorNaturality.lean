/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialTailCoefficientSquare
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialTailConnecting

/-!
# Coefficient naturality at the ends of finite-tail Milnor maps

For abelian categories with enough injectives and exact countable products,
first-derived inverse-limit tail maps are natural in maps of inverse systems.
An exact additive coefficient functor commutes with finite-tail restriction
on first derived limits and on the two ends of the Milnor sequence.
For the first-derived-limit square, preservation of finite colimits suffices,
so it also applies to right-exact tensor coefficient functors.

The coefficient maps are defined without product or limit preservation.
When the coefficient functor preserves the indicated homology products or
homology-tower limits, their inverses satisfy the same tail naturality.
This applies to exact tensor coefficient functors under those preservation
hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace CategoryTheory.Limits.SequentialTailConnecting

variable (k : ℕ) {C : Type uC} [Category.{vC} C] [Abelian C]
  [EnoughInjectives C] [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := InverseTower.enoughInjectives_inverseTower

/-- Finite-tail restriction on first derived limits is natural in inverse-system maps. -/
@[reassoc]
theorem derivedMap_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    SequentialCoefficient.derivedOne.map f ≫ derivedMap k B =
      derivedMap k A ≫ SequentialCoefficient.derivedOne.map
        (Functor.whiskerLeft (SequentialCofinalIndex.tail k).functor f) := by
  apply (cancel_epi (sequentialRightDerivedOneπ A)).1
  calc
    _ = sequentialProductMap f ≫ sequentialRightDerivedOneπ B ≫ derivedMap k B := by
      rw [← Category.assoc, ← sequentialRightDerivedOneπ_naturality, Category.assoc]
    _ = sequentialProductMap f ≫ SequentialTailDifference.selection k B ≫
        sequentialRightDerivedOneπ (SequentialTailDifference.tail k B) := by
      rw [derivedMap_projection]
    _ = SequentialTailDifference.selection k A ≫
        sequentialProductMap
          (Functor.whiskerLeft (SequentialCofinalIndex.tail k).functor f) ≫
        sequentialRightDerivedOneπ (SequentialTailDifference.tail k B) := by
      rw [← Category.assoc, SequentialTailDifference.selection_naturality, Category.assoc]
    _ = SequentialTailDifference.selection k A ≫
        sequentialRightDerivedOneπ (SequentialTailDifference.tail k A) ≫
        SequentialCoefficient.derivedOne.map
          (Functor.whiskerLeft (SequentialCofinalIndex.tail k).functor f) := by
      rw [sequentialRightDerivedOneπ_naturality]
    _ = _ := by rw [derivedMap_projection_assoc]

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives D] [HasCountableProducts D] [CountableAB4Star D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := InverseTower.enoughInjectives_inverseTower

/-- The first-derived-limit coefficient map commutes with finite-tail restriction. -/
@[reassoc]
theorem derivedMap_coefficient_square (A : ℕᵒᵖ ⥤ C) :
    F.map (derivedMap k A) ≫
        SequentialCoefficient.comparison F (SequentialTailDifference.tail k A) =
      SequentialCoefficient.comparison F A ≫ derivedMap k (A ⋙ F) := by
  have hproduct :
      F.map (SequentialTailDifference.selection k A) ≫
          piComparison F (fun n : ℕ => (SequentialTailDifference.tail k A).obj (op n)) =
        piComparison F (fun n : ℕ => A.obj (op n)) ≫
          SequentialTailDifference.selection k (A ⋙ F) := by
    simpa only [SequentialTailDifference.selection_eq_map', Functor.map_id] using
      Pi.map'_piComparison F (fun n : ℕ => n + k) (fun _ => 𝟙 _)
  apply SequentialCoefficient.comparison_ext F A
  calc
    _ = F.map (sequentialRightDerivedOneπ A ≫ derivedMap k A) ≫
        SequentialCoefficient.comparison F (SequentialTailDifference.tail k A) := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (SequentialTailDifference.selection k A ≫
        sequentialRightDerivedOneπ (SequentialTailDifference.tail k A)) ≫
        SequentialCoefficient.comparison F (SequentialTailDifference.tail k A) := by
      rw [derivedMap_projection]
    _ = F.map (SequentialTailDifference.selection k A) ≫
        F.map (sequentialRightDerivedOneπ (SequentialTailDifference.tail k A)) ≫
        SequentialCoefficient.comparison F (SequentialTailDifference.tail k A) := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (SequentialTailDifference.selection k A) ≫
        piComparison F (fun n : ℕ => (SequentialTailDifference.tail k A).obj (op n)) ≫
        sequentialRightDerivedOneπ (SequentialTailDifference.tail k (A ⋙ F)) := by
      rw [SequentialCoefficient.comparison_projection]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        SequentialTailDifference.selection k (A ⋙ F) ≫
        sequentialRightDerivedOneπ (SequentialTailDifference.tail k (A ⋙ F)) := by
      rw [← Category.assoc, hproduct, Category.assoc]
    _ = piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialRightDerivedOneπ (A ⋙ F) ≫ derivedMap k (A ⋙ F) := by
      rw [derivedMap_projection]
    _ = _ := by rw [SequentialCoefficient.comparison_projection_assoc]

end CategoryTheory.Limits.SequentialTailConnecting

namespace CochainComplex.SequentialTailMilnorNaturality

variable (k : ℕ) {C : Type uC} [Category.{vC} C] [Abelian C]
  [EnoughInjectives C] [HasCountableProducts C] [CountableAB4Star C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives D] [HasCountableProducts D] [CountableAB4Star D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := InverseTower.enoughInjectives_inverseTower

/-- Coefficient comparison at the first-derived-limit end commutes with tail restriction. -/
@[reassoc]
theorem left_square (i : ℤ) :
    F.map (SequentialTailConnecting.derivedMap k (sequentialHomologyTower K i)) ≫
        SequentialHolimMilnorCoefficients.left F (SequentialTailDifference.tail k K) i =
      SequentialHolimMilnorCoefficients.left F K i ≫
        SequentialTailConnecting.derivedMap k
          (sequentialHomologyTower (SequentialHolimMilnorCoefficients.mapped F K) i) := by
  have hcoefficient := SequentialTailConnecting.derivedMap_coefficient_square k F
    (sequentialHomologyTower K i)
  have hnatural := SequentialTailConnecting.derivedMap_naturality k
    (SequentialHolimMilnorCoefficients.homologyTowerIso F K i).hom
  change F.map (SequentialTailConnecting.derivedMap k (sequentialHomologyTower K i)) ≫
      SequentialCoefficient.comparison F
        (SequentialTailDifference.tail k (sequentialHomologyTower K i)) ≫
      SequentialCoefficient.derivedOne.map
        (Functor.whiskerLeft (SequentialCofinalIndex.tail k).functor
          (SequentialHolimMilnorCoefficients.homologyTowerIso F K i).hom) =
    (SequentialCoefficient.comparison F (sequentialHomologyTower K i) ≫
      SequentialCoefficient.derivedOne.map
        (SequentialHolimMilnorCoefficients.homologyTowerIso F K i).hom) ≫
      SequentialTailConnecting.derivedMap k
        (sequentialHomologyTower (SequentialHolimMilnorCoefficients.mapped F K) i)
  rw [← Category.assoc, hcoefficient, Category.assoc, ← hnatural, ← Category.assoc]

/-- Coefficient comparison at the ordinary-limit end commutes with tail restriction. -/
@[reassoc]
theorem right_square (j : ℤ) :
    F.map (limit.pre (sequentialHomologyTower K j)
        (SequentialCofinalIndex.tail k).functor) ≫
        SequentialHolimMilnorCoefficients.right F (SequentialTailDifference.tail k K) j =
      SequentialHolimMilnorCoefficients.right F K j ≫
        limit.pre
          (sequentialHomologyTower (SequentialHolimMilnorCoefficients.mapped F K) j)
          (SequentialCofinalIndex.tail k).functor := by
  apply limit.hom_ext
  intro n
  calc
    _ = F.map (limit.pre (sequentialHomologyTower K j)
          (SequentialCofinalIndex.tail k).functor) ≫
        F.map (limit.π (sequentialHomologyTower (SequentialTailDifference.tail k K) j) n) ≫
        (NativeCoefficientHomology.iso F (K.obj (op (n.unop + k))) j).hom := by
      rw [Category.assoc, SequentialHolimMilnorCoefficients.right_projection]
    _ = F.map (limit.pre (sequentialHomologyTower K j)
          (SequentialCofinalIndex.tail k).functor ≫
        limit.π (sequentialHomologyTower (SequentialTailDifference.tail k K) j) n) ≫
        (NativeCoefficientHomology.iso F (K.obj (op (n.unop + k))) j).hom := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (limit.π (sequentialHomologyTower K j) (op (n.unop + k))) ≫
        (NativeCoefficientHomology.iso F (K.obj (op (n.unop + k))) j).hom := by
      rw [limit.pre_π]
    _ = SequentialHolimMilnorCoefficients.right F K j ≫
        limit.π (sequentialHomologyTower
          (SequentialHolimMilnorCoefficients.mapped F K) j) (op (n.unop + k)) := by
      rw [SequentialHolimMilnorCoefficients.right_projection]
    _ = _ := by rw [Category.assoc, limit.pre_π]

/-- Product preservation gives the inverse first-derived coefficient comparison
the same finite-tail naturality. -/
@[reassoc]
theorem left_square_inverse (i : ℤ)
    [PreservesLimit (Discrete.functor (fun n : ℕ => (K.obj (op n)).homology i)) F]
    [PreservesLimit (Discrete.functor
      (fun n : ℕ => ((SequentialTailDifference.tail k K).obj (op n)).homology i)) F] :
    SequentialTailConnecting.derivedMap k
        (sequentialHomologyTower (SequentialHolimMilnorCoefficients.mapped F K) i) ≫
        inv (SequentialHolimMilnorCoefficients.left F
          (SequentialTailDifference.tail k K) i) =
      inv (SequentialHolimMilnorCoefficients.left F K i) ≫
        F.map (SequentialTailConnecting.derivedMap k (sequentialHomologyTower K i)) := by
  apply (cancel_mono (SequentialHolimMilnorCoefficients.left F
    (SequentialTailDifference.tail k K) i)).1
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [left_square]
  simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- Preservation of the two homology-tower limits gives inverse coefficient
comparison naturality at the ordinary-limit end. -/
@[reassoc]
theorem right_square_inverse (j : ℤ)
    [PreservesLimit (sequentialHomologyTower K j) F]
    [PreservesLimit (sequentialHomologyTower (SequentialTailDifference.tail k K) j) F] :
    limit.pre
        (sequentialHomologyTower (SequentialHolimMilnorCoefficients.mapped F K) j)
        (SequentialCofinalIndex.tail k).functor ≫
        inv (SequentialHolimMilnorCoefficients.right F
          (SequentialTailDifference.tail k K) j) =
      inv (SequentialHolimMilnorCoefficients.right F K j) ≫
        F.map (limit.pre (sequentialHomologyTower K j)
          (SequentialCofinalIndex.tail k).functor) := by
  apply (cancel_mono (SequentialHolimMilnorCoefficients.right F
    (SequentialTailDifference.tail k K) j)).1
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [right_square]
  simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

end CochainComplex.SequentialTailMilnorNaturality
