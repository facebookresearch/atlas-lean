/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientSequence

/-!
# Tower and functor naturality of coefficient Milnor sequences

All three coefficient endpoint maps preserve actual maps of inverse towers.
An exact coefficient transformation preserves the same endpoint maps without
being invertible itself. Consequently the coefficient Milnor isomorphism
retains the original maps of Milnor sequences in both variables.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace HomologicalComplex.SequentialMilnorCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]
  {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : A ⟶ B) (n : ℤ)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

/-- Native homology tower comparisons preserve the original tower map. -/
theorem homologyTowerIso_tower_naturality :
    Functor.whiskerRight (sequentialHomologyTowerMap α n) Φ ≫ (homologyTowerIso Φ B n).hom =
      (homologyTowerIso Φ A n).hom ≫
        sequentialHomologyTowerMap (Functor.whiskerRight α F) n := by
  apply NatTrans.ext
  funext k
  exact (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality (α.app k)

/-- The preceding lim¹ endpoint preserves both original tower maps and
the native exact-functor homology comparisons. -/
@[reassoc]
theorem leftMap_tower_naturality :
    Φ.map (sequentialLimOneMap (sequentialHomologyTowerMap α (n - 1))) ≫ leftMap Φ B n =
      leftMap Φ A n ≫
        sequentialLimOneMap (sequentialHomologyTowerMap (Functor.whiskerRight α F) (n - 1)) := by
  simp only [leftMap, Category.assoc]
  rw [sequentialLimOneComparison_naturality_assoc, ← sequentialLimOneMap_comp,
    homologyTowerIso_tower_naturality, sequentialLimOneMap_comp]
  rfl

/-- The middle coefficient map preserves the actual map of inverse-limit
complexes, through native homology naturality and limit-post. -/
@[reassoc]
theorem middleMap_tower_naturality :
    Φ.map (homologyMap (lim.map α) n) ≫ limitHomologyMap Φ B n =
      limitHomologyMap Φ A n ≫ homologyMap (lim.map (Functor.whiskerRight α F)) n := by
  simp only [limitHomologyMap, Category.assoc]
  rw [← Category.assoc,
    (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality (lim.map α),
    Category.assoc, ← homologyMap_comp, limit.map_post, homologyMap_comp]
  rfl

/-- The current homology-limit endpoint preserves every original stage
of the mapped tower square. -/
@[reassoc]
theorem rightMap_tower_naturality :
    Φ.map (lim.map (sequentialHomologyTowerMap α n)) ≫ rightMap Φ B n =
      rightMap Φ A n ≫ lim.map (sequentialHomologyTowerMap (Functor.whiskerRight α F) n) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, rightMap_projection, ← Category.assoc, ← Φ.map_comp, limMap_π,
    Φ.map_comp, Category.assoc,
    (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n Φ).inv.naturality (α.app k)]
  rw [Category.assoc, limMap_π, ← Category.assoc, rightMap_projection]
  rfl

/-- The coefficient map of actual Milnor sequences preserves the original
map between two inverse towers. -/
@[reassoc]
theorem milnorMap_tower_naturality (hA : Epi (sequentialDifference A))
    (hB : Epi (sequentialDifference B)) :
    Φ.mapShortComplex.map (sequentialMilnorShortComplexMap hA hB α (n - 1) n (by omega)) ≫
        milnorMap Φ B hB n =
      milnorMap Φ A hA n ≫ sequentialMilnorShortComplexMap
        (difference_epi Φ A hA) (difference_epi Φ B hB)
          (Functor.whiskerRight α F) (n - 1) n (by omega) := by
  apply ShortComplex.hom_ext
  · change Φ.map (sequentialLimOneMap (sequentialHomologyTowerMap α (n - 1))) ≫ _ = _
    exact leftMap_tower_naturality Φ α n
  · change Φ.map (homologyMap (lim.map α) n) ≫ _ = _
    exact middleMap_tower_naturality Φ α n
  · change Φ.map (lim.map (sequentialHomologyTowerMap α n)) ≫ _ = _
    exact rightMap_tower_naturality Φ α n

variable (Ψ : C ⥤ D) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  [PreservesLimitsOfShape (Discrete ℕ) Ψ] [PreservesLimitsOfShape ℕᵒᵖ Ψ]
  (τ : Φ ⟶ Ψ) (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local notation "G" => Ψ.mapHomologicalComplex (.up ℤ)
local notation "t" => τ.mapHomologicalComplex (.up ℤ)

/-- A coefficient transformation preserves native homology tower maps,
without an isomorphism hypothesis on the transformation. -/
theorem homologyTowerIso_coefficient_naturality (n : ℤ) :
    Functor.whiskerLeft (sequentialHomologyTower A n) τ ≫ (homologyTowerIso Ψ A n).hom =
      (homologyTowerIso Φ A n).hom ≫ sequentialHomologyTowerMap (Functor.whiskerLeft A t) n := by
  apply NatTrans.ext
  funext k
  change τ.app ((A.obj k).sc n).homology ≫ (((A.obj k).sc n).mapHomologyIso Ψ).inv =
    (((A.obj k).sc n).mapHomologyIso Φ).inv ≫
      ShortComplex.homologyMap (((A.obj k).sc n).mapNatTrans τ)
  exact NatTrans.app_homology_comp_mapHomologyIso_inv τ ((A.obj k).sc n)

/-- Coefficient transformations preserve the actual preceding lim¹ map. -/
@[reassoc]
theorem leftMap_coefficient_naturality (n : ℤ) :
    τ.app (sequentialLimOne (sequentialHomologyTower A (n - 1))) ≫ leftMap Ψ A n =
      leftMap Φ A n ≫ sequentialLimOneMap
        (sequentialHomologyTowerMap (Functor.whiskerLeft A t) (n - 1)) := by
  simp only [leftMap, Category.assoc]
  rw [sequentialLimOneComparison_transformation_assoc, ← sequentialLimOneMap_comp,
    homologyTowerIso_coefficient_naturality, sequentialLimOneMap_comp]
  rfl

/-- The native limit-post maps retain the actual coefficient
transformation on the chosen inverse-limit complex. -/
private theorem limitPost_coefficient_square :
    t.app (limit A) ≫ limit.post A G =
      limit.post A F ≫ lim.map (Functor.whiskerLeft A t) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limit.post_π, Category.assoc, limMap_π,
    ← Category.assoc, limit.post_π]
  exact (t.naturality (limit.π A k)).symm

/-- Coefficient transformations preserve the middle endpoint through the
actual native homology comparison and the actual limit-post square. -/
@[reassoc]
theorem middleMap_coefficient_naturality (n : ℤ) :
    τ.app ((limit A).homology n) ≫ limitHomologyMap Ψ A n =
      limitHomologyMap Φ A n ≫ homologyMap (lim.map (Functor.whiskerLeft A t)) n := by
  have h := NatTrans.app_homology_comp_mapHomologyIso_inv τ ((limit A).sc n)
  simp only [limitHomologyMap, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, ← homologyMap_comp,
    limitPost_coefficient_square, homologyMap_comp]
  rfl

/-- Coefficient transformations preserve the current homology-limit
endpoint, with the same native comparison at each tower stage. -/
@[reassoc]
theorem rightMap_coefficient_naturality (n : ℤ) :
    τ.app (limit (sequentialHomologyTower A n)) ≫ rightMap Ψ A n =
      rightMap Φ A n ≫ lim.map (sequentialHomologyTowerMap (Functor.whiskerLeft A t) n) := by
  apply limit.hom_ext
  intro k
  have h := NatTrans.app_homology_comp_mapHomologyIso_inv τ ((A.obj k).sc n)
  rw [Category.assoc, rightMap_projection, ← Category.assoc, ← τ.naturality,
    Category.assoc, h]
  rw [Category.assoc, limMap_π, ← Category.assoc, rightMap_projection]
  rfl

/-- The coefficient transformation square holds for the entire actual
Milnor sequence, beyond separate endpoint object isomorphisms. -/
@[reassoc]
theorem milnorMap_coefficient_naturality (hA : Epi (sequentialDifference A)) (n : ℤ) :
    (sequentialMilnorShortComplex A hA (n - 1) n (by omega)).mapNatTrans τ ≫
        milnorMap Ψ A hA n =
      milnorMap Φ A hA n ≫ sequentialMilnorShortComplexMap
        (difference_epi Φ A hA) (difference_epi Ψ A hA)
          (Functor.whiskerLeft A t) (n - 1) n (by omega) := by
  apply ShortComplex.hom_ext
  · change τ.app (sequentialLimOne (sequentialHomologyTower A (n - 1))) ≫ _ = _
    exact leftMap_coefficient_naturality Φ Ψ τ A n
  · change τ.app ((limit A).homology n) ≫ _ = _
    exact middleMap_coefficient_naturality Φ Ψ τ A n
  · change τ.app (limit (sequentialHomologyTower A n)) ≫ _ = _
    exact rightMap_coefficient_naturality Φ Ψ τ A n

end HomologicalComplex.SequentialMilnorCoefficients
