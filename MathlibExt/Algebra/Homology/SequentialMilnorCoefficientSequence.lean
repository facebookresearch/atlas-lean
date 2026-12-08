/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientEndpoints

/-!
# Coefficient compatibility of the actual Milnor injection and edge

The lim¹ quotient characteristic equation reduces injection compatibility
to the original exact-functor connecting-map square. Projection to every
homology tower stage proves edge compatibility. The resulting isomorphism
of actual Milnor sequences uses the three earned endpoint maps, keeping
the original signed difference, connecting boundary and edge projections.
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
  (A : ℕᵒᵖ ⥤ CochainComplex C ℤ) (hA : Epi (sequentialDifference A)) (n : ℤ)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

/-- The canonical lim¹ coefficient map commutes with the actual Milnor
injection, by its original quotient and connecting-map equations. -/
@[reassoc]
theorem injection_square :
    leftMap Φ A n ≫
        sequentialMilnorInjection (A ⋙ F) (difference_epi Φ A hA) (n - 1) n (by omega) =
      Φ.map (sequentialMilnorInjection A hA (n - 1) n (by omega)) ≫
        limitHomologyMap Φ A n := by
  apply (cancel_epi (Φ.map (sequentialLimOneπ (sequentialHomologyTower A (n - 1))))).1
  calc
    Φ.map (sequentialLimOneπ (sequentialHomologyTower A (n - 1))) ≫
        (leftMap Φ A n ≫ sequentialMilnorInjection (A ⋙ F)
          (difference_epi Φ A hA) (n - 1) n (by omega)) =
      homologyProductMap Φ A (n - 1) ≫
        (sequentialLimOneπ (sequentialHomologyTower (A ⋙ F) (n - 1)) ≫
          sequentialMilnorInjection (A ⋙ F) (difference_epi Φ A hA) (n - 1) n (by omega)) := by
      simp only [leftMap, homologyProductMap, Category.assoc]
      rw [map_sequentialLimOneπ_comp_comparison_assoc, sequentialLimOneπ_comp_map_assoc]
    _ = homologyProductMap Φ A (n - 1) ≫
        (sequentialProductHomologyIso (A ⋙ F) (n - 1)).inv ≫
          sequentialLimitHomologyBoundary (A ⋙ F) (difference_epi Φ A hA)
            (n - 1) n (by omega) := by
      rw [sequentialMilnorInjection_π]
    _ = Φ.map (sequentialProductHomologyIso A (n - 1)).inv ≫
        productHomologyMap Φ A (n - 1) ≫
          sequentialLimitHomologyBoundary (A ⋙ F) (difference_epi Φ A hA)
            (n - 1) n (by omega) := by
      rw [← Category.assoc, homologyProductMap_inverse, Category.assoc]
    _ = Φ.map (sequentialProductHomologyIso A (n - 1)).inv ≫
        Φ.map (sequentialLimitHomologyBoundary A hA (n - 1) n (by omega)) ≫
          limitHomologyMap Φ A n := by
      rw [boundary_square]
    _ = Φ.map (sequentialLimOneπ (sequentialHomologyTower A (n - 1))) ≫
        (Φ.map (sequentialMilnorInjection A hA (n - 1) n (by omega)) ≫
          limitHomologyMap Φ A n) := by
      rw [← Category.assoc, ← Φ.map_comp, ← sequentialMilnorInjection_π,
        Φ.map_comp, Category.assoc]

/-- The current limit coefficient map retains every actual finite
homology projection of the Milnor edge. -/
@[reassoc]
theorem edge_square :
    limitHomologyMap Φ A n ≫
        sequentialMilnorEdge (A ⋙ F) (difference_epi Φ A hA) (n - 1) n (by omega) =
      Φ.map (sequentialMilnorEdge A hA (n - 1) n (by omega)) ≫ rightMap Φ A n := by
  apply limit.hom_ext
  rintro ⟨k⟩
  rw [Category.assoc, sequentialMilnorEdge_π, limitHomologyMap_projection,
    Category.assoc, rightMap_projection, ← Category.assoc, ← Φ.map_comp,
    sequentialMilnorEdge_π]

/-- The actual coefficient map of Milnor short complexes has the
original lim¹, limit-homology and homology-limit maps as its components. -/
def milnorMap :
    (sequentialMilnorShortComplex A hA (n - 1) n (by omega)).map Φ ⟶
      sequentialMilnorShortComplex (A ⋙ F) (difference_epi Φ A hA) (n - 1) n (by omega) where
  τ₁ := leftMap Φ A n
  τ₂ := limitHomologyMap Φ A n
  τ₃ := rightMap Φ A n
  comm₁₂ := injection_square Φ A hA n
  comm₂₃ := edge_square Φ A hA n

/-- The three earned endpoint isomorphisms give an isomorphism of the
actual Milnor sequences, with no sequence isomorphism input. -/
def milnorIso :
    (sequentialMilnorShortComplex A hA (n - 1) n (by omega)).map Φ ≅
      sequentialMilnorShortComplex (A ⋙ F) (difference_epi Φ A hA) (n - 1) n (by omega) :=
  ShortComplex.isoMk (leftIso Φ A n) (middleIso Φ A n) (rightIso Φ A n)
    (by simpa only [leftIso_hom, middleIso_hom] using (milnorMap Φ A hA n).comm₁₂)
    (by simpa only [middleIso_hom, rightIso_hom] using (milnorMap Φ A hA n).comm₂₃)

/-- Its forward map is the actual coefficient map already specified by
native endpoint formulas. -/
@[simp]
theorem milnorIso_hom : (milnorIso Φ A hA n).hom = milnorMap Φ A hA n := by
  apply ShortComplex.hom_ext
  · exact leftIso_hom Φ A n
  · exact middleIso_hom Φ A n
  · exact rightIso_hom Φ A n

/-- The left component is the actual preceding-homology lim¹ comparison. -/
@[simp]
theorem milnorMap_first : (milnorMap Φ A hA n).τ₁ = leftMap Φ A n := rfl

/-- The middle component is native homology of the actual limit-post map. -/
@[simp]
theorem milnorMap_middle : (milnorMap Φ A hA n).τ₂ = limitHomologyMap Φ A n := rfl

/-- The right component retains the current homology tower limit map. -/
@[simp]
theorem milnorMap_last : (milnorMap Φ A hA n).τ₃ = rightMap Φ A n := rfl

/-- An actual tower isomorphism gives the existing isomorphism of Milnor
sequences, retaining its original chain, homology, lim¹ and limit maps. -/
def milnorTowerIso {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (hA : Epi (sequentialDifference A)) (hB : Epi (sequentialDifference B))
    (e : A ≅ B) (n : ℤ) :
    sequentialMilnorShortComplex A hA (n - 1) n (by omega) ≅
      sequentialMilnorShortComplex B hB (n - 1) n (by omega) where
  hom := sequentialMilnorShortComplexMap hA hB e.hom (n - 1) n (by omega)
  inv := sequentialMilnorShortComplexMap hB hA e.inv (n - 1) n (by omega)
  hom_inv_id := by
    rw [← sequentialMilnorShortComplexMap_comp, e.hom_inv_id,
      sequentialMilnorShortComplexMap_id]
  inv_hom_id := by
    rw [← sequentialMilnorShortComplexMap_comp, e.inv_hom_id,
      sequentialMilnorShortComplexMap_id]

end HomologicalComplex.SequentialMilnorCoefficients
