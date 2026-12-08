/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialCompletionCoefficients
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality

/-!
# Naturality of sequential homotopy limits in the coefficient functor

For additive functors Φ, Ψ : C → D, a natural transformation τ : Φ → Ψ
induces a map between the homotopy limits of their images of a tower.
The product and homotopy-limit coefficient comparisons are natural in τ.

The two shifted-cone components occur in degrees n and n - 1.
The naturality identities use the canonical product comparisons
and hold for every τ.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasCountableProducts (CochainComplex D ℤ)]

/-- A tower map commutes with the first shifted-cone projection in degree n. -/
@[reassoc]
theorem sequentialHomotopyLimitMap_first {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (α : A ⟶ B) (n : ℤ) :
    (sequentialHomotopyLimitMap α).f n ≫ sequentialHomotopyLimitFirst B n =
      sequentialHomotopyLimitFirst A n ≫ (sequentialProductMap α).f n := by
  simpa only [sequentialHomotopyLimitMap, sequentialHomotopyLimitFirst,
    CochainComplex.shiftFunctor_map_f'] using
      sequentialHomotopyLimitConeMap_first α (n - 1) n (by omega)

/-- A tower map commutes with the second shifted-cone projection in degree n - 1. -/
@[reassoc]
theorem sequentialHomotopyLimitMap_second {A B : ℕᵒᵖ ⥤ CochainComplex C ℤ}
    (α : A ⟶ B) (n : ℤ) :
    (sequentialHomotopyLimitMap α).f n ≫ sequentialHomotopyLimitSecond B n =
      sequentialHomotopyLimitSecond A n ≫ (sequentialProductMap α).f (n - 1) := by
  simpa only [sequentialHomotopyLimitMap, sequentialHomotopyLimitSecond,
    CochainComplex.shiftFunctor_map_f'] using sequentialHomotopyLimitConeMap_second α (n - 1)

variable (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "G" => Ψ.mapHomologicalComplex (.up ℤ)
local notation "t" => τ.mapHomologicalComplex (.up ℤ)

/-- The sequential product comparison is natural in the coefficient transformation. -/
@[reassoc]
theorem sequentialProductComparison_coefficient_transformation :
    t.app (sequentialProduct A) ≫ piComparison G (fun k : ℕ => A.obj (op k)) =
      piComparison F (fun k : ℕ => A.obj (op k)) ≫
        sequentialProductMap (Functor.whiskerLeft A t) := by
  apply Pi.hom_ext
  intro k
  rw [Category.assoc, piComparison_π, Category.assoc, sequentialProductMap_π,
    ← Category.assoc, piComparison_π]
  exact (t.naturality (Pi.π (fun k : ℕ => A.obj (op k)) k)).symm

/-- The sequential homotopy-limit coefficient comparison is natural in the transformation τ. -/
@[reassoc]
theorem sequentialHomotopyLimitCoefficientMap_coefficient_transformation :
    t.app (sequentialHomotopyLimit A) ≫ sequentialHomotopyLimitCoefficientMap Ψ A =
      sequentialHomotopyLimitCoefficientMap Φ A ≫
        sequentialHomotopyLimitMap (Functor.whiskerLeft A t) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (mappingCone.ext_to_iff (sequentialDifference (A ⋙ G)) (n - 1) n (by omega) _ _).2
  constructor
  · have hp := congrArg (fun h => h.f n)
      (sequentialProductComparison_coefficient_transformation Φ Ψ τ A)
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f] at hp
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f, Category.assoc]
    rw [sequentialHomotopyLimitCoefficientMap_first, ← Category.assoc,
      ← τ.naturality, Category.assoc, hp]
    rw [sequentialHomotopyLimitMap_first, ← Category.assoc,
      sequentialHomotopyLimitCoefficientMap_first, Category.assoc]
  · have hp := congrArg (fun h => h.f (n - 1))
      (sequentialProductComparison_coefficient_transformation Φ Ψ τ A)
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f] at hp
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f, Category.assoc]
    rw [sequentialHomotopyLimitCoefficientMap_second, ← Category.assoc,
      ← τ.naturality, Category.assoc, hp]
    rw [sequentialHomotopyLimitMap_second, ← Category.assoc,
      sequentialHomotopyLimitCoefficientMap_second, Category.assoc]

end CochainComplex
