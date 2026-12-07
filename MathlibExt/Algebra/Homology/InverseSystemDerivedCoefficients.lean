/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemAcyclicComputations
public import MathlibExt.Algebra.Homology.SequentialHolimMilnorCoefficients
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnectingCoefficients
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Actual derived coefficient and homology-sequence maps for inverse systems

The native inverse-limit coefficient map is a natural transformation between
the additive functors lim⋙G and tower(G)⋙lim. Native bounded right derivation
therefore gives an actual coefficient map and its actual unit factor equation.
Its shift-compatible native triangle map gives the connecting-map naturality
for every native homological functor.

An injective system complex has actual adjacent transition sections. Additive
coefficients preserve those sections, so its coefficient image has lim-acyclic
degrees and an earned strict-limit/holim comparison, even when coefficient
transport has not been assumed to preserve injective system objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace CochainComplex.InverseSystemDerivedCoefficients

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [EnoughInjectives D] [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev leftFunctor : (ℕᵒᵖ ⥤ C) ⥤ D := lim (J := ℕᵒᵖ) (C := C) ⋙ G
abbrev rightFunctor : (ℕᵒᵖ ⥤ C) ⥤ D :=
  SequentialCoefficient.towerFunctor G ⋙ lim (J := ℕᵒᵖ) (C := D)

/-- The actual native coefficient inverse-limit natural transformation. -/
def limitComparison : leftFunctor G ⟶ rightFunctor G where
  app A := limit.post A G
  naturality a := SequentialConnectingCoefficients.limitMap_naturality G a

/-- The coefficient derived map is the actual native bounded derived
natural transformation of this original limit comparison. -/
def derivedMap : (leftFunctor G).rightDerivedFunctorPlus ⟶ (rightFunctor G).rightDerivedFunctorPlus :=
  (limitComparison G).rightDerivedFunctorPlus

/-- The actual native derived-unit square computes that map on bounded cochain objects. -/
@[reassoc]
theorem unit_factor (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    (leftFunctor G).rightDerivedFunctorPlusUnit.app K ≫
        (derivedMap G).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map ((limitComparison G).mapCochainComplexPlus.app K) ≫
        (rightFunctor G).rightDerivedFunctorPlusUnit.app K :=
  NatTrans.rightDerivedFunctorPlus_fac_app (limitComparison G) K

/-- Native shift-compatible derived coefficients act on actual native triangles. -/
def triangleMap (T : Triangle (DerivedCategory.Plus (ℕᵒᵖ ⥤ C))) :
    (leftFunctor G).rightDerivedFunctorPlus.mapTriangle.obj T ⟶
      (rightFunctor G).rightDerivedFunctorPlus.mapTriangle.obj T where
  hom₁ := (derivedMap G).app T.obj₁
  hom₂ := (derivedMap G).app T.obj₂
  hom₃ := (derivedMap G).app T.obj₃
  comm₁ := (derivedMap G).naturality T.mor₁
  comm₂ := (derivedMap G).naturality T.mor₂
  comm₃ := by
    dsimp
    simp only [Category.assoc, NatTrans.shift_app_comm (derivedMap G) (1 : ℤ) T.obj₁,
      NatTrans.naturality_assoc]

/-- Every native homological functor reads the actual derived coefficient
triangle map as connecting-map naturality in its long exact sequence. -/
@[reassoc]
theorem homologySequence_naturality {A : Type uA} [Category.{vA} A] [Abelian A]
    (H : DerivedCategory.Plus D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
    (T : Triangle (DerivedCategory.Plus (ℕᵒᵖ ⥤ C))) (i j : ℤ) (h : i + 1 = j) :
    (H.shift i).map (triangleMap G T).hom₃ ≫
        H.homologySequenceδ ((rightFunctor G).rightDerivedFunctorPlus.mapTriangle.obj T) i j h =
      H.homologySequenceδ ((leftFunctor G).rightDerivedFunctorPlus.mapTriangle.obj T) i j h ≫
        (H.shift j).map (triangleMap G T).hom₁ :=
  H.homologySequenceδ_naturality (triangleMap G T) i j h

/-- Actual coefficient system degrees, with the ordinary native whiskering functor. -/
abbrev mapped (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : CochainComplex (ℕᵒᵖ ⥤ D) ℤ :=
  ((SequentialCoefficient.towerFunctor G).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

/-- Coefficients preserve the actual adjacent sections of injective system degrees. -/
def mappedDegreeSections (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [∀ i : ℤ, Injective (I.X i)] :
    SequentialDegreeSections (InverseSystemInjectiveModels.tower (mapped G I)) :=
  fun i n => G.map (injectiveSplitTransition (I.X i) inferInstance n).section_

theorem mappedDegreeSections_id (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [∀ i : ℤ, Injective (I.X i)]
    (i : ℤ) (n : ℕ) :
    mappedDegreeSections G I i n ≫
      ((InverseSystemInjectiveModels.tower (mapped G I)).map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ := by
  change G.map (injectiveSplitTransition (I.X i) inferInstance n).section_ ≫
    G.map ((I.X i).map (homOfLE (Nat.le_succ n)).op) = _
  rw [← G.map_comp, (injectiveSplitTransition (I.X i) inferInstance n).id, G.map_id]

/-- The coefficient image is earned lim-acyclic from those actual sections,
with no injective-preservation or desired comparison-isomorphism assumption. -/
theorem mapped_injective_acyclic (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [∀ i : ℤ, Injective (I.X i)] :
    InverseSystemAcyclicComputations.acyclicDegrees (mapped G I) :=
  InverseSystemAcyclicComputations.acyclic_of_difference_epi (mapped G I)
    (epi_sequentialDifference_of_degree_sections (InverseSystemInjectiveModels.tower (mapped G I))
      (mappedDegreeSections G I) (mappedDegreeSections_id G I))

/-- The same actual mapped injective model therefore has an earned native
strict-limit/holim comparison. -/
theorem mapped_comparison_quasiIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    [∀ i : ℤ, Injective (I.X i)] : QuasiIso (InverseSystemInjectiveModels.comparison (mapped G I)) :=
  InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic (mapped G I)
    (mapped_injective_acyclic G I)

/-- The existing actual coefficient Milnor short-exact-system map is reused
for the same native tower; its three maps are the original derived, native
holim and ordinary limit coefficient maps. -/
abbrev milnorMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (i j : ℤ) (h : i + 1 = j) :=
  SequentialHolimMilnorCoefficients.map G (InverseSystemInjectiveModels.tower I) i j h

/-- The actual chosen strict-limit coefficient comparison and actual native
holim coefficient map commute with the original kernel comparison. -/
@[reassoc]
theorem strict_tower_coefficient_square (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SequentialStrictHolimComparison.comparison (InverseSystemInjectiveModels.tower I)) ≫
        sequentialHomotopyLimitCoefficientMap G (InverseSystemInjectiveModels.tower I) =
      limit.post (InverseSystemInjectiveModels.tower I) (G.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        SequentialStrictHolimComparison.comparison
          (InverseSystemInjectiveModels.tower I ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  SequentialStrictHolimComparison.coefficient_naturality G (InverseSystemInjectiveModels.tower I)

end CochainComplex.InverseSystemDerivedCoefficients
