/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBICoefficientComparison
public import MathlibExt.Algebra.Homology.PartialTotalStep
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Tactic

/-!
# Native triangle boundary with arbitrary ground coefficients

The actual degreewise split coefficient SBI sequences remain short exact
under the native negative-degree cochain embedding. The native short-exact
mapping-cone boundary theorem identifies their connecting maps with the
homotopy-category triangle boundaries, including nonflat coefficient modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "C" => ModuleCat.{max u v w} k
local notation "E" => ComplexShape.embeddingDownNat.extendFunctor C

/-- The actual alternating coefficient sequence in its true negative cochain degrees. -/
def alternatingCoefficientCochainSequence (M : ModuleCat.{max u w} k) :
    ShortComplex (CochainComplex C ℤ) :=
  ((alternatingCoefficientSequence k A).obj M).map E

/-- The corresponding actual regular coefficient sequence. -/
def regularCoefficientCochainSequence (M : ModuleCat.{max u w} k) :
    ShortComplex (CochainComplex C ℤ) :=
  ((regularCoefficientSequence k A).obj M).map E

/-- Native exactness uses the actual earned coefficient sequence. -/
theorem alternatingCoefficientCochain_shortExact (M : ModuleCat.{max u w} k) :
    (alternatingCoefficientCochainSequence k A M).ShortExact :=
  ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingDownNat
    ((alternatingCoefficientSequence k A).obj M)
    (alternatingCoefficientSequence_shortExact k A M)

/-- Native exactness of the corresponding regular coefficient sequence. -/
theorem regularCoefficientCochain_shortExact (M : ModuleCat.{max u w} k) :
    (regularCoefficientCochainSequence k A M).ShortExact :=
  ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingDownNat
    ((regularCoefficientSequence k A).obj M)
    (regularCoefficientSequence_shortExact k A M)

/-- The actual coefficient comparison under the same native embedding. -/
def coefficientCochainComparison (M : ModuleCat.{max u w} k) :
    alternatingCoefficientCochainSequence k A M ⟶ regularCoefficientCochainSequence k A M :=
  E.mapShortComplex.map ((coefficientSequenceComparison k A).app M)

/-- The native cone comparison of the actual coefficient short-exact square. -/
@[reassoc]
theorem coefficientNativeCone_comparison (M : ModuleCat.{max u w} k) :
    CochainComplex.mappingCone.map (alternatingCoefficientCochainSequence k A M).f
        (regularCoefficientCochainSequence k A M).f
        (coefficientCochainComparison k A M).τ₁ (coefficientCochainComparison k A M).τ₂
        (coefficientCochainComparison k A M).comm₁₂.symm ≫
      CochainComplex.mappingCone.descShortComplex (regularCoefficientCochainSequence k A M) =
    CochainComplex.mappingCone.descShortComplex (alternatingCoefficientCochainSequence k A M) ≫
      (coefficientCochainComparison k A M).τ₃ :=
  CochainComplex.mappingCone.descShortComplex_naturality (coefficientCochainComparison k A M)

/-- The actual alternating coefficient boundary is the native triangle boundary,
with both native homology factor comparisons and original negative degrees. -/
theorem coefficientNativeTriangleBoundary (M : ModuleCat.{max u w} k)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (HomotopyCategory.homologyFunctor C (.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh (alternatingCoefficientCochainSequence k A M).f)
        (-(i : ℤ)) (-(j : ℤ)) (by change j + 1 = i at hij; omega) =
    (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (-(i : ℤ))).hom.app _ ≫
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex
          (alternatingCoefficientCochainSequence k A M)) (-(i : ℤ)) ≫
      (alternatingCoefficientCochain_shortExact k A M).δ (-(i : ℤ)) (-(j : ℤ)) (by
        change j + 1 = i at hij
        omega) ≫
      (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (-(j : ℤ))).inv.app _ :=
  CochainComplex.mappingCone.homologySequenceδ_triangleh
    (alternatingCoefficientCochain_shortExact k A M) _ _ _

/-- Native coefficient connecting maps give the actual embedded boundary comparison square. -/
@[reassoc]
theorem coefficientNativeTriangle_comparison (M : ModuleCat.{max u w} k)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (alternatingCoefficientCochain_shortExact k A M).δ (-(i : ℤ)) (-(j : ℤ)) (by
        change j + 1 = i at hij
        omega) ≫
      HomologicalComplex.homologyMap (coefficientCochainComparison k A M).τ₁ (-(j : ℤ)) =
    HomologicalComplex.homologyMap (coefficientCochainComparison k A M).τ₃ (-(i : ℤ)) ≫
      (regularCoefficientCochain_shortExact k A M).δ (-(i : ℤ)) (-(j : ℤ)) (by
        change j + 1 = i at hij
        omega) :=
  HomologicalComplex.HomologySequence.δ_naturality (coefficientCochainComparison k A M)
    (alternatingCoefficientCochain_shortExact k A M)
    (regularCoefficientCochain_shortExact k A M) _ _ _

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
