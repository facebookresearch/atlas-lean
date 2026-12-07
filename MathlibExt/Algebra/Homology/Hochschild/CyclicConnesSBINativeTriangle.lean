/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBIChainComparison
public import MathlibExt.Algebra.Homology.PartialTotalStep
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Tactic

/-!
# Native triangle boundary of the actual SBI short-exact comparison

The native negative-degree embedding takes the actual nonnegative chain
sequences to integer cochain sequences. Native short-exact cone comparisons
identify their connecting maps with the homotopy-category triangle boundaries.
Both the cone square and connecting-map square use the actual constructed
short-complex comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "C" => ModuleCat.{max u v} k
local notation "E" => ComplexShape.embeddingDownNat.extendFunctor C

/-- The actual alternating sequence in its native negative cochain degrees. -/
abbrev alternatingCochainSequence : ShortComplex (CochainComplex C ℤ) :=
  (alternatingSequence k A).map E

/-- The regular Connes sequence under the same native degree embedding. -/
abbrev regularCochainSequence : ShortComplex (CochainComplex C ℤ) :=
  (regularSequence k A).map E

/-- Native exactness of the embedded alternating sequence. -/
theorem alternatingCochainSequence_shortExact :
    (alternatingCochainSequence k A).ShortExact :=
  ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingDownNat
    (alternatingSequence k A) (alternatingSequence_shortExact k A)

/-- Native exactness of the embedded regular sequence. -/
theorem regularCochainSequence_shortExact :
    (regularCochainSequence k A).ShortExact :=
  ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingDownNat
    (regularSequence k A) (regularSequence_shortExact k A)

/-- The actual embedded short-complex comparison. -/
def cochainSequenceComparison : alternatingCochainSequence k A ⟶ regularCochainSequence k A :=
  E.mapShortComplex.map (sequenceComparison k A)

/-- The original short-exact comparison induces the native mapping-cone square. -/
@[reassoc]
theorem nativeCone_comparison :
    CochainComplex.mappingCone.map (alternatingCochainSequence k A).f
        (regularCochainSequence k A).f
        (cochainSequenceComparison k A).τ₁ (cochainSequenceComparison k A).τ₂
        (cochainSequenceComparison k A).comm₁₂.symm ≫
      CochainComplex.mappingCone.descShortComplex (regularCochainSequence k A) =
    CochainComplex.mappingCone.descShortComplex (alternatingCochainSequence k A) ≫
      (cochainSequenceComparison k A).τ₃ :=
  CochainComplex.mappingCone.descShortComplex_naturality (cochainSequenceComparison k A)

/-- The native cone-to-cokernel comparison is earned from actual alternating exactness. -/
instance alternatingConeDesc_quasiIso :
    QuasiIso (CochainComplex.mappingCone.descShortComplex (alternatingCochainSequence k A)) :=
  CochainComplex.mappingCone.quasiIso_descShortComplex
    (alternatingCochainSequence_shortExact k A)

/-- The same native comparison is earned for the actual regular sequence. -/
instance regularConeDesc_quasiIso :
    QuasiIso (CochainComplex.mappingCone.descShortComplex (regularCochainSequence k A)) :=
  CochainComplex.mappingCone.quasiIso_descShortComplex
    (regularCochainSequence_shortExact k A)

/-- The actual alternating SBI connecting map is the native triangle boundary,
including its true negative degree and the native homology factor comparisons. -/
theorem alternatingNativeTriangleBoundary (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :
    (HomotopyCategory.homologyFunctor C (.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh (alternatingCochainSequence k A).f)
        (-(i : ℤ)) (-(j : ℤ)) (by change j + 1 = i at hij; omega) =
    (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (-(i : ℤ))).hom.app _ ≫
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex (alternatingCochainSequence k A)) (-(i : ℤ)) ≫
      (alternatingCochainSequence_shortExact k A).δ (-(i : ℤ)) (-(j : ℤ)) (by
        change j + 1 = i at hij
        omega) ≫
      (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (-(j : ℤ))).inv.app _ :=
  CochainComplex.mappingCone.homologySequenceδ_triangleh
    (alternatingCochainSequence_shortExact k A) _ _ _

/-- The actual embedded connecting-map square is the native short-exact
naturality theorem, with no triangle-output comparison assumed. -/
@[reassoc]
theorem nativeTriangleBoundary_comparison (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :
    (alternatingCochainSequence_shortExact k A).δ (-(i : ℤ)) (-(j : ℤ)) (by
        change j + 1 = i at hij
        omega) ≫
      HomologicalComplex.homologyMap (cochainSequenceComparison k A).τ₁ (-(j : ℤ)) =
    HomologicalComplex.homologyMap (cochainSequenceComparison k A).τ₃ (-(i : ℤ)) ≫
      (regularCochainSequence_shortExact k A).δ (-(i : ℤ)) (-(j : ℤ)) (by
        change j + 1 = i at hij
        omega) :=
  HomologicalComplex.HomologySequence.δ_naturality (cochainSequenceComparison k A)
    (alternatingCochainSequence_shortExact k A)
    (regularCochainSequence_shortExact k A) _ _ _

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
