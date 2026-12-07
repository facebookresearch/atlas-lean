/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBIChainComparison
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesNaturality

/-!
# Unital algebra naturality of the actual SBI comparison

The native partial-total maps give the two original short-complex algebra maps.
Uniqueness of the native exact-sequence lifts preserves their prefix square.
The actual cokernel square then preserves the whole short-exact comparison and
the calibrated original SBI boundary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k]
  {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- The native alternating short-complex map of an actual unital algebra map. -/
def alternatingSequenceAlgebraMap (g : A →ₐ[k] B) :
    alternatingSequence k A ⟶ alternatingSequence k B :=
  partialTotalCokernelShortComplexMap (CyclicConnes.alternatingBicomplexMap k g) 1

/-- The corresponding native regular Connes short-complex map. -/
def regularSequenceAlgebraMap (g : A →ₐ[k] B) :
    regularSequence k A ⟶ regularSequence k B :=
  partialTotalCokernelShortComplexMap
    ((CyclicConnes.regularMixed k A).connesBicomplexMap (CyclicConnes.regularAlgebraMap k g)) 0

/-- The actual native prefix lift preserves the algebra-map square. -/
@[reassoc]
theorem prefixProjection_algebra_naturality (g : A →ₐ[k] B) :
    (alternatingSequenceAlgebraMap k g).τ₁ ≫ prefixProjection k B =
      prefixProjection k A ≫ (regularSequenceAlgebraMap k g).τ₁ := by
  apply (cancel_mono ((regularSequence k B).f)).1
  rw [Category.assoc, prefixProjection_ι, ← Category.assoc,
    (alternatingSequenceAlgebraMap k g).comm₁₂, Category.assoc,
    CyclicConnes.projection_naturality, ← Category.assoc, ← prefixProjection_ι,
    Category.assoc, ← (regularSequenceAlgebraMap k g).comm₁₂]

/-- The complete actual SBI short-exact comparison is natural in unital algebra maps. -/
@[reassoc]
theorem sequenceComparison_algebra_naturality (g : A →ₐ[k] B) :
    alternatingSequenceAlgebraMap k g ≫ sequenceComparison k B =
      sequenceComparison k A ≫ regularSequenceAlgebraMap k g := by
  apply ShortComplex.Hom.ext
  · simp only [ShortComplex.comp_τ₁]
    exact prefixProjection_algebra_naturality k g
  · simp only [ShortComplex.comp_τ₂]
    exact CyclicConnes.projection_naturality k g
  · simp only [ShortComplex.comp_τ₃]
    apply (cancel_epi ((alternatingSequence k A).g)).1
    rw [← Category.assoc, ← (alternatingSequenceAlgebraMap k g).comm₂₃,
      Category.assoc, ← (sequenceComparison k B).comm₂₃, ← Category.assoc,
      CyclicConnes.projection_naturality, Category.assoc,
      (regularSequenceAlgebraMap k g).comm₂₃, ← Category.assoc,
      (sequenceComparison k A).comm₂₃, Category.assoc]

/-- Native connecting-map algebra naturality on the original alternating sequence. -/
@[reassoc]
theorem alternatingNativeBoundary_algebra_naturality (g : A →ₐ[k] B)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (alternatingSequence_shortExact k A).δ i j hij ≫
        HomologicalComplex.homologyMap (alternatingSequenceAlgebraMap k g).τ₁ j =
      HomologicalComplex.homologyMap (alternatingSequenceAlgebraMap k g).τ₃ i ≫
        (alternatingSequence_shortExact k B).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality (alternatingSequenceAlgebraMap k g)
    (alternatingSequence_shortExact k A) (alternatingSequence_shortExact k B) i j hij

/-- The original alternating SBI boundary is natural in the actual algebra
map, with the original ordinary coefficient map on the target. -/
@[reassoc]
theorem actualAlternatingBoundary_algebra_naturality (g : A →ₐ[k] B) (n : ℕ) :
    HomologicalComplex.homologyMap (CyclicConnes.alternatingAlgebraMap k g) n ≫
        actualAlternatingBoundary k B n =
      actualAlternatingBoundary k A n ≫ HomologicalComplex.homologyMap
        (CyclicConnes.regularAlgebraMap k g).underlying (n + 1) := by
  rw [actualAlternatingBoundary_comparison, actualAlternatingBoundary_comparison,
    ← Category.assoc, CyclicConnes.comparisonHomology_naturality, Category.assoc]
  have h := ((MixedComplex.connesSBIDiagramFunctor
    (C := ModuleCat.{max u v} k)).map (CyclicConnes.regularAlgebraMap k g)).B_naturality n
  have hc := MixedComplex.connesCyclicMap_hcMap (CyclicConnes.regularAlgebraMap k g) n
  change _ ≫ HomologicalComplex.homologyMap (CyclicConnes.regularTotalMap k g) n ≫
      (CyclicConnes.regularMixed k B).connesSBIPresentation.B n = _
  rw [← hc]
  exact congrArg (fun f =>
    ((CyclicConnes.comparisonHomotopyEquiv k A).toHomologyIso n).hom ≫ f) h.symm

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
