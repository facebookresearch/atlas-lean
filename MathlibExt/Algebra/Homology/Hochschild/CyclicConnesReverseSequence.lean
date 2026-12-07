/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBICoefficientComparison
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBIAlgebraNaturality

/-!
# The actual reverse cyclic-Connes short-exact comparison

The original reverse prefix and full maps induce the reverse cokernel map.
Their actual short-complex square gives native connecting-map coherence in
the reverse direction. Coefficient maps use the existing public coefficient
short-complex functor and preserve the same square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "c" => ComplexShape.down ℕ

/-- The reverse tail map is induced by the constructed reverse prefix and full maps. -/
def reverseTailComparison :
    (regularSequence k A).X₃ ⟶ (alternatingSequence k A).X₃ :=
  cokernel.map (regularSequence k A).f (alternatingSequence k A).f
    (prefixInclusion k A) (CyclicConnes.inclusion k A) (prefixInclusion_ι k A).symm

/-- The actual reverse comparison of the two original short exact sequences. -/
def reverseSequenceComparison : regularSequence k A ⟶ alternatingSequence k A where
  τ₁ := prefixInclusion k A
  τ₂ := CyclicConnes.inclusion k A
  τ₃ := reverseTailComparison k A
  comm₁₂ := prefixInclusion_ι k A
  comm₂₃ := (cokernel.π_map _ _ _ _ _).symm

/-- The reverse tail map is a quasi-isomorphism by the two actual reverse
homotopy-equivalence maps and the native short-exact theorem. -/
instance reverseTailComparison_quasiIso : QuasiIso (reverseTailComparison k A) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (reverseSequenceComparison k A)
    (regularSequence_shortExact k A) (alternatingSequence_shortExact k A)
    (prefixHomotopyEquiv k A).quasiIso_inv
    (CyclicConnes.comparisonHomotopyEquiv k A).quasiIso_inv

/-- The native reverse connecting-map comparison square. -/
@[reassoc]
theorem reverseNativeBoundary_comparison (i j : ℕ) (hij : c.Rel i j) :
    (regularSequence_shortExact k A).δ i j hij ≫
        HomologicalComplex.homologyMap (prefixInclusion k A) j =
      HomologicalComplex.homologyMap (reverseTailComparison k A) i ≫
        (alternatingSequence_shortExact k A).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality (reverseSequenceComparison k A)
    (regularSequence_shortExact k A) (alternatingSequence_shortExact k A) i j hij

/-- The reverse tail homology isomorphism is earned from its actual native
short-exact comparison map. -/
def reverseTailHomologyIso (n : ℕ) :
    (regularSequence k A).X₃.homology n ≅ (alternatingSequence k A).X₃.homology n :=
  asIso (HomologicalComplex.homologyMap (reverseTailComparison k A) n)

/-- The actual reverse coefficient short-complex transformation. -/
def reverseCoefficientSequenceComparison :
    regularCoefficientSequence k A ⟶ alternatingCoefficientSequence k A :=
  ChainComplex.coefficientShortComplexNatTrans k (regularSequence k A)
    (reverseSequenceComparison k A)

/-- Native reverse boundary coherence holds for every coefficient module,
including nonflat modules, through the actual earned sequence splittings. -/
@[reassoc]
theorem reverseCoefficientBoundary_comparison (M : ModuleCat.{max u w} k)
    (i j : ℕ) (hij : c.Rel i j) :
    (regularCoefficientSequence_shortExact k A M).δ i j hij ≫
        HomologicalComplex.homologyMap ((reverseCoefficientSequenceComparison k A).app M).τ₁ j =
      HomologicalComplex.homologyMap ((reverseCoefficientSequenceComparison k A).app M).τ₃ i ≫
        (alternatingCoefficientSequence_shortExact k A M).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((reverseCoefficientSequenceComparison k A).app M)
    (regularCoefficientSequence_shortExact k A M)
    (alternatingCoefficientSequence_shortExact k A M) i j hij

/-- The actual reverse prefix map is natural in unital algebra maps. -/
@[reassoc]
theorem prefixInclusion_algebra_naturality
    {B : Type v} [Ring B] [Algebra k B] (g : A →ₐ[k] B) :
    (regularSequenceAlgebraMap k g).τ₁ ≫ prefixInclusion k B =
      prefixInclusion k A ≫ (alternatingSequenceAlgebraMap k g).τ₁ := by
  apply (cancel_mono ((alternatingSequence k B).f)).1
  rw [Category.assoc, prefixInclusion_ι, ← Category.assoc,
    (regularSequenceAlgebraMap k g).comm₁₂, Category.assoc,
    CyclicConnes.inclusion_naturality, ← Category.assoc, ← prefixInclusion_ι,
    Category.assoc, ← (alternatingSequenceAlgebraMap k g).comm₁₂]

/-- The original reverse prefix/full/cokernel maps form a natural short-complex square. -/
@[reassoc]
theorem reverseSequenceComparison_algebra_naturality
    {B : Type v} [Ring B] [Algebra k B] (g : A →ₐ[k] B) :
    regularSequenceAlgebraMap k g ≫ reverseSequenceComparison k B =
      reverseSequenceComparison k A ≫ alternatingSequenceAlgebraMap k g := by
  apply ShortComplex.Hom.ext
  · simp only [ShortComplex.comp_τ₁]
    exact prefixInclusion_algebra_naturality k A g
  · simp only [ShortComplex.comp_τ₂]
    exact CyclicConnes.inclusion_naturality k g
  · simp only [ShortComplex.comp_τ₃]
    apply (cancel_epi ((regularSequence k A).g)).1
    rw [← Category.assoc, ← (regularSequenceAlgebraMap k g).comm₂₃,
      Category.assoc, ← (reverseSequenceComparison k B).comm₂₃, ← Category.assoc,
      CyclicConnes.inclusion_naturality, Category.assoc,
      (alternatingSequenceAlgebraMap k g).comm₂₃, ← Category.assoc,
      (reverseSequenceComparison k A).comm₂₃, Category.assoc]

end ModuleCat.Algebra.Homology.Hochschild.CyclicConnes.SBIComparison
