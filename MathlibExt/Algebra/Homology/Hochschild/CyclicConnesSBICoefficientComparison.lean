/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBIChainComparison
public import MathlibExt.Algebra.Homology.ChainComplex.CoefficientSequences

/-!
# Ground-coefficient naturality of the actual SBI boundary square

The native retained-cell retractions split both short exact sequences in each
degree. The public coefficient-sequence functor therefore tensors them with
arbitrary ground modules. Native mapped homotopies earn the first and middle
comparison quasi-isomorphisms; the native short-exact theorem earns the tail
comparison. The actual connecting maps remain natural in coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "C" => ModuleCat.{max u v} k
local notation "E" => ModuleCat.{max u v w} k
local notation "c" => ComplexShape.down ℕ
local notation "K" => NonUnital.cyclicBicomplex k A
local notation "L" => (CyclicConnes.regularMixed k A).connesBicomplex

/-- The original alternating SBI short complex, as the actual public coefficient functor. -/
abbrev alternatingCoefficientSequence :
    ModuleCat.{max u w} k ⥤ ShortComplex (ChainComplex E ℕ) :=
  ChainComplex.coefficientShortComplexFunctor k (alternatingSequence k A)

/-- The corresponding original regular Connes coefficient sequence. -/
abbrev regularCoefficientSequence :
    ModuleCat.{max u w} k ⥤ ShortComplex (ChainComplex E ℕ) :=
  ChainComplex.coefficientShortComplexFunctor k (regularSequence k A)

/-- The actual alternating coefficient sequence is short exact for every module,
using the earned degreewise retained-cell splitting. -/
theorem alternatingCoefficientSequence_shortExact (M : ModuleCat.{max u w} k) :
    ((alternatingCoefficientSequence k A).obj M).ShortExact :=
  ChainComplex.coefficientShortComplexFunctor_shortExact k (alternatingSequence k A)
    (K.partialTotalCokernelDegreeSplitting 1) M

/-- The actual regular coefficient sequence is short exact by the same native splitting. -/
theorem regularCoefficientSequence_shortExact (M : ModuleCat.{max u w} k) :
    ((regularCoefficientSequence k A).obj M).ShortExact :=
  ChainComplex.coefficientShortComplexFunctor_shortExact k (regularSequence k A)
    (L.partialTotalCokernelDegreeSplitting 0) M

/-- The actual comparison of the two coefficient-sequence functors. -/
def coefficientSequenceComparison :
    alternatingCoefficientSequence k A ⟶ regularCoefficientSequence k A :=
  ChainComplex.coefficientShortComplexNatTrans k (alternatingSequence k A)
    (sequenceComparison k A)

/-- The original prefix homotopy equivalence survives actual coefficient tensoring. -/
def coefficientPrefixHomotopyEquiv (M : ModuleCat.{max u w} k) :
    HomotopyEquiv ((alternatingCoefficientSequence k A).obj M).X₁
      ((regularCoefficientSequence k A).obj M).X₁ :=
  ((ModuleCat.tensorBifunctorAt k).obj M).mapHomotopyEquiv (prefixHomotopyEquiv k A)

/-- The original full homotopy equivalence survives the same arbitrary coefficient. -/
def coefficientFullHomotopyEquiv (M : ModuleCat.{max u w} k) :
    HomotopyEquiv ((alternatingCoefficientSequence k A).obj M).X₂
      ((regularCoefficientSequence k A).obj M).X₂ :=
  ((ModuleCat.tensorBifunctorAt k).obj M).mapHomotopyEquiv
    (CyclicConnes.comparisonHomotopyEquiv k A)

/-- The tail coefficient comparison is a quasi-isomorphism, forced by the
two actual mapped homotopy equivalences and native short exactness. -/
instance coefficientTail_quasiIso (M : ModuleCat.{max u w} k) :
    QuasiIso ((coefficientSequenceComparison k A).app M).τ₃ :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    ((coefficientSequenceComparison k A).app M)
    (alternatingCoefficientSequence_shortExact k A M)
    (regularCoefficientSequence_shortExact k A M)
    (coefficientPrefixHomotopyEquiv k A M).quasiIso_hom
    (coefficientFullHomotopyEquiv k A M).quasiIso_hom

/-- The actual homology comparison of the two coefficient tails. -/
def coefficientTailHomologyIso (M : ModuleCat.{max u w} k) (n : ℕ) :
    ((alternatingCoefficientSequence k A).obj M).X₃.homology n ≅
      ((regularCoefficientSequence k A).obj M).X₃.homology n :=
  asIso (HomologicalComplex.homologyMap ((coefficientSequenceComparison k A).app M).τ₃ n)

/-- The native connecting-map comparison square on every actual coefficient sequence. -/
@[reassoc]
theorem coefficientNativeBoundary_comparison (M : ModuleCat.{max u w} k)
    (i j : ℕ) (hij : c.Rel i j) :
    (alternatingCoefficientSequence_shortExact k A M).δ i j hij ≫
        HomologicalComplex.homologyMap ((coefficientSequenceComparison k A).app M).τ₁ j =
      HomologicalComplex.homologyMap ((coefficientSequenceComparison k A).app M).τ₃ i ≫
        (regularCoefficientSequence_shortExact k A M).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((coefficientSequenceComparison k A).app M)
    (alternatingCoefficientSequence_shortExact k A M)
    (regularCoefficientSequence_shortExact k A M) i j hij

/-- The original alternating connecting maps are natural in every actual coefficient map. -/
@[reassoc]
theorem alternatingCoefficientBoundary_naturality
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N)
    (i j : ℕ) (hij : c.Rel i j) :
    (alternatingCoefficientSequence_shortExact k A M).δ i j hij ≫
        HomologicalComplex.homologyMap ((alternatingCoefficientSequence k A).map f).τ₁ j =
      HomologicalComplex.homologyMap ((alternatingCoefficientSequence k A).map f).τ₃ i ≫
        (alternatingCoefficientSequence_shortExact k A N).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((alternatingCoefficientSequence k A).map f)
    (alternatingCoefficientSequence_shortExact k A M)
    (alternatingCoefficientSequence_shortExact k A N) i j hij

/-- The regular connecting maps have the same actual coefficient naturality. -/
@[reassoc]
theorem regularCoefficientBoundary_naturality
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N)
    (i j : ℕ) (hij : c.Rel i j) :
    (regularCoefficientSequence_shortExact k A M).δ i j hij ≫
        HomologicalComplex.homologyMap ((regularCoefficientSequence k A).map f).τ₁ j =
      HomologicalComplex.homologyMap ((regularCoefficientSequence k A).map f).τ₃ i ≫
        (regularCoefficientSequence_shortExact k A N).δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((regularCoefficientSequence k A).map f)
    (regularCoefficientSequence_shortExact k A M)
    (regularCoefficientSequence_shortExact k A N) i j hij

/-- The tail comparisons themselves are natural on actual coefficient homology,
before or after taking their earned inverses. -/
@[reassoc]
theorem coefficientTailHomologyIso_naturality
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap ((alternatingCoefficientSequence k A).map f).τ₃ n ≫
        (coefficientTailHomologyIso k A N n).hom =
      (coefficientTailHomologyIso k A M n).hom ≫
        HomologicalComplex.homologyMap ((regularCoefficientSequence k A).map f).τ₃ n := by
  have h := congrArg (fun φ => φ.τ₃) ((coefficientSequenceComparison k A).naturality f)
  simpa only [ShortComplex.comp_τ₃, coefficientTailHomologyIso, asIso_hom,
    HomologicalComplex.homologyMap_comp] using
      congrArg (fun a => HomologicalComplex.homologyMap a n) h

end ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
