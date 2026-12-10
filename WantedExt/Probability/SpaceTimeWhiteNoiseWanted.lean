/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExt.Probability.SpaceTimeWhiteNoiseWanted

/-- Two-dimensional Lebesgue measure restricted to nonnegative time. -/
noncomputable def spaceTimeVolume : Measure (ℝ × ℝ) :=
  volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.univ)

/-- A finite-measure Borel subset of the space-time half-plane. -/
def FiniteRegion (A : Set (ℝ × ℝ)) : Prop :=
  MeasurableSet A ∧ A ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ ∧ volume A ≠ ∞

/-- An isonormal extension of a set-indexed family, with linearity modulo almost-everywhere
equality and the real `L²` inner product as covariance. -/
def HasIsonormalExtension {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Set (ℝ × ℝ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ W : Lp ℝ 2 spaceTimeVolume → Ω → ℝ,
    IsGaussianProcess W P ∧
    (∀ f, MemLp (W f) 2 P ∧ ∫ ω, W f ω ∂P = 0) ∧
    (∀ f g, ∫ ω, W f ω * W g ω ∂P = inner ℝ f g) ∧
    (∀ f g, W (f + g) =ᵐ[P] fun ω ↦ W f ω + W g ω) ∧
    (∀ (c : ℝ) f, W (c • f) =ᵐ[P] fun ω ↦ c * W f ω) ∧
    ∀ (A : Set (ℝ × ℝ)) (hA : FiniteRegion A),
      ξ A =ᵐ[P] W (indicatorConstLp 2 hA.1
        (ne_top_of_le_ne_top hA.2.2 (Measure.restrict_apply_le _ _)) (1 : ℝ))

/-- Countable additivity in `L²`, martingales on finite-measure spatial Borel sets, and
martingale products for disjoint spatial sets. -/
def IsOrthogonalMartingaleMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Set (ℝ × ℝ) → Ω → ℝ) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (P : Measure Ω) : Prop :=
  (ξ ∅ =ᵐ[P] (0 : Ω → ℝ)) ∧
  (∀ A : ℕ → Set (ℝ × ℝ), (∀ n, FiniteRegion (A n)) →
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) → FiniteRegion (⋃ n, A n) →
      Filter.Tendsto (fun n ↦ ∫ ω,
        (ξ (⋃ k, A k) ω - ∑ k ∈ Finset.range n, ξ (A k) ω) ^ 2 ∂P)
        Filter.atTop (nhds 0)) ∧
  (∀ C : Set ℝ, MeasurableSet C → volume C ≠ ∞ →
    Martingale (fun t : ℝ≥0 ↦ ξ (Set.Icc (0 : ℝ) (t : ℝ) ×ˢ C)) F P) ∧
  ∀ C D : Set ℝ, MeasurableSet C → volume C ≠ ∞ →
    MeasurableSet D → volume D ≠ ∞ → Disjoint C D →
      Martingale (fun (t : ℝ≥0) ω ↦
        ξ (Set.Icc (0 : ℝ) (t : ℝ) ×ˢ C) ω *
        ξ (Set.Icc (0 : ℝ) (t : ℝ) ×ˢ D) ω) F P

/-- **Gaussian space-time white noise on `[0, ∞) × ℝ`**, specified as a predicate on a
set-indexed family on a filtered probability space satisfying the usual conditions.
The predicate holds exactly for orthogonal martingale measures admitting an isonormal
Gaussian extension to real `L²`, with centered Gaussian values and intersection-volume
covariance, measurable past values, and future values independent of the entire past
sigma-algebra. Countable additivity is in `L²`; spatial test sets and all space-time
indices are Borel and of finite Lebesgue measure, as in the martingale-measure definition.
Values on other sets are immaterial.

Sources: J. B. Walsh, *An introduction to stochastic partial differential equations*,
Lecture Notes in Mathematics 1180 (1986), Chapter 1,
https://doi.org/10.1007/BFb0074920; D. Khoshnevisan, *Analysis of Stochastic Partial
Differential Equations*, CBMS 119 (2014), Chapter 3, Section 3.1,
https://doi.org/10.1090/cbms/119. -/
def_wanted gaussianSpaceTimeWhiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) [F.IsComplete P] [F.IsRightContinuous] :
    { isWhiteNoise : (Set (ℝ × ℝ) → Ω → ℝ) → Prop //
      ∀ ξ, isWhiteNoise ξ ↔
        HasIsonormalExtension ξ P ∧
        IsOrthogonalMartingaleMeasure ξ F P ∧
        (∀ A, FiniteRegion A →
          Measurable (ξ A) ∧ HasGaussianLaw (ξ A) P ∧
          MemLp (ξ A) 2 P ∧ ∫ ω, ξ A ω ∂P = 0) ∧
        (∀ A B, FiniteRegion A → FiniteRegion B →
          ∫ ω, ξ A ω * ξ B ω ∂P = (volume (A ∩ B)).toReal) ∧
        (∀ (t : ℝ≥0) A, FiniteRegion A →
          A ⊆ Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ →
            @Measurable Ω ℝ (F t) inferInstance (ξ A)) ∧
        (∀ (t : ℝ≥0) B, FiniteRegion B →
          B ⊆ Set.Ioi (t : ℝ) ×ˢ Set.univ →
            Indep (MeasurableSpace.comap (ξ B) inferInstance) (F t) P) }

end MathlibExt.Probability.SpaceTimeWhiteNoiseWanted
