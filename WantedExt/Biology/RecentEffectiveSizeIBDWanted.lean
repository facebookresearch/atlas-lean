/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Recent effective size from the IBD-shared genome fraction -/

@[expose] public section

namespace WantedExt.Biology.RecentEffectiveSizeIBDWanted

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open MathlibExt.Biology.PopulationGenetics.Coalescent

noncomputable section

universe u v w

/-- The fraction of sites with pairwise coalescence time strictly below `T`. -/
def ibdSharedFraction {Ω ι : Type*} (Γ : Finset ι) (t : ι → Ω → ℝ)
    (T : ℝ) (ω : Ω) : ℝ :=
  (Γ.card : ℝ)⁻¹ * ∑ γ ∈ Γ, (Set.Iio T).indicator (1 : ℝ → ℝ) (t γ ω)

/-- The mean shared fraction over the sampled pairs. -/
def meanIBDSharedFraction {Ω κ ι : Type*} (pairs : Finset κ) (Γ : Finset ι)
    (t : κ → ι → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  (pairs.card : ℝ)⁻¹ * ∑ p ∈ pairs, ibdSharedFraction Γ (t p) T ω

/-- The recent effective size estimate, meaningful when the mean shared fraction is positive. -/
def recentEffectiveSizeEstimate {Ω κ ι : Type*} (pairs : Finset κ) (Γ : Finset ι)
    (t : κ → ι → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  T / meanIBDSharedFraction pairs Γ t T ω

/-- The age likelihood for a segment of genetic length `l` Morgans and age `g` generations. -/
def ibdSegmentAgeLikelihood (l g : ℝ) : ℝ :=
  2 * g * Real.exp (-(2 * l * g))

/-- Recent effective size from the IBD-shared genome fraction. For constant `Ne > 0`,
generation time is `Ne * K.T 2` for the pairwise Kingman coalescent: `Ne` is its time scale
(the number of gene copies, `2N` in the diploid convention). This time has exponential law
with mean `Ne`, and its probability of being at most `T > 0` is the integrated density
`1 - exp (-T / Ne)`, asymptotically equivalent to `T / Ne` as `Ne` tends to infinity.

For any demographic model, a finite nonempty set of sites with common marginal law has
expected shared fraction equal to that law's probability below `T`; it equals the probability
at most `T` when the law has no atom at `T`. No independence of sites is assumed. Sampled
pairs are also finite and nonempty, and the estimate is `T` divided by their mean shared
fraction. A positive mean is required for a finite positive estimate; Lean's division gives
zero at zero mean.

The segment model assumes that length conditional on age `g > 0` has exponential law of
rate `2g`. Its age likelihood is `2g * exp (-2lg)`, with derivative
`2 * exp (-2lg) * (1 - 2lg)`. For positive observed length `l`, the unique maximum over
positive ages is `1 / (2l)`.

Source: J. Nait Saada et al., "Identity-by-descent detection across 487,409 British samples
reveals fine scale population structure and ultra-rare variant associations", Nature
Communications 11 (2020), 6130, Methods ("Estimating the age of an IBD segment" and
"Effective population size estimate"), https://doi.org/10.1038/s41467-020-19588-x. -/
public theorem_wanted recentEffectiveSize_ibdSharedFraction
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : KingmanTimes μ 2) (Ne T : ℝ) (hNe : 0 < Ne) (hT : 0 < T) :
    (HasLaw (fun ω => Ne * K.T 2 ω) (expMeasure Ne⁻¹) μ ∧
      (∫ ω, Ne * K.T 2 ω ∂μ) = Ne ∧
      μ.real {ω | Ne * K.T 2 ω ≤ T} =
        ∫ s in (0 : ℝ)..T, Ne⁻¹ * Real.exp (-s / Ne) ∧
      (∫ s in (0 : ℝ)..T, Ne⁻¹ * Real.exp (-s / Ne)) = 1 - Real.exp (-T / Ne) ∧
      (fun N : ℝ => μ.real {ω | N * K.T 2 ω ≤ T}) ~[atTop] (fun N => T / N)) ∧
    (∀ {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
      {ι : Type v} (Γ : Finset ι) (t : ι → Ω' → ℝ) (ν : Measure ℝ)
      (hΓ : Γ.Nonempty) (ht : ∀ γ ∈ Γ, HasLaw (t γ) ν P),
      (∫ ω, ibdSharedFraction Γ t T ω ∂P) = ν.real (Set.Iio T) ∧
        (ν {T} = 0 → (∫ ω, ibdSharedFraction Γ t T ω ∂P) = ν.real (Set.Iic T))) ∧
    (∀ {Ω' : Type u} {κ : Type w} {ι : Type v} (pairs : Finset κ) (Γ : Finset ι)
      (t : κ → ι → Ω' → ℝ) (ω : Ω') (hpairs : pairs.Nonempty) (hΓ : Γ.Nonempty)
      (hf : 0 < meanIBDSharedFraction pairs Γ t T ω),
      recentEffectiveSizeEstimate pairs Γ t T ω = T / meanIBDSharedFraction pairs Γ t T ω ∧
        T / recentEffectiveSizeEstimate pairs Γ t T ω = meanIBDSharedFraction pairs Γ t T ω) ∧
    (∀ {Ω' : Type u} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
      (length : Ω' → ℝ) (g : ℝ) (hg : 0 < g)
      (hLength : HasLaw length (expMeasure (2 * g)) P) (l : ℝ) (hl : 0 ≤ l),
      ibdSegmentAgeLikelihood l g = exponentialPDFReal (2 * g) l ∧
        HasDerivAt (ibdSegmentAgeLikelihood l)
          (2 * Real.exp (-(2 * l * g)) * (1 - 2 * l * g)) g ∧
        (0 < l → 0 < (2 * l)⁻¹ ∧
          ∀ a : ℝ, 0 < a →
            ibdSegmentAgeLikelihood l a ≤ ibdSegmentAgeLikelihood l (2 * l)⁻¹ ∧
              (ibdSegmentAgeLikelihood l a = ibdSegmentAgeLikelihood l (2 * l)⁻¹ ↔
                a = (2 * l)⁻¹)))

end

end WantedExt.Biology.RecentEffectiveSizeIBDWanted
