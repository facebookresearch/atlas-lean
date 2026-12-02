/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Data.ENat.Basic

/-!
# Coalescence in critical Galton–Watson processes with immigration
-/

@[expose] public section

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- An immigrant founder, identified by its arrival generation and index, and a descendant's
path of child indices. Different immigrants, including simultaneous arrivals, have distinct
roots. -/
structure Individual where
  arrival : ℕ
  immigrant : ℕ
  lineage : List ℕ
  deriving DecidableEq

/-- The generation in which an individual is born. -/
def birthGeneration (a : Individual) : ℕ := a.arrival + a.lineage.length

/-- The `count` immigrants arriving in generation `n`, indexed by `0, …, count - 1`. -/
def immigrants (n count : ℕ) : Finset Individual :=
  (Finset.range count).image (fun i => ⟨n, i, []⟩)

/-- The `count` children of `a`, with distinct child indices `0, …, count - 1`. -/
def children (a : Individual) (count : ℕ) : Finset Individual :=
  (Finset.range count).image (fun i => ⟨a.arrival, a.immigrant, a.lineage ++ [i]⟩)

/-- The pathwise population recursion for supplied offspring counts `ξ` and immigration
counts `I`: generation zero consists of its immigrants; each subsequent population consists
of the previous generation's children and the new immigrants. Its size satisfies `Z₀ = I₀`
and `Zₙ₊₁ = (∑ a ∈ population n, ξ n a) + Iₙ₊₁`, including when `Zₙ = 0`.
It is a genealogical GWPI when the offspring counts have a common probability law, the
immigration counts have a common probability law, and all these counts are jointly independent.
The recursion itself imposes no distributional or measurability conditions. -/
def population {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ) :
    ℕ → Ω → Finset Individual
  | 0, η => immigrants 0 (I 0 η)
  | n + 1, η =>
      (population ξ I n η).biUnion (fun a => children a (ξ n a η)) ∪
        immigrants (n + 1) (I (n + 1) η)

/-- All ancestors of an individual, including itself and its immigrant founder. -/
def ancestors (a : Individual) : Finset Individual :=
  (Finset.range (a.lineage.length + 1)).image
    (fun j => ⟨a.arrival, a.immigrant, a.lineage.take j⟩)

/-- The generation of the most recent common ancestor of a finite population, with infinity
when no common ancestor exists (also for the empty population). -/
noncomputable def coalescenceGeneration (G : Finset Individual) : ℕ∞ := by
  classical
  let common := (G.biUnion ancestors).filter (fun a => ∀ b ∈ G, a ∈ ancestors b)
  exact if common.Nonempty then ((common.sup birthGeneration : ℕ) : ℕ∞) else ⊤

/-- The arrival generation of the oldest immigrant family surviving in `G`, with infinity
if no family survives. -/
noncomputable def oldestImmigration (G : Finset Individual) : ℕ∞ :=
  G.inf (fun a => (a.arrival : ℕ∞))

/-- The fraction of ordered distinct pairs whose MRCA generation satisfies `event`.
The denominator is `|G| (|G| - 1)`, so sampling is uniform without replacement. The fraction
is zero when there are fewer than two individuals. -/
noncomputable def pairFraction (G : Finset Individual) (event : ℕ∞ → Prop) : ℝ := by
  classical
  let pairs := (G.product G).filter (fun ab => ab.1 ≠ ab.2)
  exact ((pairs.filter (fun ab => event (coalescenceGeneration {ab.1, ab.2}))).card : ℝ) /
    (pairs.card : ℝ)

/-- The raw quotient `(∫ η, pairFraction (population ξ I n η) event ∂P) /
P.real {η | 1 < (population ξ I n η).card}`. For a measurable population under a probability
law, with positive probability of size greater than one, this is the conditional probability
of `event` for the MRCA of a uniformly chosen ordered distinct pair. The integrand is zero
outside that conditioning event. Real division returns zero when the denominator is zero;
then the formula does not describe a conditional draw. A nonintegrable real integral is also
totalized to zero. -/
noncomputable def pairProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ) (n : ℕ) (event : ℕ∞ → Prop) : ℝ :=
  (∫ η, pairFraction (population ξ I n η) event ∂P) /
    P.real {η | 1 < (population ξ I n η).card}

/-- The raw real integral `∫ j, j² ∂p`, minus one. For a critical probability law `p` with
mean one and finite second moment, this is the offspring variance `σ²`. Without integrability
the integral is totalized to zero, so this expression is `-1`, not an infinite variance. -/
noncomputable def offspringVariance (p : Measure ℕ) : ℝ :=
  (∫ j : ℕ, (j : ℝ) ^ 2 ∂p) - 1

/-- The raw real integral `∫ j, j ∂b`. For a probability law `b` with finite first moment,
this is the immigration mean `β`; arbitrary measures need not be normalized. A nonintegrable
real integral is totalized to zero. -/
noncomputable def immigrationMean (b : Measure ℕ) : ℝ := ∫ j : ℕ, (j : ℝ) ∂b

/-- The raw quotient `2 * immigrationMean b / offspringVariance p`, with real division
returning zero at a zero denominator. Under the source's Assumption 1 (critical probability
offspring law, `0 < p₀ + p₁ < 1`, finite second moment; probability immigration law,
`b₀ < 1`, finite first moment), `σ² > 0`, `β > 0`, and this is the parameter `γ = 2β/σ² > 0`. -/
noncomputable def immigrationRatio (p b : Measure ℕ) : ℝ :=
  2 * immigrationMean b / offspringVariance p

/-- The measure on the positive half-line with density
`ENNReal.ofReal (γ / r * exp (-(2 * r / sigmaSq)))` against Lebesgue measure, and zero outside
that half-line. Thus the implemented density is the nonnegative part of the displayed real
expression. For `sigmaSq > 0` and `γ ≥ 0` it is `γ exp(-2r/sigmaSq)/r dr`; for `γ < 0` the
measure is zero. Real division is totalized also at `sigmaSq = 0`. In the source model both
parameters are positive: the intensity is sigma-finite but its total mass is infinite. -/
noncomputable def familyIntensity (sigmaSq γ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (γ / r * Real.exp (-(2 * r / sigmaSq))))

/-- A Poisson random measure on the positive half-line, specified by an a.e. measurable
measure-valued map supported there and a sigma-finite intensity restricted to that half-line.
Every finite-intensity measurable subset has a natural-number-valued Poisson count, and
disjoint such sets have jointly independent counts. Sigma-finiteness gives a countable cover
by finite-intensity sets, preventing untested infinite-intensity regions from carrying
arbitrary non-counting mass. Neither the total intensity nor the total number of atoms is
required to be finite. The probability-law interpretation assumes `Q` is a probability measure. -/
def IsFamilyPoissonMeasure {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    (W : Θ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  SigmaFinite (ν.restrict (Set.Ioi 0)) ∧
  AEMeasurable W Q ∧
  (∀ᵐ θ ∂Q, W θ (Set.Ioi (0 : ℝ)).compl = 0) ∧
  (∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioi 0 → ν s < ⊤ →
    HasLaw (fun θ => W θ s)
      (Measure.map (fun j : ℕ => (j : ℝ≥0∞))
        (poissonMeasure ⟨(ν s).toReal, ENNReal.toReal_nonneg⟩)) Q) ∧
  (∀ m : ℕ, ∀ s : Fin m → Set ℝ,
    (∀ i, MeasurableSet (s i) ∧ s i ⊆ Set.Ioi 0 ∧ ν (s i) < ⊤) →
    Pairwise (fun i j => Disjoint (s i) (s j)) →
    iIndepFun (fun i θ => W θ (s i)) Q)

/-- The raw measure functional `(∫ r, r² ∂μ) / (∫ r, r ∂μ)²`, defined for any measure `μ`.
For a realized counting measure of positive family sizes with finite first and second size
sums and positive first sum, it is the sum of squared family shares. Arbitrary measures need
not give a ratio in `[0,1]`. Nonintegrable real integrals and division by zero are totalized
to zero. The coalescence theorem applies it to a Poisson random measure of the stated intensity. -/
noncomputable def poissonFamilyRatio (μ : Measure ℝ) : ℝ :=
  (∫ r : ℝ, r ^ 2 ∂μ) / (∫ r : ℝ, r ∂μ) ^ 2

/-- The raw `Q`-integral of
`((∑ i < j, (ω i θ)²) + ∫ r, r² ∂μ) / ((∑ i < j, ω i θ) + ∫ r, r ∂μ)²`, with `j` and `μ`
fixed. Index zero denotes the source's first exponential variable. For a probability law `Q`
and i.i.d. exponential `ω i` of positive rate, this is the source's expectation `φ(j, μ)`
whenever the integrals make sense; the theorem uses rate `2/σ²` and realized Poisson family
measures. The definition imposes none of these laws, independence, or measurability conditions.
Nonintegrable real integrals and division by zero are totalized to zero. -/
noncomputable def phi {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    (ω : ℕ → Θ → ℝ) (j : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ θ, ((∑ i ∈ Finset.range j, (ω i θ) ^ 2) + ∫ r : ℝ, r ^ 2 ∂μ) /
    ((∑ i ∈ Finset.range j, ω i θ) + ∫ r : ℝ, r ∂μ) ^ 2 ∂Q

/-- **Coalescence limits for a critical Galton–Watson process with immigration.**
All offspring and immigration counts are jointly independent, with respective common
probability laws `p` and `b`. Assumption 1 is `0 < p₀ + p₁ < 1`, offspring mean one and finite
second moment, `b₀ < 1`, and finite immigration mean. It gives `σ² > 0`, `β > 0` and `γ = 2β/σ²`.
The probability of a pair's MRCA lying in `[k,n)`, conditional on `Zₙ > 1`,
tends to `E φ(Nᵤᴵ,W)` whenever `k/n → u ∈ (0,1)`. The conditional probability of a finite
pairwise MRCA tends to the expected Poisson squared-mass ratio; the conditional probability
of a finite common ancestor of the whole nonempty population tends to zero. The unconditional
probability that the oldest surviving immigrant family arrived after `k` tends to `(1-u)^γ`.
MRCA times are absolute generations, and distinct immigrant founders never coalesce.

The first limit quantifies its auxiliary data only at the selected `u`: the inner expectation
in `φ` uses i.i.d. exponential sizes of rate `2/σ²`; the outer expectation uses independent
`Nᵤᴵ` and `W`, where `W` is a Poisson random measure with intensity `γ exp(-2r/σ²)/r dr` and
`Nᵤᴵ` has negative binomial mass `negBinomialPMF γ (1-u) k` for every `k : ℕ`, including zero.
Since `φ` integrates with its count and measure fixed, no additional independence from its
inner integration variables is needed. The second limit needs only the Poisson random measure;
the whole-population and oldest-family limits need no auxiliary probability space or laws.

For `γ > 0` and `0 < u < 1`, the general Greenwood–Yule APIs
`ProbabilityTheory.poissonMixtureReal_gammaMeasure` and
`ProbabilityTheory.negBinomialReal_eq_negBinomialPMF`, at Gamma shape `γ` and rate `(1-u)/u`,
identify the negative binomial mass at every natural count, including zero. This identity does
not prescribe the law of an arbitrary supplied count; that law is a separate hypothesis.

Source: R.-L. Liu, Y.-X. Ren and Y. Wang, "Coalescence times for critical Galton–Watson processes
with immigration", Statistics and Probability Letters 210 (2024), 110121,
https://doi.org/10.1016/j.spl.2024.110121. Numbering from https://arxiv.org/abs/2307.07384v1:
Section 1, Assumption 1 and Theorems 1.1–1.2; Section 2, Corollary 2.6. -/
theorem_wanted tendsto_coalescence_immigration
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with
      | .inl n => I n
      | .inr (n, a) => ξ n a) P)
    (hp₀₁ : 0 < p.real {0} + p.real {1} ∧ p.real {0} + p.real {1} < 1)
    (hcritical : (∫ j : ℕ, (j : ℝ) ∂p) = 1)
    (hsecond : Integrable (fun j : ℕ => (j : ℝ) ^ 2) p)
    (hb₀ : b.real {0} < 1)
    (hmean : Integrable (fun j : ℕ => (j : ℝ)) b) :
    (∀ u : ℝ, 0 < u → u < 1 →
      ∀ {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
        (ω : ℕ → Θ → ℝ) (W : Θ → Measure ℝ) (N : Θ → ℕ),
      (∀ i, HasLaw (ω i) (expMeasure (2 / offspringVariance p)) Q) →
      iIndepFun ω Q →
      IsFamilyPoissonMeasure Q W
        (familyIntensity (offspringVariance p) (immigrationRatio p b)) →
      AEMeasurable N Q →
      (∀ j : ℕ, Q.real {θ | N θ = j} = negBinomialPMF (immigrationRatio p b) (1 - u) j) →
      IndepFun N W Q → ∀ k : ℕ → ℕ,
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 u) →
      Tendsto (fun n => pairProbability P ξ I n (fun x => (k n : ℕ∞) ≤ x ∧ x < (n : ℕ∞)))
        atTop (𝓝 (∫ θ, phi Q ω (N θ) (W θ) ∂Q))) ∧
    (∀ {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
      (W : Θ → Measure ℝ),
      IsFamilyPoissonMeasure Q W
        (familyIntensity (offspringVariance p) (immigrationRatio p b)) →
      Tendsto (fun n => pairProbability P ξ I n (fun x => x < ⊤))
        atTop (𝓝 (∫ θ, poissonFamilyRatio (W θ) ∂Q))) ∧
    Tendsto (fun n =>
      P.real {η | 0 < (population ξ I n η).card ∧
        coalescenceGeneration (population ξ I n η) < ⊤} /
      P.real {η | 0 < (population ξ I n η).card}) atTop (𝓝 0) ∧
    (∀ u : ℝ, 0 < u → u < 1 → ∀ k : ℕ → ℕ,
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 u) →
      Tendsto (fun n => P.real {η | (k n : ℕ∞) < oldestImmigration (population ξ I n η)})
        atTop (𝓝 ((1 - u) ^ immigrationRatio p b)))

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
