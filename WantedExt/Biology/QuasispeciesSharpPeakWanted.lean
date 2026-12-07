/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.InformationTheory.Hamming

@[expose] public section

namespace WantedExt.Biology.QuasispeciesSharpPeakWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-- Genotypes are sequences of length `ℓ` over a `κ`-letter alphabet. -/
abbrev Genotype (κ ℓ : ℕ) := Fin ℓ → Fin κ

/-- Sharp-peak fitness: the master sequence `wstar` has fitness `σ`, every other
genotype has fitness `1`. -/
noncomputable def fitness (σ : ℝ) {κ ℓ : ℕ} (wstar u : Genotype κ ℓ) : ℝ :=
  if u = wstar then σ else 1

/-- Per-locus mutation: the letter stays with probability `1 - q`, and mutates to
each of the other `κ - 1` letters with probability `q / (κ - 1)`. Totalized by
real division when `κ ≤ 1`. -/
noncomputable def mutationProb (κ : ℕ) (q : ℝ) (a b : Fin κ) : ℝ :=
  if a = b then 1 - q else q / ((κ : ℝ) - 1)

/-- Mutation kernel for independent per-locus mutations:
`M(u,v) = ∏ i, ((1-q) 1_{u i = v i} + (q/(κ-1)) 1_{u i ≠ v i})`. -/
noncomputable def mutationKernel (κ ℓ : ℕ) (q : ℝ) (u v : Genotype κ ℓ) : ℝ :=
  ∏ i, mutationProb κ q (u i) (v i)

/-- The mutation law of a child of a `u` parent, as a finite measure on genotypes
weighting each `v` by `M(u,v)`. -/
noncomputable def mutationMeasure (κ ℓ : ℕ) (q : ℝ) (u : Genotype κ ℓ) :
    Measure (Genotype κ ℓ) :=
  Measure.sum fun v => ENNReal.ofReal (mutationKernel κ ℓ q u v) • Measure.dirac v

/-- The `k`-th Hamming class `C_k`: genotypes at Hamming distance `k` (Mathlib's
`hammingDist`, the number of loci where they differ) from the master. -/
def hammingClass (κ ℓ : ℕ) (wstar : Genotype κ ℓ) (k : ℕ) :
    Finset (Genotype κ ℓ) :=
  Finset.univ.filter (fun u => hammingDist u wstar = k)

/-- Total population size `|x|_1 = ∑ u, x u`. -/
noncomputable def totalPop (κ ℓ : ℕ) (x : Genotype κ ℓ → ℕ) : ℕ := ∑ u, x u

/-- Relative frequency of Hamming class `k`: `(∑ u ∈ C_k, x u) / |x|_1`.
Real division is totalized to zero at extinction (`|x|_1 = 0`). -/
noncomputable def classFreq (κ ℓ : ℕ) (wstar : Genotype κ ℓ) (k : ℕ)
    (x : Genotype κ ℓ → ℕ) : ℝ :=
  (∑ u ∈ hammingClass κ ℓ wstar k, (x u : ℝ)) / (totalPop κ ℓ x : ℝ)

/-- The quasispecies mass of class `k`:
`(σ e^{-a} - 1) (a^k / k!) ∑_{i ≥ 1} i^k / σ^i`. The series is totalized by `∑'`
outside its domain of summability. -/
noncomputable def quasispeciesLimit (σ a : ℝ) (k : ℕ) : ℝ :=
  (σ * Real.exp (-a) - 1) * (a ^ k / k.factorial) *
    ∑' i : ℕ, (if 1 ≤ i then (i : ℝ) ^ k / σ ^ i else 0)

/-- The sharp-peak Galton–Watson model: `X n` counts genotypes in generation `n`,
starting from a single individual; each `u` individual has an independent
Poisson(`A(u)`) number of children recorded in `ξ`, and each child mutates
independently with law `M(u, ·)` recorded in `μ`. All offspring counts and
mutant types are jointly independent (via a sum codomain). -/
def IsSharpPeakProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (κ ℓ : ℕ) (σ q : ℝ) (wstar : Genotype κ ℓ)
    (X : ℕ → Ω → (Genotype κ ℓ → ℕ))
    (ξ : ℕ → Genotype κ ℓ → ℕ → Ω → ℕ)
    (μ : ℕ → Genotype κ ℓ → ℕ → ℕ → Ω → Genotype κ ℓ) : Prop :=
  (∃ u₀, ∀ᵐ ω ∂P, X 0 ω u₀ = 1 ∧ ∀ u, u ≠ u₀ → X 0 ω u = 0) ∧
  (∀ n ω v, X (n + 1) ω v =
    ∑ u, ∑ j ∈ Finset.range (X n ω u), ∑ c ∈ Finset.range (ξ n u j ω),
      (if μ n u j c ω = v then 1 else 0)) ∧
  (∀ n u j, HasLaw (ξ n u j)
    (poissonMeasure (Real.toNNReal (fitness σ wstar u))) P) ∧
  (∀ n u j c, HasLaw (μ n u j c) (mutationMeasure κ ℓ q u) P) ∧
  iIndepFun
    (fun j : (ℕ × Genotype κ ℓ × ℕ) ⊕ (ℕ × Genotype κ ℓ × ℕ × ℕ) =>
      fun ω => match j with
        | .inl (n, u, j) => Sum.inl (ξ n u j ω)
        | .inr (n, u, j, c) => Sum.inr (μ n u j c ω)) P

/-- Survival: the total population stays positive at every generation. -/
def survivalSet (κ ℓ : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → (Genotype κ ℓ → ℕ)) : Set Ω :=
  {ω | ∀ n, 0 < totalPop κ ℓ (X n ω)}

/-- **Quasispecies distribution of the sharp-peak Galton–Watson process.**
Fix an alphabet size `κ ≥ 2`, and genome lengths `ℓ ≥ 1` and mutation probabilities
`0 < q < 1` along a sequence with `ℓ → ∞`, `q → 0` and `ℓq → a ∈ (0,∞)`. Starting from one
individual, each individual of type `u` has Poisson(`A(u)`) children with `A(w*) = σ > 1`
and `A = 1` elsewhere, mutating independently per locus with probability `q`.
The process survives with positive probability. Conditionally on non-extinction, for each
Hamming class `k` and each term of the sequence, the class frequency converges almost surely,
as the generation `n → ∞`, to a deterministic limit `L`; along the sequence these limits tend
to `0` for every `k` when `σe^{-a} ≤ 1`, and to the quasispecies weights
`(σe^{-a}-1)(a^k/k!)∑_{i≥1}i^k/σ^i` when `σe^{-a} > 1`.

The single-individual initial condition follows the source model section, and
the almost-sure inner limits follow its appeal to the multitype Galton–Watson
limit theory; frequencies and the series are totalized as above.

Source: J. Dalmau, "The distribution of the quasispecies for a Galton–Watson
process on the sharp peak landscape", Journal of Applied Probability 53(2) (2016),
606–613, https://doi.org/10.1017/jpr.2016.25; arXiv:1411.4488v4, §2 pp. 4–5 (model)
and Theorem 1, §3 p. 6, https://doi.org/10.48550/arXiv.1411.4488. -/
public theorem_wanted quasispecies_sharp_peak
    (κ : ℕ) (hκ : 2 ≤ κ)
    (σ a : ℝ) (hσ : 1 < σ) (ha : 0 < a)
    (ℓ : ℕ → ℕ) (q : ℕ → ℝ)
    (hℓ : Tendsto ℓ atTop atTop)
    (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a))
    (hℓpos : ∀ j, 1 ≤ ℓ j)
    (hqmem : ∀ j, 0 < q j ∧ q j < 1)
    (Ω : ℕ → Type*) [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (wstar : ∀ j, Genotype κ (ℓ j))
    (X : ∀ j, ℕ → Ω j → (Genotype κ (ℓ j) → ℕ))
    (ξ : ∀ j, ℕ → Genotype κ (ℓ j) → ℕ → Ω j → ℕ)
    (μ : ∀ j, ℕ → Genotype κ (ℓ j) → ℕ → ℕ → Ω j → Genotype κ (ℓ j))
    (hmodel : ∀ j, IsSharpPeakProcess (P j) κ (ℓ j) σ (q j) (wstar j)
      (X j) (ξ j) (μ j)) :
    (∀ j, 0 < (P j).real (survivalSet κ (ℓ j) (X j))) ∧
      (σ * Real.exp (-a) ≤ 1 →
        ∀ k, ∃ L : ℕ → ℝ,
          (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j)
            (survivalSet κ (ℓ j) (X j))),
            Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω))
              atTop (𝓝 (L j))) ∧
          Tendsto L atTop (𝓝 0)) ∧
      (1 < σ * Real.exp (-a) →
        ∀ k, ∃ L : ℕ → ℝ,
          (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j)
            (survivalSet κ (ℓ j) (X j))),
            Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω))
              atTop (𝓝 (L j))) ∧
          Tendsto L atTop (𝓝 (quasispeciesLimit σ a k)))

end WantedExt.Biology.QuasispeciesSharpPeakWanted
