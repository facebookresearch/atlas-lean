/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.InformationTheory.Hamming

/-!
# The sharp-peak Galton–Watson model of quasispecies

Genotypes of length `ℓ` over a `κ`-letter alphabet, the sharp-peak fitness landscape, independent
per-locus mutation, Hamming classes around the master sequence, class frequencies, the
quasispecies weights, and the multitype Galton–Watson process with Poisson offspring and
mutating children, as in J. Dalmau's model.

## References

* J. Dalmau, *The distribution of the quasispecies for a Galton–Watson process on the sharp peak
  landscape*, Journal of Applied Probability 53(2) (2016), 606–613,
  <https://doi.org/10.1017/jpr.2016.25>; arXiv:1411.4488v4, §2 pp. 4–5.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.QuasispeciesSharpPeak

open MeasureTheory ProbabilityTheory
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

end Domains.Biology.Dynamics.QuasispeciesSharpPeak
