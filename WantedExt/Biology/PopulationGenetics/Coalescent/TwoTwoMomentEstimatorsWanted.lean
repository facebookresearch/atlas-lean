/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.TwoTwoEstimators
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Two-Two moment estimators of divergence time

P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA sequences”,
*Genetics* 217 (2021), iyab008, <https://doi.org/10.1093/genetics/iyab008> (PMC8049563), section
“Assuming a constant ancestral population size (“TT”)”, equations (3) and (4), numbered as in the
journal text. The model, its first-order probabilities, the estimators and the composite
likelihood are in `Domains.Biology.PopulationGenetics.Coalescent.TwoTwoEstimators`, and the sample
model with its first-order limit `Experiment.observed_firstOrder` is in
`Domains.Biology.PopulationGenetics.Coalescent.PairedSample`.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped Topology
open Domains.Biology.PopulationGenetics.PairedSample

namespace WantedExt.Biology.PopulationGenetics.Coalescent.TwoTwoMomentEstimatorsWanted

/-- With a constant ancestral size `N` (in chromosomes) the first-order configuration
probabilities simplify. Let `P` be a probability measure, `e.Regular P` (the daughter ages and the
ancestral holding times at 2, 3 and 4 lineages are measurable and integrable), and for each rate
`μ` let `K μ` be a measurable scorer of all multiple-hit mass. Suppose the mean holding times are
those of a constant-size ancestor, `E[T₄ₖ] = 2N/(k(k−1))` for `k = 2, 3, 4` (so
`τ₂ = θ`, `τ₃ = θ/3`, `τ₄ = θ/6` with `θ = μN`). Then for every segregating pattern `p`, the
observed probability `e.observed P (K μ) μ (some p)` differs from `TwoTwoParams.prob` at
`TwoTwoParams.scaled μ α₁ α₂ N t₁ ν₁ t₂ ν₂` by `o(μ)` as `μ → 0⁺`. Here `α₁, α₂` are the
daughter survival probabilities, `t₁, t₂` the split times and `ν₁, ν₂` the mean conditional
coalescence ages (the integrals of the daughter ages), so the parameters are `θ = μN`,
`Tₖ = μtₖ` and `Vₖ = μνₖ`. Thus `TwoTwoParams.prob` gives the first-order terms in `μ` of the seven
configuration probabilities, not their exact finite-rate values. No positivity of `N` is assumed:
the holding times are nonnegative, which forces `N ≥ 0`.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, section “Assuming a constant ancestral population
size (“TT”)”, the displayed formulas after “Then the probabilities in equations (2) simplify as:”;
the source prints `θ = τ₄/6` where `E[T₄₄] = N/6` and the formulas give `τ₄ = θ/6`. -/
theorem_wanted observed_eq_prob_add_littleO {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : ℝ → Scoring Ω) {N : ℝ}
    (hN : ∀ k ∈ Finset.Icc 2 4, ∫ ω, e.T k ω ∂P = 2 * N / ((k : ℝ) * ((k : ℝ) - 1)))
    (p : Pattern) :
    (fun μ : ℝ => e.observed P (K μ) μ (some p) -
      (TwoTwoParams.scaled μ e.left.survival e.right.survival N e.left.time
        (∫ ω, e.left.age ω ∂P) e.right.time (∫ ω, e.right.age ω ∂P)).prob p) =o[𝓝[>] 0]
      fun μ => μ

/-- Let `m p` be the number of sites in the segregating configuration `p` among `mtot` sites, so
`∑ m p ≤ mtot`, and suppose the denominators of the estimators are nonzero: `m₁,₁ ≠ 0`,
`2m₂,₁ ≠ m₁,₁` and `2m₁,₂ ≠ m₁,₁` (as natural numbers). Then the parameters `q` of the model
satisfy the seven equations `q.prob p = m p / mtot`, one for each of the seven configurations,
exactly when `q` is `TwoTwoParams.ofCounts m mtot`: the equations have the unique solution
`α̂₁ = 2m₁,₁/(2m₂,₁ + m₁,₁)`, `α̂₂ = 2m₁,₁/(2m₁,₂ + m₁,₁)`,
`θ̂ = (3/(8m_tot))(2m₂,₁ + m₁,₁)(2m₁,₂ + m₁,₁)/m₁,₁`, `T̂₁, V̂₁, T̂₂, V̂₂` as defined there. No
constraint on the parameters `q` is imposed.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, section “Assuming a constant ancestral population
size (“TT”)”, equation (3) and the sentence before it, which sets `mᵢ,ⱼ/m_tot = pᵢ,ⱼ`. -/
theorem_wanted prob_eq_div_iff_eq_ofCounts {m : Pattern → ℕ} {mtot : ℕ}
    (hsum : ∑ p, m p ≤ mtot) (h11 : m .p11 ≠ 0) (h21 : 2 * m .p21 ≠ m .p11)
    (h12 : 2 * m .p12 ≠ m .p11) (q : TwoTwoParams) :
    (∀ p, q.prob p = m p / mtot) ↔ q = TwoTwoParams.ofCounts m mtot

/-- Under the hypotheses of `prob_eq_div_iff_eq_ofCounts`, the solution
`TwoTwoParams.ofCounts m mtot` has probabilities that form a probability vector
(`TwoTwoParams.IsProbabilityVector`), its composite likelihood `twoTwoCompositeLikelihood m mtot`
is at least that of every parameter whose probabilities form a probability vector, and no other
such parameter attains it. So the solution is the unique maximum composite-likelihood estimate.
No range of the parameters themselves is imposed.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, section “Assuming a constant ancestral population
size (“TT”)”, the sentence before equation (3) (“this guarantees that they are also maximum
likelihood estimates”), for the composite likelihood of independent sites of section “Theory”. -/
theorem_wanted ofCounts_isMaxOn_compositeLikelihood {m : Pattern → ℕ} {mtot : ℕ}
    (hsum : ∑ p, m p ≤ mtot) (h11 : m .p11 ≠ 0) (h21 : 2 * m .p21 ≠ m .p11)
    (h12 : 2 * m .p12 ≠ m .p11) :
    (TwoTwoParams.ofCounts m mtot).IsProbabilityVector ∧
      IsMaxOn (twoTwoCompositeLikelihood m mtot) {q | q.IsProbabilityVector}
        (TwoTwoParams.ofCounts m mtot) ∧
      ∀ q : TwoTwoParams, q.IsProbabilityVector →
        twoTwoCompositeLikelihood m mtot q = twoTwoCompositeLikelihood m mtot
          (TwoTwoParams.ofCounts m mtot) → q = TwoTwoParams.ofCounts m mtot

end WantedExt.Biology.PopulationGenetics.Coalescent.TwoTwoMomentEstimatorsWanted
