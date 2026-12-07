/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR
public import MathlibExt.Probability.Statistics.BinomialSizeMLE

@[expose] public section

namespace WantedExt.Biology.TransmissionFDRWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.StatisticalGenetics.DeNovoTransmissionFDR

/-- **Transmission-based estimation of a trio's false discovery fraction.** Among `y ≥ 1`
candidate mutations, a fixed unknown `w ≤ y` are true. Independent true-call observations
with probability `0 < q < 1` and almost surely unobserved false calls give a binomial count.
The binomial likelihood increases to `⌊z / q⌋₊` and decreases thereafter; its greatest
constrained maximizer is `min y ⌊z / q⌋₊`, with the predecessor also maximizing at a positive
integral crossing within the constraint. The fit is zero for `z = 0`. Its false fraction is
`1 - fitted / y = max 0 (1 - ⌊z / q⌋₊ / y)`, the least fraction among maximizing fits.

For two siblings, the histogram over the `w` true calls has the four-cell multinomial law
with probabilities `(1-q₁)(1-q₂)`, `q₁(1-q₂)`, `(1-q₁)q₂`, and `q₁q₂`, ordered as neither,
first only, second only, and both. Measurability, independence within each call, and mutual
independence of the pairs across calls make the probability assumptions explicit. The
single-offspring and sibling models use the same fixed count, without a prior on `w`.
The fitted false fraction is a per-trio point estimate.

Source: F. L. Wu et al., "A comparison of humans and baboons suggests germline mutation rates
do not track cell divisions", PLoS Biology 18 (2020), e3000838, Methods "Estimating FDRs",
<https://doi.org/10.1371/journal.pbio.3000838>. The floor formula and tie convention are the
closed-form refinement of the source's constrained likelihood fit. -/
public theorem_wanted transmission_falseDiscoveryFraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y w z : ℕ) (hy : 0 < y) (hw : w ≤ y) (hzy : z ≤ y)
    (trueCalls : Fin w ↪ Fin y) (seen : Fin y → Set Ω)
    (q : unitInterval) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1)
    (hm : ∀ i, MeasurableSet (seen (trueCalls i)))
    (hind : iIndepSet (seen ∘ trueCalls) μ)
    (hprob : ∀ i, μ.real (seen (trueCalls i)) = q)
    (hfalse : ∀ i ∉ Set.range trueCalls, ∀ᵐ ω ∂μ, ω ∉ seen i)
    (q₁ q₂ : unitInterval) (X Y : Fin w → Ω → Bool)
    (hmX : ∀ i, Measurable (X i)) (hmY : ∀ i, Measurable (Y i))
    (hsib : ∀ i, IndepFun (X i) (Y i) μ)
    (hcalls : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (h₁ : ∀ i, μ.real (X i ⁻¹' {true}) = q₁)
    (h₂ : ∀ i, μ.real (Y i ⁻¹' {true}) = q₂) :
    let L : ℕ → ℝ := fun n => (binomial n q).real {z}
    let k := ⌊z / (q : ℝ)⌋₊
    let fitted := min y k
    HasLaw (fun ω => {i | ω ∈ seen i}.ncard) (binomial w q) μ ∧
    (∀ n : ℕ, L n = (n.choose z : ℝ) * (q : ℝ) ^ z * (1 - (q : ℝ)) ^ (n - z)) ∧
    (∀ n : ℕ, z < n →
      L n / L (n - 1) = (n : ℝ) * (1 - (q : ℝ)) / ((n : ℝ) - z) ∧
      (1 ≤ L n / L (n - 1) ↔ (n : ℝ) ≤ z / (q : ℝ))) ∧
    MonotoneOn L (Set.Icc z k) ∧
    AntitoneOn L (Set.Ici k) ∧
    fitted ∈ Set.Icc z y ∧
    IsMaxOn L (Set.Icc z y) fitted ∧
    (∀ n ∈ Set.Icc z y, IsMaxOn L (Set.Icc z y) n ↔
      n = fitted ∨ (n < y ∧ (n : ℝ) + 1 = z / (q : ℝ))) ∧
    (z = 0 → fitted = 0) ∧
    falseDiscoveryFraction y fitted = 1 - (fitted : ℝ) / y ∧
    falseDiscoveryFraction y fitted = max 0 (1 - (k : ℝ) / y) ∧
    IsLeast (falseDiscoveryFraction y ''
      {n ∈ Set.Icc z y | IsMaxOn L (Set.Icc z y) n}) (max 0 (1 - (k : ℝ) / y)) ∧
    siblingPatternProb q₁ q₂ (false, false) = (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)) ∧
    siblingPatternProb q₁ q₂ (true, false) = (q₁ : ℝ) * (1 - (q₂ : ℝ)) ∧
    siblingPatternProb q₁ q₂ (false, true) = (1 - (q₁ : ℝ)) * (q₂ : ℝ) ∧
    siblingPatternProb q₁ q₂ (true, true) = (q₁ : ℝ) * (q₂ : ℝ) ∧
    HasLaw (fun ω b => #{i | (X i ω, Y i ω) = b})
      (multinomial w (siblingPatternProb q₁ q₂)
        (siblingPatternProb_nonneg q₁ q₂) (sum_siblingPatternProb q₁ q₂)).toMeasure μ

end WantedExt.Biology.TransmissionFDRWanted
