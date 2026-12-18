/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.BinomialImportationRiskWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Epidemiology.Superspreading
open MathlibExt.Probability.GaltonWatson

/-- Expected major-outbreak risk for binomially many imported cases: `risk C θ R k` is the
expectation of `1 - z ^ i` over a count `i` with law `Bin(C, θ)`, where
`z = extinctionProb (nbOffspring R k)` is the extinction probability of one branch whose
offspring law is negative binomial with mean `R` and dispersion `k`. The epidemiological
interpretation assumes `R > 0` and `k > 0`. -/
noncomputable def risk (C : ℕ) (θ : unitInterval) (R k : ℝ) : ℝ :=
  ∫ i : ℕ, 1 - extinctionProb (nbOffspring R k) ^ i ∂binomial C θ

/-- A major outbreak occurs when at least one of the first `X ω` branches fails to become
extinct. `E j` is the eventual-extinction event for branch `j`; no imported cases gives no
major outbreak. -/
def majorOutbreak {Ω : Type*} (X : Ω → ℕ) (E : ℕ → Set Ω) : Set Ω :=
  {ω | ∃ j : ℕ, j < X ω ∧ ω ∉ E j}

/-- **Risk from binomially many imported cases.** The import count has law `Bin(C, θ)`,
where `θ ∈ [0, 1]` is connectivity. Branch-extinction events are measurable, mutually
independent and independent of the import count, with common probability
`z = extinctionProb (nbOffspring R k)`, for a mean `R > 0` and a dispersion `k > 0`.
This is the event-level formulation of independent negative-binomial Galton–Watson branches;
it does not assume an unproved extinction theorem. The existing
`isLeast_extinctionProb_nbOffspring` identifies `z` as the least fixed point of
`nbPgf R k` in `[0, 1]`.

Conditional on a positive-probability count `i`, all `i` branches become extinct with
probability `z ^ i`, so major-outbreak probability is `1 - z ^ i`. The unconditional risk
is `E[1 - z ^ X] = 1 - (1 - θ * (1 - z)) ^ C`. It vanishes in the subcritical and critical
regimes, at zero connectivity, and at zero source count. In the supercritical regime it
strictly increases with positive-connectivity source count and, for positive source count,
with connectivity; it tends to one as source count increases at fixed positive connectivity.
For fixed source count, equal per-case escape probabilities give equal risks (for any other
positive mean `R'` and dispersion `k'`). Risk is nondecreasing in `R` and in `k` (over
positive `k`), the latter using `extinctionProb_nbOffspring_antitone`.

The small-escape approximation is stated precisely in the binomial-to-Poisson regime:
source counts tend to infinity, per-case escape probabilities tend to zero, and their product
tends to a finite `L ≥ 0`. Risk tends to `1 - exp(-L)` and its difference from
`1 - exp(-C * θ * (1 - z))` tends to zero. In this regime, halving connectivity with twice
as many source cases gives asymptotically the same risk. This is an approximation, not an
exact finite-count identity. Conditional probabilities are asserted only on positive-mass
events; measurability of the count and extinction events is explicit.

Source: P. Boldog, T. Tekeli, Z. Vizi, A. Dénes, F. A. Bartha and G. Röst,
"Risk assessment of novel coronavirus COVID-19 outbreaks outside China",
Journal of Clinical Medicine 9 (2020), 571, Sections 2.3–2.5 and Appendix B,
https://doi.org/10.3390/jcm9020571, for the binomial importation model, the negative-binomial
branches, the conditional risk `1 - z ^ i` and the closed form. The source does not prove
the other clauses: the criticality of `z`, the vanishing cases, the monotonicity and limit
statements, equal escape probabilities and the binomial-to-Poisson regime. -/
theorem_wanted risk_binomial_importation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : ℕ) (θ : unitInterval) (R k : ℝ) (hR : 0 < R) (hk : 0 < k)
    (X : Ω → ℕ) (hXmeas : Measurable X) (hX : HasLaw X (binomial C θ) P)
    (E : ℕ → Set Ω) (hEmeas : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, P.real (E j) = extinctionProb (nbOffspring R k))
    (hind : iIndepSets (fun j : Option ℕ => match j with
      | none => {s | ∃ t : Set ℕ, s = X ⁻¹' t}
      | some j => {E j}) P) :
    let z := extinctionProb (nbOffspring R k)
    (∀ i : ℕ, 0 < P.real {ω | X ω = i} →
      (cond P {ω | X ω = i}).real {ω | ∀ j : Fin i, ω ∈ E j.val} = z ^ i ∧
      (cond P {ω | X ω = i}).real (majorOutbreak X E) = 1 - z ^ i) ∧
    P.real (majorOutbreak X E) = risk C θ R k ∧
    (∫ ω, 1 - z ^ X ω ∂P) = risk C θ R k ∧
    risk C θ R k = 1 - (1 - (θ : ℝ) * (1 - z)) ^ C ∧
    (z < 1 ↔ 1 < R) ∧
    (R ≤ 1 → z = 1 ∧ risk C θ R k = 0) ∧
    ((θ : ℝ) = 0 ∨ C = 0 → risk C θ R k = 0) ∧
    (1 < R →
      (0 < (θ : ℝ) → StrictMono (fun c : ℕ => risk c θ R k)) ∧
      (1 ≤ C → StrictMono (fun q : unitInterval => risk C q R k)) ∧
      (0 < (θ : ℝ) →
        Tendsto (fun c : ℕ => risk c θ R k) atTop (𝓝 1))) ∧
    (∀ (θ' : unitInterval) (R' k' : ℝ), 0 < R' → 0 < k' →
      (θ : ℝ) * (1 - z) =
        (θ' : ℝ) * (1 - extinctionProb (nbOffspring R' k')) →
      risk C θ R k = risk C θ' R' k') ∧
    (∀ R' : ℝ, R ≤ R' →
      extinctionProb (nbOffspring R' k) ≤ z ∧ risk C θ R k ≤ risk C θ R' k) ∧
    (∀ k' : ℝ, 0 < k' → k' ≤ k →
      z ≤ extinctionProb (nbOffspring R k') ∧ risk C θ R k' ≤ risk C θ R k) ∧
    (∀ (c : ℕ → ℕ) (q : ℕ → unitInterval) (L : ℝ), 0 ≤ L →
      Tendsto c atTop atTop →
      Tendsto (fun n => (q n : ℝ) * (1 - z)) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ) * ((q n : ℝ) * (1 - z))) atTop (𝓝 L) →
      Tendsto (fun n => risk (c n) (q n) R k) atTop (𝓝 (1 - Real.exp (-L))) ∧
      Tendsto (fun n => risk (c n) (q n) R k -
        (1 - Real.exp (-((c n : ℝ) * ((q n : ℝ) * (1 - z)))))) atTop (𝓝 0) ∧
      (∀ qhalf : ℕ → unitInterval, (∀ n, (qhalf n : ℝ) = (q n : ℝ) / 2) →
        Tendsto (fun n => risk (2 * c n) (qhalf n) R k - risk (c n) (q n) R k)
          atTop (𝓝 0)))

end WantedExt.Biology.BinomialImportationRiskWanted
