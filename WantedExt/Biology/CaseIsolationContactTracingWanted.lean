/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace WantedExt.Biology.CaseIsolationContactTracingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability MathlibExt.Biology.Epidemiology.Superspreading

/-- A tracing attempt succeeds only for an infectee of a detectable infector. -/
def traced (infectorDetectable attempt : Bool) : Bool :=
  infectorDetectable && attempt

/-- Isolation time relative to infection: symptom onset for traced detectable cases,
onset plus delay for other detectable cases, and positive infinity for subclinical cases. -/
noncomputable def isolationOffset (incubation delay : ℝ)
    (detectable infectorDetectable attempt : Bool) : EReal :=
  if detectable then
    if traced infectorDetectable attempt then (incubation : EReal)
    else ((incubation + delay : ℝ) : EReal)
  else ⊤

/-- The incubation and relative isolation time on which the offspring law is conditioned.
The infector's detection flag is false when that infector is subclinical. -/
noncomputable def isolationState {Ω : Type*} (T D : Ω → ℝ)
    (detectable infectorDetectable attempt : Ω → Bool) : Ω → ℝ × EReal :=
  fun ω => (T ω, isolationOffset (T ω) (D ω)
    (detectable ω) (infectorDetectable ω) (attempt ω))

/-- The conditional probability that a potential infection precedes isolation.
At positive infinity every real serial interval is retained. -/
noncomputable def retentionProb (serialLaw : Kernel ℝ ℝ) (x : ℝ × EReal) : ℝ :=
  (serialLaw x.1).real {s | (s : EReal) < x.2}

/-- Perfect isolation retains exactly the potential infectees with interval strictly
less than the isolation offset; potential infectees are indexed from zero to `n - 1`. -/
noncomputable def retainedOffspring (n : ℕ) (intervals : ℕ → ℝ) (u : EReal) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun j => (intervals j : EReal) < u)).card

/-- Fewer than 5000 cumulative cases and no new infections during weeks 12 through 16
after the initial cases. Times are measured in weeks, and the observed list includes
the initial cases. -/
def controlledOutbreak (infectionTimes : List ℝ) (initialTime : ℝ) : Prop :=
  infectionTimes.length < 5000 ∧
    ∀ t ∈ infectionTimes, t ∉ Set.Icc (initialTime + 12) (initialTime + 16)

/-- The simulation's uncontrolled classification at 5000 cumulative cases. -/
def uncontrolledOutbreak (infectionTimes : List ℝ) : Prop :=
  5000 ≤ infectionTimes.length

/-- **Offspring thinning by case isolation and contact tracing.**
For baseline mean `R₀ > 0`, dispersion `k > 0`, and tracing probability `ρ ∈ [0,1]`,
a detectable case isolates at onset when traced and at onset plus delay otherwise.
A subclinical case never isolates and, as an infector, cannot enable tracing.

The sampling assumption `hjoint` specifies the potential count and the entire IID sequence
of serial intervals jointly, conditional on both incubation and isolation offset. Thus the
potential count retains its baseline negative-binomial law under this conditioning, and the
intervals remain independent of that count and of one another. This makes explicit the
exogenous isolation assumption needed for thinning; IID intervals conditional on incubation
alone would not suffice for an arbitrary isolation rule. `htraceIndependent` specifies the
independent Bernoulli tracing attempt before the infector-detectability gate.

All conditioning uses regular conditional laws, with assertions almost everywhere under the
state law, including when incubation has no atoms. Measurability and nonnegative period laws
are explicit modelling conditions. Finite second moments of the realized count and retention
probability are conclusions, so the displayed expectations and variances are finite.
Retention probabilities zero and one are included.

The conditional law has mean `R₀ * q` and the same dispersion `k`; its PGF is the existing
`nbPgf` via `pgf_nbOffspring`. The marginal law is a mixture, with controlled mean at most
`R₀`. Its variance satisfies the stated identity and lower bound, with equality precisely
for almost surely constant retention. Nonconstant retention excludes the negative-binomial
law with the controlled mean and this same `k`; it does not exclude every other dispersion.
For the "need not be negative binomial" refinement, positive mixing mass at both retention
endpoints gives a zero-inflated law outside every negative-binomial law of positive dispersion.

Sources: J. Hellewell et al., "Feasibility of controlling COVID-19 outbreaks by isolation of
cases and contacts", Lancet Global Health 8 (2020), e488–e496, Methods,
https://doi.org/10.1016/S2214-109X(20)30074-7;
J. O. Lloyd-Smith et al., "Superspreading and the effect of individual variation on disease
emergence", Nature 438 (2005), 355–359, https://doi.org/10.1038/nature04153. -/
public theorem_wanted thinnedOffspring_law_mean_variance
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R₀ k ρ : ℝ) (hR₀ : 0 < R₀) (hk : 0 < k) (hρ : ρ ∈ Set.Icc 0 1)
    (incubationLaw delayLaw : Measure ℝ) (serialLaw : Kernel ℝ ℝ)
    [IsMarkovKernel serialLaw]
    (T D : Ω → ℝ) (N : Ω → ℕ) (S : Ω → ℕ → ℝ)
    (detectable infectorDetectable attempt : Ω → Bool)
    (hT : Measurable T) (hD : Measurable D) (hN : Measurable N) (hS : Measurable S)
    (hdetectable : Measurable detectable)
    (hinfectorDetectable : Measurable infectorDetectable)
    (hattempt : Measurable attempt)
    (hincubationLaw : HasLaw T incubationLaw μ)
    (hdelayLaw : HasLaw D delayLaw μ)
    (hincubationNonneg : ∀ᵐ t ∂incubationLaw, 0 ≤ t)
    (hdelayNonneg : ∀ᵐ d ∂delayLaw, 0 ≤ d)
    (htraceLaw : HasLaw attempt (bernoulliMeasure true false ⟨ρ, hρ⟩) μ)
    (htraceIndependent : IndepFun attempt
      (fun ω => (T ω, D ω, detectable ω, infectorDetectable ω, N ω, S ω)) μ)
    (hq : Measurable (retentionProb serialLaw))
    (hjoint : ∀ᵐ x ∂μ.map (isolationState T D detectable infectorDetectable attempt),
      condDistrib (fun ω => (N ω, S ω))
          (isolationState T D detectable infectorDetectable attempt) μ x =
        (nbOffspring R₀ k).prod (Measure.infinitePi (fun _ : ℕ => serialLaw x.1))) :
    let X := isolationState T D detectable infectorDetectable attempt
    let Q := fun ω => retentionProb serialLaw (X ω)
    let M := fun ω => retainedOffspring (N ω) (S ω) (X ω).2
    let R_eff := ∫ ω, (M ω : ℝ) ∂μ
    HasLaw N (nbOffspring R₀ k) μ ∧
    MemLp (fun ω => (M ω : ℝ)) 2 μ ∧
    MemLp Q 2 μ ∧
    (∀ᵐ x ∂μ.map X,
      condDistrib M X μ x = nbOffspring (R₀ * retentionProb serialLaw x) k ∧
      variance (fun n : ℕ => (n : ℝ)) (condDistrib M X μ x) =
        R₀ * retentionProb serialLaw x + (R₀ * retentionProb serialLaw x) ^ 2 / k ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1,
        pgf id (condDistrib M X μ x) z = nbPgf (R₀ * retentionProb serialLaw x) k z) ∧
    R_eff = R₀ * (∫ ω, Q ω ∂μ) ∧
    R_eff ≤ R₀ ∧
    (∀ A : Set ℕ, MeasurableSet A →
      μ (M ⁻¹' A) = ∫⁻ ω, nbOffspring (R₀ * Q ω) k A ∂μ) ∧
    variance (fun ω => (M ω : ℝ)) μ =
      R_eff + R₀ ^ 2 * (∫ ω, Q ω ^ 2 ∂μ) / k + R₀ ^ 2 * variance Q μ ∧
    R_eff + R_eff ^ 2 / k ≤ variance (fun ω => (M ω : ℝ)) μ ∧
    (variance (fun ω => (M ω : ℝ)) μ = R_eff + R_eff ^ 2 / k ↔
      ∃ c : ℝ, ∀ᵐ ω ∂μ, Q ω = c) ∧
    ((¬ ∃ c : ℝ, ∀ᵐ ω ∂μ, Q ω = c) →
      μ.map M ≠ nbOffspring R_eff k) ∧
    ((∀ᵐ ω ∂μ, Q ω = 0 ∨ Q ω = 1) →
      0 < μ {ω | Q ω = 0} → 0 < μ {ω | Q ω = 1} →
      ∀ R' k' : ℝ, 0 ≤ R' → 0 < k' → μ.map M ≠ nbOffspring R' k')

end WantedExt.Biology.CaseIsolationContactTracingWanted
