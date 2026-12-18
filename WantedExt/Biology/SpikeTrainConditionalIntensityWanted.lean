/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# Conditional intensity and the log-likelihood of a spike train

A simple neural spike train on a finite window `[0, T]` is described by its conditional intensity
`λ(t | ℋ_t)`, the instantaneous spiking rate given the spikes before `t`. The point-process
log-likelihood of the spike times `t₁ < ⋯ < tₙ` is
`∑ₖ log λ(tₖ | ℋ_{tₖ}) - ∫₀ᵀ λ(t | ℋ_t) dt`, and a conditional intensity that depends on time only
gives an inhomogeneous Poisson process.

Sources: D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
Vol. I, 2nd ed., Springer (2003), §7.2, Proposition 7.2.III, https://doi.org/10.1007/b97277;
W. Truccolo, U. T. Eden, M. R. Fellows, J. P. Donoghue and E. N. Brown, "A point process framework
for relating neural spiking activity to spiking history, neural ensemble, and extrinsic covariate
effects", Journal of Neurophysiology 93(2) (2005), 1074–1089,
https://doi.org/10.1152/jn.00697.2004.
-/

@[expose] public section

namespace WantedExt.Biology.SpikeTrainConditionalIntensityWanted

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Conditional intensity function of a spike train.** On a probability space with measure `μ`,
let `spikes ω` be the finite set of spike times of a simple point process on the window `(0, T]`
(`T > 0`), with counting process `N_t = #{x ∈ spikes : x ≤ t}` (each `N_t` measurable) and internal
history `ℋ_t = σ(N_s : 0 ≤ s < t)`. A history-dependent intensity `intensity t P`, a function of the
time `t` and of the set `P` of spikes before `t`, as every process predictable with respect to the
internal history is, gives the process `λ(t | ℋ_t) = intensity t {x ∈ spikes : x < t}`. It is the
**conditional intensity function** of the spike train when:

* it is nonnegative: `intensity t P ≥ 0` for all `t ∈ [0, T]` and all finite sets `P`;
* it is the limit `λ(t | ℋ_t) = lim_{Δ → 0⁺} P(N_{t+Δ} - N_t = 1 | ℋ_t) / Δ` for every
  `t ∈ [0, T)`, almost surely along every sequence `Δₙ → 0` with `Δₙ > 0` (a sequence, so that the
  statement does not depend on the versions of the conditional probabilities);
* `M_t = N_t - ∫₀ᵗ λ(s | ℋ_s) ds` is a martingale with respect to `ℋ` on `[0, T]`: each `M_t` is
  integrable and `E[M_t | ℋ_s] = M_s` almost surely for `0 ≤ s ≤ t ≤ T`.

Sources: W. Truccolo, U. T. Eden, M. R. Fellows, J. P. Donoghue and E. N. Brown, Journal of
Neurophysiology 93(2) (2005), 1074–1089, https://doi.org/10.1152/jn.00697.2004, the definition of
the conditional intensity function; D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of
Point Processes*, Vol. I, 2nd ed., Springer (2003), §7.2, https://doi.org/10.1007/b97277. -/
def IsConditionalIntensity (μ : Measure Ω) (T : ℝ) (spikes : Ω → Finset ℝ)
    (intensity : ℝ → Finset ℝ → ℝ) : Prop :=
  let N : ℝ → Ω → ℕ := fun t ω => ((spikes ω).filter (· ≤ t)).card
  let H : ℝ → MeasurableSpace Ω := fun t =>
    ⨆ s ∈ Ico (0 : ℝ) t, MeasurableSpace.comap (N s) inferInstance
  let lam : ℝ → Ω → ℝ := fun t ω => intensity t ((spikes ω).filter (· < t))
  0 < T ∧ (∀ ω, ∀ x ∈ spikes ω, 0 < x ∧ x ≤ T) ∧ (∀ t, Measurable (N t)) ∧
  (∀ t ∈ Icc 0 T, ∀ P, 0 ≤ intensity t P) ∧
  (∀ t ∈ Ico 0 T, ∀ Δ : ℕ → ℝ, (∀ n, 0 < Δ n) → Tendsto Δ atTop (𝓝 0) →
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => μ[{ω' | N (t + Δ n) ω' - N t ω' = 1}.indicator (fun _ => (1 : ℝ)) | H t] ω / Δ n)
      atTop (𝓝 (lam t ω))) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    Integrable (fun ω => (N t ω : ℝ) - ∫ u in (0 : ℝ)..t, lam u ω) μ ∧
    μ[fun ω => (N t ω : ℝ) - ∫ u in (0 : ℝ)..t, lam u ω | H s] =ᵐ[μ]
      fun ω => (N s ω : ℝ) - ∫ u in (0 : ℝ)..s, lam u ω)

open Classical in
/-- **Spike-train log-likelihood** (Daley and Vere-Jones, Proposition 7.2.III; Truccolo et al.
2005). On a probability space, let `intensity` be the conditional intensity function of the spike
train `spikes` on the window `(0, T]` (`IsConditionalIntensity`), with
`∫₀ᵀ λ(t | ℋ_t) dt < ∞` almost surely. For spike times `t₁ < ⋯ < tₙ` write
`λ(t | t₁, …, tₙ) = intensity t {tₖ : tₖ < t}` for the intensity along that history, and set

`jₙ(t₁, …, tₙ) = ∏ₖ λ(tₖ | t₁, …, tₙ) · exp(-∫₀ᵀ λ(t | t₁, …, tₙ) dt)`,

`ℓ(t₁, …, tₙ) = ∑ₖ log λ(tₖ | t₁, …, tₙ) - ∫₀ᵀ λ(t | t₁, …, tₙ) dt`

(the empty sum and product, for `n = 0`, being `0` and `1`), where `exp(-∫₀ᵀ …)` is taken to be
`0` when `t ↦ λ(t | t₁, …, tₙ)` is not integrable on `[0, T]` (its integral is then `+∞`). Then:

1. *(Janossy densities.)* For every `n` and every measurable set `B` of `n`-tuples, the probability
   that the spike train has exactly `n` spikes, whose increasing enumeration lies in `B`, is
   `∫_B jₙ` over the ordered tuples `0 < t₁ < ⋯ < tₙ ≤ T` of `B`, with respect to Lebesgue measure:
   `jₙ` is the Janossy density of the spike train on ordered spike times in `(0, T]`.
2. *(Log-likelihood.)* Where `λ(tₖ | t₁, …, tₙ) > 0` at every spike and `t ↦ λ(t | t₁, …, tₙ)`
   is integrable on `[0, T]`, `log jₙ = ℓ`: `ℓ` is the point-process log-likelihood.
3. *(Inhomogeneous Poisson process.)* If the intensity depends on time only,
   `intensity t P = r(t)`, then the counting process `N_t = #{x ∈ spikes : x ≤ t}` on `[0, T]` has
   independent increments and, for `0 ≤ s ≤ t ≤ T`, `N_t - N_s` has the Poisson law of mean
   `Λ(t) - Λ(s) = ∫ₛᵗ r(u) du`, where `Λ(t) = ∫₀ᵗ r(u) du`.

The page's remark that `ℓ + T` is the log-likelihood ratio relative to the unit-rate Poisson law
on `[0, T]` is not stated here.

Sources: D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
Vol. I, 2nd ed., Springer (2003), §7.2, Proposition 7.2.III, https://doi.org/10.1007/b97277;
W. Truccolo, U. T. Eden, M. R. Fellows, J. P. Donoghue and E. N. Brown, Journal of
Neurophysiology 93(2) (2005), 1074–1089, https://doi.org/10.1152/jn.00697.2004. Item 3 is
Watanabe's characterization of the Poisson process (S. Watanabe, "On discontinuous additive
functionals and Lévy measures of a Markov process", Japanese Journal of Mathematics 34 (1964),
53–70). -/
theorem_wanted spikeTrain_logLikelihood (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (spikes : Ω → Finset ℝ) (intensity : ℝ → Finset ℝ → ℝ)
    (hcond : IsConditionalIntensity μ T spikes intensity)
    (hint : ∀ᵐ ω ∂μ,
      IntervalIntegrable (fun t => intensity t ((spikes ω).filter (· < t))) volume 0 T) :
    let janossy : (n : ℕ) → (Fin n → ℝ) → ℝ := fun _ x =>
      (∏ k, intensity (x k) ((Finset.univ.image x).filter (· < x k))) *
        if IntervalIntegrable (fun t => intensity t ((Finset.univ.image x).filter (· < t)))
            volume 0 T then
          Real.exp (-∫ t in (0 : ℝ)..T, intensity t ((Finset.univ.image x).filter (· < t)))
        else 0
    let ℓ : (n : ℕ) → (Fin n → ℝ) → ℝ := fun _ x =>
      ∑ k, Real.log (intensity (x k) ((Finset.univ.image x).filter (· < x k))) -
        ∫ t in (0 : ℝ)..T, intensity t ((Finset.univ.image x).filter (· < t))
    (∀ (n : ℕ) (B : Set (Fin n → ℝ)), MeasurableSet B →
      μ {ω | ∃ x ∈ B, StrictMono x ∧ Finset.univ.image x = spikes ω} =
        ∫⁻ x in B ∩ {x | StrictMono x ∧ ∀ k, x k ∈ Ioc 0 T}, ENNReal.ofReal (janossy n x)) ∧
    (∀ (n : ℕ) (x : Fin n → ℝ),
      (∀ k, 0 < intensity (x k) ((Finset.univ.image x).filter (· < x k))) →
      IntervalIntegrable (fun t => intensity t ((Finset.univ.image x).filter (· < t)))
        volume 0 T →
        Real.log (janossy n x) = ℓ n x) ∧
    (∀ r : ℝ → ℝ, (∀ t P, intensity t P = r t) →
      HasIndepIncrements
        (fun (u : Icc (0 : ℝ) T) (ω : Ω) => ((spikes ω).filter (· ≤ (u : ℝ))).card) μ ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        HasLaw (fun ω => ((spikes ω).filter (· ≤ t)).card - ((spikes ω).filter (· ≤ s)).card)
          (poissonMeasure (∫ u in s..t, r u).toNNReal) μ)

end WantedExt.Biology.SpikeTrainConditionalIntensityWanted
