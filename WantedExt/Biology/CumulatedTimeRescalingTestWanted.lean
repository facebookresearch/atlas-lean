/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# The cumulated time-rescaling goodness-of-fit test

Independent repetitions of a trial produce point processes `N₁, …, N_p` on `[0, Tmax]` with
conditional intensities `λᵢ`. Rescaling trial `i` by an estimate `Λ̂ᵢ(t) = ∫₀ᵗ λ̂ᵢ` of its
compensator and laying the rescaled trials end to end gives the cumulated process `N̂^{c,p}`.
On the deterministic window `[0, pθ]` the Kolmogorov–Smirnov statistic of its points against the
uniform distribution converges in law to the Kolmogorov distribution, provided the plug-in error
`∑ᵢ ∫₀^{Tmax} |λ̂ᵢ - λᵢ|` is of smaller order than `√p`; subsampling is one way to meet that
condition. Rejecting when the statistic exceeds the `1 - α` quantile of the Kolmogorov
distribution is then a test of asymptotic level `α` for the model class the `λ̂ᵢ` are built from,
which is what the source's Tests 4 and 5 do.

## Modelling choices

* A trial is a finite list of spike times: `spike i 0, …, spike i (count i - 1)`, pairwise
  distinct because the source's point process is a random set of points, and in no particular
  order. Its counting process `N(t)` is the number of them in `(-∞, t]`.
* `HasConditionalIntensity` renders "the point process `Nᵢ` has conditional intensity `λᵢ`" in the
  standard way: `λᵢ ≥ 0`, its cumulative intensity `Λᵢ(t) = ∫₀ᵗ λᵢ` is measurable for the strict
  past `ℱ_{t⁻}` of a history `ℱ`, and the compensated process `Nᵢ - Λᵢ` is an `ℱ`-martingale. The
  source takes the compensator with respect to a given history, so the history is a parameter
  rather than the trial's internal filtration. The intensity vanishes outside the observation
  window, so both processes are constant after `Tmax` and the martingale property on all of `ℝ`
  says no more than it does on the window. This is the rendering used for compensators of counting
  processes in `MathlibExt/Probability/Statistics/Survival/CountingProcess.lean`.
* `Martingale` compares the process with a conditional expectation, which Mathlib sets to `0` for
  a variable that is not integrable, so the hypothesis carries integrability of `Nᵢ(t) - Λᵢ(t)`:
  trials with an infinite expected spike count are left out, and so is the case
  `E Λ₁(Tmax) = ∞`, which the source's `E Λ₁(Tmax) > θ` allows.
* The source lets `p` grow, so the trials are one i.i.d. sequence and `p` indexes its prefixes;
  the plug-in estimates `λ̂ᵢ` likewise form one sequence, as in the source's hypothesis (7). The
  trials being i.i.d. is stated for the triples `(countᵢ, spikeᵢ, λᵢ)`: `λᵢ` is a functional of
  the `i`-th trial's history, so i.i.d. processes have i.i.d. triples.
* The limit law is the Kolmogorov distribution, the law of `sup_{u ∈ [0,1]} |B(u)|` for a Brownian
  bridge `B`. It enters as the law of `brownianBridgeSup W` for a real Brownian motion `W`
  (`ProbabilityTheory.IsBrownianReal`), which exists by
  `ProbabilityTheory.exists_isBrownianReal` in
  `MathlibExt/Probability/BrownianMotionExistence.lean`.
* Measurability, nonnegativity and integrability of the intensities and of their estimates are
  the standard conditions that make the displayed quantities well defined.

The page also recalls the source's Proposition 1, the plug-in lemma for an i.i.d. sample, as the
explanation of where the rate condition comes from; the result stated here is the page's cumulated
test (the source's Theorem 1), and the plug-in lemma is not stated.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.CumulatedTimeRescalingTestWanted

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω Ω' : Type*}

/-- The counting process `N(t)` of one trial: the number of its spike times `s 0, …, s (c - 1)`
that lie in `(-∞, t]`.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 1 (the counting process of a finite point process),
https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def trialCountingProcess (c : Ω → ℕ) (s : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  ((Finset.range (c ω)).filter fun j ↦ s j ω ≤ t).card

/-- The compensator `Λ(t) = ∫_{[0, t]} f(u) du` of a trial whose conditional intensity is `f`.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 1 (`Λ(t) = ∫₀ᵗ λ(u) du`),
https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def trialCompensator (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in Set.Icc 0 t, f u

/-- A trial observed on `[0, Tmax]`, with spike count `c` and spike times `s`, has conditional
intensity `lam` for the history `hist`: the count and the spike times are measurable and the
intensity is jointly measurable, the spikes lie in `[0, Tmax]` and are pairwise distinct, the
intensity is nonnegative, vanishes outside `[0, Tmax]` and is integrable there, the compensator
`Λ(t) = ∫_{[0, t]} lam` is measurable for the strict past `⨆_{u < t} hist u`, and the compensated
counting process `N(t) - Λ(t)` is a martingale for `hist`.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 1 (a point process is a random countable set of points; its
compensator and conditional intensity are taken for a given history) and Section 2.3 (the trials
of Theorem 1), https://doi.org/10.1186/2190-8567-4-3. The martingale form of the compensator and
the strict-past measurability are this file's rendering of those notions, not the source's
words. -/
def HasConditionalIntensity {m0 : MeasurableSpace Ω} (P : Measure Ω) (hist : Filtration ℝ m0)
    (Tmax : ℝ) (c : Ω → ℕ) (s : ℕ → Ω → ℝ) (lam : Ω → ℝ → ℝ) : Prop :=
  Measurable c ∧ (∀ j, Measurable (s j)) ∧ Measurable (Function.uncurry lam) ∧
    (∀ ω, ∀ j < c ω, s j ω ∈ Set.Icc 0 Tmax) ∧
    (∀ ω, ∀ j < c ω, ∀ k < c ω, s j ω = s k ω → j = k) ∧
    (∀ ω u, 0 ≤ lam ω u) ∧ (∀ ω u, u ∉ Set.Icc 0 Tmax → lam ω u = 0) ∧
    (∀ ω, IntegrableOn (lam ω) (Set.Icc 0 Tmax)) ∧
    (∀ t : ℝ, Measurable[⨆ u < t, hist u] fun ω ↦ trialCompensator (lam ω) t) ∧
    Martingale (fun t ω ↦ (trialCountingProcess c s t ω : ℝ) - trialCompensator (lam ω) t) hist P

/-- The data of trial `i` as a single random element: its spike count, its spike times and its
conditional intensity.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3, Theorem 1 (`p` i.i.d. processes with respective conditional
intensities), https://doi.org/10.1186/2190-8567-4-3. Bundling the three into one random element,
so that "i.i.d." is one hypothesis about them, is this file's device. -/
def trialData (c : ℕ → Ω → ℕ) (s : ℕ → ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ → ℝ) (i : ℕ) (ω : Ω) :
    ℕ × (ℕ → ℝ) × (ℝ → ℝ) :=
  (c i ω, fun j ↦ s i j ω, lam i ω)

/-- The image of trial `i`'s `j`-th spike in the cumulated time-rescaled process: the estimated
compensator `Λ̂ᵢ(Tᵢⱼ)` translated by the total rescaled length `∑_{k < i} Λ̂ₖ(Tmax)` of the earlier
trials, which lays the rescaled trials end to end.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3 and Figure 2 (cumulation of the time-rescaled trials, with
the estimated transformations `Λ̂ᵢ`), https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def cumulatedPoint (Tmax : ℝ) (fhat : ℕ → ℝ → ℝ) (s : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (∑ k ∈ Finset.range i, trialCompensator (fhat k) Tmax) + trialCompensator (fhat i) (s i j)

/-- The points of the cumulated process of the first `p` trials that lie in the window `[0, pθ]`,
indexed by trial number and spike number.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3 (the points of `N̂^{c,p}` in the deterministic window
`[0, pθ]`), https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def cumulatedWindowPoints (p : ℕ) (θ Tmax : ℝ) (fhat : ℕ → ℝ → ℝ) (c : ℕ → ℕ)
    (s : ℕ → ℕ → ℝ) : Finset ((_ : ℕ) × ℕ) :=
  ((Finset.range p).sigma fun i ↦ Finset.range (c i)).filter
    fun q ↦ cumulatedPoint Tmax fhat s q.1 q.2 ≤ (p : ℝ) * θ

/-- The number `N̂^{c,p}([0, pθ])` of points of the cumulated process in the window.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3, Theorem 1 (`N̂^{c,p}([0, pθ])`),
https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def cumulatedWindowCount (p : ℕ) (θ Tmax : ℝ) (fhat : ℕ → ℝ → ℝ) (c : ℕ → ℕ)
    (s : ℕ → ℕ → ℝ) : ℕ :=
  (cumulatedWindowPoints p θ Tmax fhat c s).card

/-- The deviation `sup_{u ∈ [0,1]} |F̂(u) - u|` of the window's points from the uniform
distribution, where `F̂(u)` is the fraction of them whose rescaled position `X / (pθ)` is at most
`u`. An empty window gives the quotient `0 / 0 = 0`.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3, Theorem 1 (the supremum in the displayed statistic),
https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def cumulatedWindowDeviation (p : ℕ) (θ Tmax : ℝ) (fhat : ℕ → ℝ → ℝ) (c : ℕ → ℕ)
    (s : ℕ → ℕ → ℝ) : ℝ :=
  ⨆ u : Set.Icc (0 : ℝ) 1,
    |(((cumulatedWindowPoints p θ Tmax fhat c s).filter
            fun q ↦ cumulatedPoint Tmax fhat s q.1 q.2 / ((p : ℝ) * θ) ≤ (u : ℝ)).card : ℝ) /
          (cumulatedWindowCount p θ Tmax fhat c s : ℝ) - (u : ℝ)|

/-- The cumulated time-rescaling test statistic
`√(N̂^{c,p}([0, pθ])) · sup_{u ∈ [0,1]} |F̂(u) - u|`.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3, Theorem 1 (the displayed statistic),
https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def cumulatedStatistic (p : ℕ) (θ Tmax : ℝ) (fhat : ℕ → ℝ → ℝ) (c : ℕ → ℕ)
    (s : ℕ → ℕ → ℝ) : ℝ :=
  Real.sqrt (cumulatedWindowCount p θ Tmax fhat c s) *
    cumulatedWindowDeviation p θ Tmax fhat c s

/-- The supremum `sup_{u ∈ [0,1]} |B(u)|` of the Brownian bridge `B(u) = W(u) - u W(1)` built from
a real Brownian motion `W`. The Kolmogorov distribution `K` of the source below is the law of this
variable; the source names `K` as a tabulated distribution and does not write it this way.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.1 (the limit law `K` of the Kolmogorov–Smirnov statistic),
https://doi.org/10.1186/2190-8567-4-3. -/
noncomputable def brownianBridgeSup (W : ℝ≥0 → Ω' → ℝ) (ω : Ω') : ℝ :=
  ⨆ u : Set.Icc (0 : ℝ≥0) 1, |W (u : ℝ≥0) ω - ((u : ℝ≥0) : ℝ) * W 1 ω|

/-- **Cumulated time-rescaling test with subsampled plug-in.** Let `N₁, N₂, …` be i.i.d. point
processes on `[0, Tmax]`, trial `i` having conditional intensity `λᵢ` for a history `ℱᵢ`, and let
`λ̂ᵢ ≥ 0` be estimates of the `λᵢ` with

`p^{-1/2} ∑_{i < p} ∫_0^{Tmax} |λ̂ᵢ(u) - λᵢ(u)| du → 0` in probability.

Rescale trial `i` by `Λ̂ᵢ(t) = ∫_0^t λ̂ᵢ`, lay the rescaled trials end to end into the cumulated
process `N̂^{c,p}`, and let `F̂` be the empirical distribution function of the points of `N̂^{c,p}`
in the window `[0, pθ]`, rescaled to `[0, 1]`. Then for every `θ > 0` with `E Λ₁(Tmax) > θ`,

`√(N̂^{c,p}([0, pθ])) · sup_{u ∈ [0,1]} |F̂(u) - u|`

converges in law, as `p → ∞`, to `sup_{u ∈ [0,1]} |B(u)|` for a Brownian bridge `B`, that is, to
the Kolmogorov distribution `K`.

The source's positive observation window is `_hTmax`; Lean does not need it, since
`0 < θ < E Λ₁(Tmax)` already forces `0 < Tmax`.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests
and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical
Neuroscience 4 (2014), 3, Section 2.3, Theorem 1 and equation (7),
https://doi.org/10.1186/2190-8567-4-3. -/
public theorem_wanted tendstoInDistribution_cumulatedStatistic
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m0' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (Tmax θ : ℝ) (_hTmax : 0 < Tmax) (hθ : 0 < θ)
    (count : ℕ → Ω → ℕ) (spike : ℕ → ℕ → Ω → ℝ) (lam lamhat : ℕ → Ω → ℝ → ℝ)
    (hist : ℕ → Filtration ℝ m0) (W : ℝ≥0 → Ω' → ℝ)
    (hintensity : ∀ i, HasConditionalIntensity P (hist i) Tmax (count i) (spike i) (lam i))
    (hident : ∀ i, IdentDistrib (trialData count spike lam i) (trialData count spike lam 0) P P)
    (hindep : iIndepFun (trialData count spike lam) P)
    (hhatnonneg : ∀ i ω u, 0 ≤ lamhat i ω u)
    (hhatmeas : ∀ i, Measurable (Function.uncurry (lamhat i)))
    (hhatint : ∀ i ω, IntegrableOn (lamhat i ω) (Set.Icc 0 Tmax))
    (hrate : TendstoInMeasure P
      (fun p ω ↦ (∑ i ∈ Finset.range p, ∫ u in Set.Icc 0 Tmax, |lamhat i ω u - lam i ω u|) /
        Real.sqrt p) atTop 0)
    (hmean : θ < ∫ ω, trialCompensator (lam 0 ω) Tmax ∂P)
    (hW : IsBrownianReal W P') :
    TendstoInDistribution
      (fun (p : ℕ) (ω : Ω) ↦
        cumulatedStatistic p θ Tmax (fun i ↦ lamhat i ω) (fun i ↦ count i ω)
          (fun i j ↦ spike i j ω))
      atTop (brownianBridgeSup W) (fun _ ↦ P) P'

end WantedExt.Biology.CumulatedTimeRescalingTestWanted
