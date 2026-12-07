/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Non-Markovian interspike intervals with inhibitory delayed feedback -/

@[expose] public section

namespace WantedExt.Biology.InhibitoryBindingNeuronWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The interspike intervals of the output spike times `T`, indexed from the spike at time zero. -/
def isi {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (k : ℕ) (ω : Ω) : ℝ≥0 :=
  T (k + 1) ω - T k ω

/-- The first `n` intervals, including the empty history when `n = 0`. -/
def history {Ω : Type*} (t : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : Fin n → ℝ≥0 :=
  fun i => t i ω

/-- Threshold-two firing after a spike at `T`, with empty excitatory memory and one inhibitory
impulse due at `T + s`. A qualifying pair consists of consecutive input arrivals after `T`,
separated by less than the storage lifetime `τ`, with no inhibition between them. The first such
pair fires. At a simultaneous input and inhibition, inhibition acts first; Poisson stimulation
independent of the initial line state makes this convention irrelevant almost surely. -/
noncomputable def IsNextSpike {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (τ T s u : ℝ≥0)
    (ω : Ω) : Prop :=
  IsLeast {v : ℝ≥0 | ∃ i : ℕ,
    let a := PoissonProcess.hittingTime N (i + 1) ω
    let b := PoissonProcess.hittingTime N (i + 2) ω
    T < a ∧ a < b ∧ b - a < τ ∧ (b < T + s ∨ T + s ≤ a) ∧ v = b} u

/-- **Non-Markovian interspike intervals of an inhibitory binding neuron with delayed feedback.**
Let excitatory inputs be a Poisson process of positive intensity `r`, let the storage time be `τ`,
and let the positive feedback delay satisfy `Δ < τ`. The neuron has threshold two, clears its
memory at every output spike, and loses each stored input abruptly after time `τ` (`hfire`).
An inhibitory arrival clears all stored inputs, including doing nothing to empty memory.
The feedback line holds one impulse: a new spike is ignored while that impulse is travelling,
and otherwise enters the empty line with delay `Δ` (`hfeedback`). Its remaining travel time at
each interval's start lies in `(0, Δ]` (`hline`).

The initial line state is independent of future Poisson arrivals (`hind`), as in the source's
exogenous Poisson stimulation. Spike times and line states are almost everywhere measurable,
and the output ISI path has a shift-invariant law (`hstationary`). Positive rate and delay make
explicit the source's nondegenerate model; positivity of `τ` follows from `hΔ` and `hΔτ`.

For every `n : ℕ`, the conditional law of `t (n + 1)` given `t 0, ..., t n` differs, on a set of
positive probability, from its conditional law given `t 1, ..., t n`. This expresses the source's
conditional-density dependence on `t 0` independently of the chosen version: density equality
is understood almost everywhere. It already violates the order-`n` Markov property at time `n + 1`,
so the stationary ISI sequence has no finite Markov order, including order zero.

Sources: K. G. Kravchuk and A. K. Vidybida, "Firing statistics of inhibitory neuron with delayed
feedback. II: Non-Markovian behavior", Biosystems 112 (2013), 233–248,
https://doi.org/10.1016/j.biosystems.2013.02.002; preprint arXiv:1210.3229 (2012), model and main
theorem, https://doi.org/10.48550/arXiv.1210.3229. -/
public theorem_wanted isi_not_markov_of_any_finite_order
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r τ Δ : ℝ≥0) (hr : 0 < r) (hΔ : 0 < Δ) (hΔτ : Δ < τ)
    (N : ℝ≥0 → Ω → ℕ) (hPoisson : IsPoissonProcess N r P)
    (T s : ℕ → Ω → ℝ≥0)
    (hT : ∀ k, AEMeasurable (T k) P) (hs : ∀ k, AEMeasurable (s k) P)
    (hzero : ∀ᵐ ω ∂P, T 0 ω = 0)
    (hind : IndepFun (s 0) (fun ω i => PoissonProcess.hittingTime N (i + 1) ω) P)
    (hline : ∀ᵐ ω ∂P, ∀ k, 0 < s k ω ∧ s k ω ≤ Δ)
    (hfire : ∀ᵐ ω ∂P, ∀ k, IsNextSpike N τ (T k ω) (s k ω) (T (k + 1) ω) ω)
    (hfeedback : ∀ᵐ ω ∂P, ∀ k,
      s (k + 1) ω = if isi T k ω < s k ω then s k ω - isi T k ω else Δ)
    (hstationary : ∀ k,
      P.map (fun ω j => isi T (j + k) ω) = P.map (fun ω j => isi T j ω)) :
    let t := isi T
    ∀ n : ℕ, ¬ (∀ᵐ ω ∂P,
      condDistrib (t (n + 1)) (history t (n + 1)) P (history t (n + 1) ω) =
        condDistrib (t (n + 1)) (history (fun k => t (k + 1)) n) P
          (history (fun k => t (k + 1)) n ω))

end WantedExt.Biology.InhibitoryBindingNeuronWanted
