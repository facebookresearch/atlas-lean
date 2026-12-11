/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.TsodyksMarkram
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.FixedPoints.Defs

/-! # Periodic steady state of the Tsodyks–Markram synapse -/

@[expose] public section

namespace WantedExt.Biology.TsodyksMarkramPeriodicWanted

open Filter
open scoped Topology
open WantedExt.Biology.TsodyksMarkramWanted

/-- **Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking.** Let baseline
utilization `U` satisfy `0 < U ≤ 1`, let the depression recovery and facilitation decay times
`τD` and `τF` be positive, let absolute efficacy `A > 0`, and let firing frequency `f > 0`.
Put `eF = exp(-1/(f τF))` and `eD = exp(-1/(f τD))`, both strictly between zero and one.

The state at a spike is the pair `(x⁻, u⁺)` of pre-spike resources and post-spike utilization.
For any first spike time `t₀ > 0`, sample an `IsRestingSynapticState` trajectory at
spikes `t₀ + k/f` (`k = 0` is the first spike). The next pair is given by
`x_next = (1 - eD) + (1 - u⁺) eD x⁻` and `u_next = U + (1 - U) eF u⁺`. The utilization slope
`(1 - U) eF` lies in `[0, 1)`. The state map has exactly one fixed point `(x∞, u∞)`, where
`u∞ = U / (1 - (1 - U) eF) ∈ [U, 1]` and `x∞ = (1 - eD) / (1 - (1 - u∞) eD) ∈ (0, 1)`.
Here `IsRestingSynapticState` uses `x(0) = 1`, `u(0) = 0`, the between-spike derivative rules
`x' = (1 - x) / τD`, `u' = -u / τF`, and updates utilization before depleting resources.

For every initial pair in `[0, 1]²`, not just the resting trajectory's first-spike pair, the
iterated state's maximum coordinate error is bounded by `C q^k` for some `C > 0` and
`0 < q < 1`. Its efficacy tends to `A u∞ x∞`, as does `responseAmplitude` along
a periodic resting trajectory. The positivity assumption `_hA` is retained from the model;
the algebra and convergence also hold without it.

Source: M. Tsodyks, K. Pawelzik and H. Markram, “Neural Networks with Dynamic Synapses”,
*Neural Computation* 10(4) (1998), 821–835, https://doi.org/10.1162/089976698300017502,
§2.1, p. 823, Eqs. (2.2)–(2.3) and the steady utilization below Eq. (2.3). The source does not
prove the resource recurrence, the bounds on `u∞` and `x∞`, uniqueness of the joint fixed point,
the exponential bound or the efficacy limits. These concern the two-variable model with
recovery toward `1`, not the active/inactive resource kinetics of Eq. (2.1). -/
public theorem_wanted tsodyks_markram_periodic_steady_state
    (U τD τF A f : ℝ) (hU_pos : 0 < U) (hU_le : U ≤ 1)
    (hτD : 0 < τD) (hτF : 0 < τF) (_hA : 0 < A) (hf : 0 < f) :
    let eF := Real.exp (-1 / (f * τF))
    let eD := Real.exp (-1 / (f * τD))
    let step : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((1 - eD) + (1 - p.2) * eD * p.1, U + (1 - U) * eF * p.2)
    let uSteady := U / (1 - (1 - U) * eF)
    let xSteady := (1 - eD) / (1 - (1 - uSteady) * eD)
    let efficacy := A * uSteady * xSteady
    eF ∈ Set.Ioo 0 1 ∧ eD ∈ Set.Ioo 0 1 ∧ (1 - U) * eF ∈ Set.Ico 0 1 ∧
    uSteady ∈ Set.Icc U 1 ∧ xSteady ∈ Set.Ioo 0 1 ∧
    Function.IsFixedPt step (xSteady, uSteady) ∧
    (∀ p, Function.IsFixedPt step p → p = (xSteady, uSteady)) ∧
    (∀ p : ℝ × ℝ, p.1 ∈ Set.Icc 0 1 → p.2 ∈ Set.Icc 0 1 →
      (∃ C q : ℝ, 0 < C ∧ q ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ,
        let s := step^[k] p
        max |s.1 - xSteady| |s.2 - uSteady| ≤ C * q ^ k) ∧
      Tendsto (fun k : ℕ =>
        let s := step^[k] p
        A * s.2 * s.1) atTop (𝓝 efficacy)) ∧
    ∀ (t₀ : ℝ) (x u : ℝ → ℝ) (xMinus uMinus : ℕ → ℝ), 0 < t₀ →
      let spike : ℕ → ℝ := fun k => t₀ + (k : ℝ) / f
      IsRestingSynapticState U τD τF spike x u xMinus uMinus →
      (∀ k : ℕ, (xMinus (k + 1), u (spike (k + 1))) = step (xMinus k, u (spike k))) ∧
      Tendsto (responseAmplitude A spike u xMinus) atTop (𝓝 efficacy)

end WantedExt.Biology.TsodyksMarkramPeriodicWanted
