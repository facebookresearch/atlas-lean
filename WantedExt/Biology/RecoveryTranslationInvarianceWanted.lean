/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.RecoveryTranslationInvariance

open Filter Set
open scoped Topology

/-- **Recovery translation invariance.** The circulating-current fraction `F Φ t` lies in `[0, 1]`
for intensities `Φ ∈ [Φ₀, Φmax]` and times `t ≥ 0`, with `0 < Φ₀ < Φmax`. Fix a time `t₀ ≥ 0`.

Recovery translation invariance with shift `h` means that `h` is continuous on
`[1, Φmax / Φ₀]`, vanishes at `1`, and is positive on `(1, Φmax / Φ₀]`. Scaling a flash of
intensity `Φ ∈ [Φ₀, Φmax]` by `s ≥ 1` with `s * Φ ≤ Φmax` gives
`F (s * Φ) t = F Φ (t - h s)` whenever `t - h s ≥ t₀ + h (Φ / Φ₀)`. Each trace in the
intensity interval tends to `1` at `+∞`, and `F Φ₀ t < 1` for every `t ≥ t₀`.

This is equivalent to having a time constant `τ > 0` such that `h s = τ * log s` on
`[1, Φmax / Φ₀]`, and a function `H` on `[0, x₀]` with values in `[0, 1]`, where
`x₀ = Φ₀ * exp (-t₀ / τ)`. It satisfies `H 0 = 1`, tends to `1` from the right at `0`, and is
strictly less than `1` on `(0, x₀]`. For each allowed `Φ`, the trace is `H (Φ * exp (-t / τ))`
whenever `Φ * exp (-t / τ) ≤ x₀`, i.e. `t ≥ t₀ + τ * log (Φ / Φ₀)`. The functions are written on
`ℝ`; no value of `h` or `H` outside its specified interval is constrained.

Source: S. Nikonov, N. Engheta and E. N. Pugh Jr., *Kinetics of recovery of the dark-adapted
salamander rod photoresponse*, Journal of General Physiology 111(1) (1998), 7–37,
https://doi.org/10.1085/jgp.111.1.7, Theoretical Analysis, Eqs. (1)–(3) and Theorem 1, and Appendix I,
Lemma and Theorem 1. The source does not prove this exact bounded-window formulation with the
intensity-dependent entry time, strict finite-time nonrecovery at `Φ₀`, and local conditions on `H`
at and to the right of zero. -/
public theorem_wanted recoveryTranslationInvariance (F : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    {Φ₀ Φmax t₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦmax : Φ₀ < Φmax) (ht₀ : 0 ≤ t₀)
    (hF : ∀ Φ ∈ Icc Φ₀ Φmax, ∀ t ≥ 0, F Φ t ∈ Icc (0 : ℝ) 1) :
    (ContinuousOn h (Icc 1 (Φmax / Φ₀)) ∧ h 1 = 0 ∧
      (∀ s ∈ Ioc 1 (Φmax / Φ₀), 0 < h s) ∧
      (∀ Φ ∈ Icc Φ₀ Φmax, ∀ s ≥ 1, s * Φ ≤ Φmax → ∀ t,
        t₀ + h (Φ / Φ₀) ≤ t - h s → F (s * Φ) t = F Φ (t - h s)) ∧
      (∀ Φ ∈ Icc Φ₀ Φmax, Tendsto (F Φ) atTop (𝓝 1)) ∧
      (∀ t ≥ t₀, F Φ₀ t < 1)) ↔
    ∃ τ > 0, (∀ s ∈ Icc 1 (Φmax / Φ₀), h s = τ * Real.log s) ∧
      ∃ H : ℝ → ℝ,
        let x₀ := Φ₀ * Real.exp (-t₀ / τ)
        MapsTo H (Icc 0 x₀) (Icc 0 1) ∧ H 0 = 1 ∧ Tendsto H (𝓝[>] 0) (𝓝 1) ∧
          (∀ x ∈ Ioc 0 x₀, H x < 1) ∧
          ∀ Φ ∈ Icc Φ₀ Φmax, ∀ t, Φ * Real.exp (-t / τ) ≤ x₀ →
            F Φ t = H (Φ * Real.exp (-t / τ))

end WantedExt.Biology.RecoveryTranslationInvariance
