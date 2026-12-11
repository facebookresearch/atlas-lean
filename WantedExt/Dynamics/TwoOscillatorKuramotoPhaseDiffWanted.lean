/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Dynamics.FiniteKuramotoModelShared

@[expose] public section

open WantedExt.Dynamics.FiniteKuramotoModel

namespace WantedExt.Dynamics.TwoOscillatorKuramotoPhaseDiff

/-- **Two-oscillator Kuramoto phase-difference reduction.** For two all-to-all coupled
Kuramoto oscillators with natural frequencies `ω : Fin 2 → ℝ` and coupling strength `K`,
let `θ : ℝ → Fin 2 → ℝ` be a solution trajectory, i.e.
`∀ t, HasDerivAt θ (kuramotoField 2 ω K (θ t)) t`. Writing `φ s = θ s 0 - θ s 1` for the
phase difference and `θ̄ s = (θ s 0 + θ s 1) / 2` for the mean phase, they decouple exactly:
`∀ t, HasDerivAt (fun s => θ s 0 - θ s 1) ((ω 0 - ω 1) - K * Real.sin (θ t 0 - θ t 1)) t`
(so `φ̇ = Δω - K sin φ`) and
`HasDerivAt (fun s => (θ s 0 + θ s 1) / 2) ((ω 0 + ω 1) / 2) t`
(so `θ̄̇ = (ω 0 + ω 1) / 2`), with the coupling terms cancelling in the mean. The field is
`kuramotoField 2 ω K`, i.e. `K / 2` per pair; the identities hold for every real `K`,
generalizing the source's `K ≥ 0` convention.

Source: S. H. Strogatz, _Nonlinear Dynamics and Chaos_, 2nd ed., CRC Press, 2018,
Section 8.6 (coupled oscillators and phase locking), https://doi.org/10.1201/9780429492563.

Source: S. H. Strogatz, "From Kuramoto to Crawford: exploring the onset of synchronization
in populations of coupled oscillators", Physica D 143 (2000), no. 1–4, 1–20, Section 2,
https://doi.org/10.1016/S0167-2789%2800%2900094-4. -/
public theorem_wanted kuramotoField_twoOscillatorPhaseDiff
    (omega : Fin 2 → ℝ) (K : ℝ) (θ : ℝ → Fin 2 → ℝ)
    (hθ : ∀ t, HasDerivAt θ (kuramotoField 2 omega K (θ t)) t) :
    ∀ t, HasDerivAt (fun s => θ s 0 - θ s 1)
      ((omega 0 - omega 1) - K * Real.sin (θ t 0 - θ t 1)) t ∧
      HasDerivAt (fun s => (θ s 0 + θ s 1) / 2) ((omega 0 + omega 1) / 2) t

end WantedExt.Dynamics.TwoOscillatorKuramotoPhaseDiff
