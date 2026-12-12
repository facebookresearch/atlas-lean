/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Dynamics.FiniteKuramotoModelShared
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring

/-!
# Two-oscillator Kuramoto phase-difference reduction

For two all-to-all coupled Kuramoto oscillators with natural frequencies `ω : Fin 2 → ℝ`
and coupling strength `K`, the phase difference `φ s = θ s 0 - θ s 1` and the mean phase
`θ̄ s = (θ s 0 + θ s 1) / 2` of a solution trajectory `θ` decouple exactly: the difference
moves at `(ω 0 - ω 1) - K * Real.sin (θ t 0 - θ t 1)` while the mean moves at the constant
velocity `(ω 0 + ω 1) / 2`, the coupling terms cancelling in the mean. The proof projects
the trajectory derivative onto each component via Mathlib's `hasDerivAt_pi`, combines
the components with `HasDerivAt.fun_sub`, `HasDerivAt.fun_add` and `HasDerivAt.div_const`,
and evaluates the two-oscillator field (`Fin.sum_univ_two` plus oddness of sine), closing
the resulting field identities by `ring`.

## Main results

* `kuramotoField_twoOscillatorPhaseDiff`:
  the phase-difference reduction stated above, for every real `K`.

Source: S. H. Strogatz, _Nonlinear Dynamics and Chaos_, 2nd ed., CRC Press, 2018,
Section 8.6 (coupled oscillators and phase locking), https://doi.org/10.1201/9780429492563.

Source: S. H. Strogatz, "From Kuramoto to Crawford: exploring the onset of synchronization
in populations of coupled oscillators", Physica D 143 (2000), no. 1–4, 1–20, Section 2,
https://doi.org/10.1016/S0167-2789%2800%2900094-4.
-/

@[expose] public section

open WantedExt.Dynamics.FiniteKuramotoModel

namespace MathlibExt.Dynamics.TwoOscillatorKuramotoPhaseDiff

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
public theorem kuramotoField_twoOscillatorPhaseDiff
    (omega : Fin 2 → ℝ) (K : ℝ) (θ : ℝ → Fin 2 → ℝ)
    (hθ : ∀ t, HasDerivAt θ (kuramotoField 2 omega K (θ t)) t) :
    ∀ t, HasDerivAt (fun s => θ s 0 - θ s 1)
      ((omega 0 - omega 1) - K * Real.sin (θ t 0 - θ t 1)) t ∧
      HasDerivAt (fun s => (θ s 0 + θ s 1) / 2) ((omega 0 + omega 1) / 2) t
    := by
  intro t
  have h0 := hasDerivAt_pi.1 (hθ t) 0
  have h1 := hasDerivAt_pi.1 (hθ t) 1
  have hdiff := h0.fun_sub h1
  have hmean := (h0.fun_add h1).div_const 2
  have e0 : kuramotoField 2 omega K (θ t) 0
      = omega 0 + K / 2 * Real.sin (θ t 1 - θ t 0) := by
    simp [kuramotoField, Fin.sum_univ_two]
  have e1 : kuramotoField 2 omega K (θ t) 1
      = omega 1 + K / 2 * Real.sin (θ t 0 - θ t 1) := by
    simp [kuramotoField, Fin.sum_univ_two]
  have hsin : Real.sin (θ t 1 - θ t 0) = -Real.sin (θ t 0 - θ t 1) := by
    rw [show θ t 1 - θ t 0 = -(θ t 0 - θ t 1) by ring, Real.sin_neg]
  have hEq1 : kuramotoField 2 omega K (θ t) 0 - kuramotoField 2 omega K (θ t) 1
      = (omega 0 - omega 1) - K * Real.sin (θ t 0 - θ t 1) := by
    rw [e0, e1, hsin]; ring
  have hEq2 : (kuramotoField 2 omega K (θ t) 0 + kuramotoField 2 omega K (θ t) 1) / 2
      = (omega 0 + omega 1) / 2 := by
    rw [e0, e1, hsin]; ring
  refine ⟨?_, ?_⟩
  · rw [← hEq1]
    exact hdiff
  · rw [← hEq2]
    exact hmean

end MathlibExt.Dynamics.TwoOscillatorKuramotoPhaseDiff
