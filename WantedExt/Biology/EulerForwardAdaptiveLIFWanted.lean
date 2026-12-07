/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Stable oscillation band of the Euler-forward adaptive LIF neuron -/

@[expose] public section

namespace WantedExt.Biology.EulerForwardAdaptiveLIFWanted

open Filter Matrix
open scoped Topology

noncomputable section

def decay (Δt τ : ℝ) : ℝ := Real.exp (-Δt / τ)

def transition (α β a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![α, -(1 - α); a * (1 - β), β]

def step (α β a b I S : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α * x 0 + (1 - α) * (-x 1 + I), β * x 1 + (1 - β) * (a * x 0 + b * S)]

/-- Lyapunov stability of zero and convergence of every homogeneous subthreshold trajectory. -/
def AsymptoticallyStable (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : Fin 2 → ℝ, ‖x‖ < δ → ∀ n : ℕ, ‖(A ^ n).mulVec x‖ < ε) ∧
  ∀ x : Fin 2 → ℝ, Tendsto (fun n : ℕ => (A ^ n).mulVec x) atTop (nhds 0)

def oscillationThreshold (α β : ℝ) : ℝ :=
  (α - β) ^ 2 / (4 * (1 - α) * (1 - β))

def stabilityThreshold (α β : ℝ) : ℝ :=
  (1 - α * β) / ((1 - α) * (1 - β))

def eigenPlus (α β a : ℝ) : ℂ :=
  (((α + β) / 2 : ℝ) : ℂ) + Complex.I / 2 *
    (Real.sqrt (4 * a * (1 - α) * (1 - β) - (α - β) ^ 2) : ℂ)

def eigenMinus (α β a : ℝ) : ℂ :=
  (((α + β) / 2 : ℝ) : ℂ) - Complex.I / 2 *
    (Real.sqrt (4 * a * (1 - α) * (1 - β) - (α - β) ^ 2) : ℂ)

def pairModulus (α β a : ℝ) : ℝ :=
  Real.sqrt (α * β + a * (1 - α) * (1 - β))

def frequency (Δt : ℝ) (z : ℂ) : ℝ := |z.arg| / (2 * Real.pi * Δt)

def nyquistFrequency (Δt : ℝ) : ℝ := 1 / (2 * Δt)

def angleSupremum (α β : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (4 - (α + β) ^ 2) / 2)

/-- For positive membrane time constants and a fixed positive time step, the simultaneous
previous-state Euler-forward update of the adaptive leaky integrate-and-fire neuron has
transition matrix `transition α β a`, with `α = exp (-Δt / τu)` and `β = exp (-Δt / τw)`.
Its homogeneous subthreshold recurrence is asymptotically stable exactly when
`-1 < a < stabilityThreshold α β`. Above `oscillationThreshold α β` its stable spectrum is
the nonreal pair `eigenPlus α β a`, `eigenMinus α β a`, with common modulus
`sqrt (α * β + a * (1 - α) * (1 - β))`. On the remaining stable interval the spectrum is real;
"without oscillating" here refers to this spectral classification, not monotonicity of all
trajectories. In the complex-pair regime the modulus increases strictly with coupling and
reaches one at the stability boundary. The positive eigenvalue real part bounds the intrinsic
frequency strictly below half the Nyquist frequency. The stable eigenvalue angles have
supremum `arcsin (sqrt (4 - (α + β)^2) / 2)`, approached at the excluded stability boundary;
this supremum tends to zero as both time constants tend to infinity with the time step fixed.
Stability concerns zero input and zero spikes, not forced or reset dynamics.

Source: M. Baronig, R. Ferrand, S. Sabathiel, R. Legenstein,
"Advancing spatio-temporal processing through adaptation in spiking neural networks",
Nature Communications 16 (2025), 5776, Eqs. (6), (9), (26)–(45), (70),
Lemmas 1.3, 1.4, 1.7, 1.8, Corollary 1.4.1,
https://doi.org/10.1038/s41467-025-60878-z (PMCID: PMC12218304). -/
public theorem_wanted spectrum_stability_frequencyBand (τu τw Δt : ℝ)
    (hτu : 0 < τu) (hτw : 0 < τw) (hΔt : 0 < Δt) :
    let α := decay Δt τu
    let β := decay Δt τw
    let a₀ := oscillationThreshold α β
    let aMax := stabilityThreshold α β
    (0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 ≤ a₀ ∧ a₀ < aMax) ∧
    (∀ (a b I S : ℝ) (x : Fin 2 → ℝ),
      step α β a b I S x = (transition α β a).mulVec x +
        ![(1 - α) * I, (1 - β) * b * S]) ∧
    (∀ (a b : ℝ) (x : Fin 2 → ℝ),
      step α β a b 0 0 x = (transition α β a).mulVec x) ∧
    (∀ a : ℝ, AsymptoticallyStable (transition α β a) ↔ a ∈ Set.Ioo (-1) aMax) ∧
    (∀ a ∈ Set.Ioo a₀ aMax,
      spectrum ℂ ((transition α β a).map (algebraMap ℝ ℂ)) =
        {eigenPlus α β a, eigenMinus α β a} ∧
      0 < (eigenPlus α β a).im ∧ (eigenMinus α β a).im < 0 ∧
      spectralRadius ℂ ((transition α β a).map (algebraMap ℝ ℂ)) =
        ENNReal.ofReal (pairModulus α β a) ∧
      (∀ z ∈ spectrum ℂ ((transition α β a).map (algebraMap ℝ ℂ)),
        ‖z‖ = pairModulus α β a) ∧
      AsymptoticallyStable (transition α β a)) ∧
    (∀ a ∈ Set.Ioc (-1) a₀,
      (∀ z ∈ spectrum ℂ ((transition α β a).map (algebraMap ℝ ℂ)), z.im = 0) ∧
      AsymptoticallyStable (transition α β a)) ∧
    (∀ a ∈ Set.Icc a₀ aMax,
      ‖eigenPlus α β a‖ = pairModulus α β a ∧
      ‖eigenMinus α β a‖ = pairModulus α β a) ∧
    StrictMonoOn (pairModulus α β) (Set.Icc a₀ aMax) ∧
    (pairModulus α β aMax = 1 ∧
      spectralRadius ℂ ((transition α β aMax).map (algebraMap ℝ ℂ)) = 1 ∧
      ¬AsymptoticallyStable (transition α β aMax)) ∧
    (∀ a ∈ Set.Ioo a₀ aMax,
      ∀ z ∈ spectrum ℂ ((transition α β a).map (algebraMap ℝ ℂ)),
        z.re = (α + β) / 2 ∧ 0 < z.re ∧
        0 < |z.arg| ∧ |z.arg| < Real.pi / 2 ∧
        |z.arg| < angleSupremum α β ∧
        frequency Δt z < 1 / (4 * Δt) ∧
        1 / (4 * Δt) = nyquistFrequency Δt / 2) ∧
    IsLUB ((fun a : ℝ => |(eigenPlus α β a).arg|) '' Set.Ioo a₀ aMax)
      (angleSupremum α β) ∧
    Tendsto (fun a : ℝ => |(eigenPlus α β a).arg|)
      (nhdsWithin aMax (Set.Ioo a₀ aMax)) (nhds (angleSupremum α β)) ∧
    Tendsto (fun t : ℝ × ℝ => angleSupremum (decay Δt t.1) (decay Δt t.2))
      ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (nhds 0)

end

end WantedExt.Biology.EulerForwardAdaptiveLIFWanted
