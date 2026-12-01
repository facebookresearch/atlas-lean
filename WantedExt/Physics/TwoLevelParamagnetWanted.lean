/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Magnetization of a two-level paramagnet and Curie's law -/

open Asymptotics Filter Topology

namespace WantedExt.Physics

open Real

/-- Let `N > 0` independent magnetic moments per unit volume have two states, indexed by the sign
`s ∈ {1, -1}`: moment component `s * μ₀` along a fixed axis, with `μ₀ > 0`, and energy
`-s * μ₀ * B`, where `B` is the component of the field along the same fixed axis. The moment
components, `B` and the magnetization `M` are all signed along that one axis, so for `B < 0` the
state `s = 1` has its moment against the field. At temperature `T > 0`, with
`k > 0` Boltzmann's constant, the occupation probability of state `s` is proportional to
`exp (-(energy s) / (k * T))`. The mean moment `⟨μ⟩` is the probability-weighted sum of the moment
components, and the magnetization is `M B = N * ⟨μ⟩`. Then for every `B`,
`⟨μ⟩ = μ₀ * tanh (μ₀ * B / (k * T))` and `M B = N * μ₀ * tanh (μ₀ * B / (k * T))`;
`M` is odd and strictly increasing, `|M B| < N * μ₀`, `M B → N * μ₀` as `B → ∞` and
`M B → -(N * μ₀)` as `B → -∞`, and `M B = N * μ₀ ^ 2 / (k * T) * B + O(B ^ 3)` as `B → 0`, with
`B` the variable, so the
weak-field susceptibility `N * μ₀ ^ 2 / (k * T)` is proportional to `1 / T` (Curie's law).

For an electron spin with `g`-factor `g`, `μ₀ = g * μ_B / 2` with `μ_B = q_e * ħ / (2 * m)`; the
statement takes `μ₀` as given. States of higher angular momentum are not covered.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 35-4, Eqs. (35.8)–(35.25). -/
public theorem_wanted twoLevel_paramagnet_magnetization {N μ₀ k T : ℝ} (hN : 0 < N)
    (hμ : 0 < μ₀) (hk : 0 < k) (hT : 0 < T) :
    let w : ℝ → ℝ → ℝ := fun B s => exp (-(-s * μ₀ * B) / (k * T))
    let meanMoment : ℝ → ℝ := fun B =>
      (∑ s ∈ ({1, -1} : Finset ℝ), s * μ₀ * w B s) / ∑ s ∈ ({1, -1} : Finset ℝ), w B s
    let M : ℝ → ℝ := fun B => N * meanMoment B
    (∀ B : ℝ, meanMoment B = μ₀ * tanh (μ₀ * B / (k * T)) ∧
      M B = N * μ₀ * tanh (μ₀ * B / (k * T))) ∧
    (∀ B : ℝ, M (-B) = -M B) ∧ StrictMono M ∧ (∀ B : ℝ, |M B| < N * μ₀) ∧
    Tendsto M atTop (𝓝 (N * μ₀)) ∧ Tendsto M atBot (𝓝 (-(N * μ₀))) ∧
    (fun B : ℝ => M B - N * μ₀ ^ 2 / (k * T) * B) =O[𝓝 0] fun B : ℝ => B ^ 3

end WantedExt.Physics
