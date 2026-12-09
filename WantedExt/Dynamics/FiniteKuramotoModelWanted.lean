/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open scoped ContDiff

namespace WantedExt.Dynamics.FiniteKuramotoModel

/-- The all-to-all finite-`N` Kuramoto vector field on `ℝ^N`: for a natural-frequency vector
`ω`, coupling strength `K` and phases `θ`, the `i`-th component is
`ω i + (K / N) * ∑ j, sin (θ j - θ i)`, coupling every pair of phases through the sine of
their phase difference with uniform strength `K / N`.

Source: S. H. Strogatz, "From Kuramoto to Crawford: exploring the onset of synchronization in
populations of coupled oscillators", Physica D 143 (2000), no. 1–4, 1–20, Section 2, Equation
(2.1), https://doi.org/10.1016/S0167-2789%2800%2900094-4; Y. Kuramoto, "Self-entrainment of a
population of coupled non-linear oscillators", Lecture Notes in Physics 39, Springer, 1975,
pp. 420–422, https://doi.org/10.1007/BFb0013365. -/
noncomputable def kuramotoField (N : ℕ) (omega : Fin N → ℝ) (K : ℝ) (θ : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i => omega i + K / (N : ℝ) * ∑ j, Real.sin (θ j - θ i)

/-- **Smoothness of the finite-`N` Kuramoto model.** For `N ≥ 2`, natural frequencies
`ω ∈ ℝ^N` and coupling strength `K ≥ 0`, the all-to-all Kuramoto vector field `kuramotoField`
is a `C^∞` (smooth autonomous) vector field on `ℝ^N`, and it descends to a smooth vector field
on the `N`-torus `(ℝ / 2πℤ)^N`: there is `F : (Fin N → Real.Angle) → (Fin N → ℝ)` with
`F (fun i => ↑(θ i)) = kuramotoField N ω K θ` for all `θ`, whose lift
`fun θ => F (fun i => ↑(θ i))` is `C^∞`.

Source: Y. Kuramoto, "Self-entrainment of a population of coupled non-linear oscillators",
Lecture Notes in Physics 39, Springer, 1975, pp. 420–422,
https://doi.org/10.1007/BFb0013365.

Source: S. H. Strogatz, "From Kuramoto to Crawford: exploring the
onset of synchronization in populations of coupled oscillators", Physica D 143 (2000), no. 1–4,
1–20, Section 2, Equation (2.1), https://doi.org/10.1016/S0167-2789%2800%2900094-4. -/
public theorem_wanted kuramotoField_contDiff (N : ℕ) (hN : 2 ≤ N) (omega : Fin N → ℝ)
    (K : ℝ) (hK : 0 ≤ K) :
    ContDiff ℝ ∞ (kuramotoField N omega K) ∧
      ∃ F : (Fin N → Real.Angle) → (Fin N → ℝ),
        (∀ θ : Fin N → ℝ, F (fun i => ↑(θ i)) = kuramotoField N omega K θ) ∧
          ContDiff ℝ ∞ (fun θ : Fin N → ℝ => F (fun i => ↑(θ i)))

end WantedExt.Dynamics.FiniteKuramotoModel
