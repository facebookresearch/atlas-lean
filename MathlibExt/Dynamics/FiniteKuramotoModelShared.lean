/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The finite-`N` Kuramoto vector field

The all-to-all Kuramoto vector field `kuramotoField`, shared by the statements on smoothness,
synchronization and the two-oscillator phase difference of the finite Kuramoto model. It was moved
unchanged out of `WantedExt/Dynamics/FiniteKuramotoModelWanted.lean`, so that proved libraries can
use it.
-/

@[expose] public section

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

end WantedExt.Dynamics.FiniteKuramotoModel
