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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Oscillation probability in a symmetric two-state decay model -/

open Matrix Complex

namespace WantedExt.Physics

/-- Let `hbar > 0` (Planck's constant over `2 * π`) and `M, Δ : ℂ`, and let
`H = !![M, Δ; Δ, M]` be the non-Hermitian effective Hamiltonian with equal diagonal entries and
equal off-diagonal entries. Its eigenvalues `M + Δ` and `M - Δ` are written
`Ep - (i / 2) * hbar * Gp` and `Em - (i / 2) * hbar * Gm`, with `Ep, Em, Gp, Gm` real (the
page's `E₊, E₋, Γ₊, Γ₋`). Let `c : ℝ → Fin 2 → ℂ` be the solution of
`i * hbar * c' t = H *ᵥ c t` with `c 0 = e₁`, that is `![1, 0]`. Then for every `t : ℝ`,
the squared amplitudes `‖c t 0‖ ^ 2 = (1 / 4) * (exp (-Gp * t) + exp (-Gm * t) +
2 * exp (-(Gp + Gm) * t / 2) * cos ((Ep - Em) * t / hbar))`, and `‖c t 1‖ ^ 2` is the same
expression with the sign of the interference term reversed.

The statement is an identity between squared amplitudes, for all real `t` and all real
`Gp, Gm`; it needs no sign condition. Reading these as probabilities needs `Gp, Gm ≥ 0` and
`t ≥ 0`, and even then the two weights sum to the survival weight, not necessarily to one.
In the neutral-kaon reading the base states
carry opposite strangeness and `Gp, Gm ≥ 0` are the decay rates of the eigenstates
`(e₁ ± e₂) / √2`; the equal diagonal and symmetric off-diagonal entries are assumptions of this
model, which ignores the small violation of the combined charge-conjugation and parity symmetry.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Section 11-5. -/
public theorem_wanted symmetricTwoState_decay_amplitudes {hbar : ℝ} (hh : 0 < hbar) {M Δ : ℂ}
    {Ep Em Gp Gm : ℝ} (hPlus : M + Δ = ↑Ep - I / 2 * ↑hbar * ↑Gp)
    (hMinus : M - Δ = ↑Em - I / 2 * ↑hbar * ↑Gm) (c : ℝ → Fin 2 → ℂ)
    (hc : ∀ t : ℝ, HasDerivAt c (-(I / ↑hbar) • (!![M, Δ; Δ, M] *ᵥ c t)) t) (h0 : c 0 = ![1, 0]) :
    ∀ t : ℝ,
      ‖c t 0‖ ^ 2 = 1 / 4 * (Real.exp (-Gp * t) + Real.exp (-Gm * t) +
        2 * Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar)) ∧
      ‖c t 1‖ ^ 2 = 1 / 4 * (Real.exp (-Gp * t) + Real.exp (-Gm * t) -
        2 * Real.exp (-(Gp + Gm) * t / 2) * Real.cos ((Ep - Em) * t / hbar))

end WantedExt.Physics
