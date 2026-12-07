/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Magnetic energy of two coupled circuits bounds their mutual inductance -/

namespace WantedExt.Physics

open Real

/-- Let `L₁ L₂ M : ℝ` and `U I₁ I₂ = (1 / 2) * L₁ * I₁ ^ 2 + (1 / 2) * L₂ * I₂ ^ 2 + M * I₁ * I₂`,
the energy of two coupled circuits with self-inductances `L₁, L₂`, mutual inductance `M` and
currents `I₁, I₂`. Then:

1. `U I₁ I₂ > 0` for all `(I₁, I₂) ≠ (0, 0)` if and only if `L₁ > 0` and `L₁ * L₂ > M ^ 2`, and then
   also `L₂ > 0`;
2. for `L₁ ≠ 0`,
   `U I₁ I₂ = (1 / 2) * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + (1 / 2) * (L₂ - M ^ 2 / L₁) * I₂ ^ 2`;
3. in the case of item 1, `|M| < √(L₁ * L₂)`, and `M = k * √(L₁ * L₂)` with `-1 < k < 1`;
4. `U I₁ I₂ ≥ 0` for all currents if and only if `L₁ ≥ 0`, `L₂ ≥ 0` and `L₁ * L₂ ≥ M ^ 2`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-6, Eq. (17.30), and Section 17-8, Eqs. (17.37)–(17.43) and
(17.48). -/
public theorem_wanted coupledInductors_energy (L₁ L₂ M : ℝ) :
    let U : ℝ → ℝ → ℝ := fun I₁ I₂ => 1 / 2 * L₁ * I₁ ^ 2 + 1 / 2 * L₂ * I₂ ^ 2 + M * I₁ * I₂
    ((∀ I₁ I₂ : ℝ, (I₁, I₂) ≠ (0, 0) → 0 < U I₁ I₂) ↔ 0 < L₁ ∧ M ^ 2 < L₁ * L₂) ∧
    (0 < L₁ ∧ M ^ 2 < L₁ * L₂ → 0 < L₂) ∧
    (L₁ ≠ 0 → ∀ I₁ I₂ : ℝ,
      U I₁ I₂ = 1 / 2 * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + 1 / 2 * (L₂ - M ^ 2 / L₁) * I₂ ^ 2) ∧
    (0 < L₁ ∧ M ^ 2 < L₁ * L₂ →
      |M| < √(L₁ * L₂) ∧ ∃ k : ℝ, -1 < k ∧ k < 1 ∧ M = k * √(L₁ * L₂)) ∧
    ((∀ I₁ I₂ : ℝ, 0 ≤ U I₁ I₂) ↔ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ M ^ 2 ≤ L₁ * L₂)

end WantedExt.Physics
