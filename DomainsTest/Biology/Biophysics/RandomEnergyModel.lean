/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.RandomEnergyModel

/-!
# Tests for the random energy model of heteropolymer folding

The density of states is nonnegative, the entropy at the mean energy is `kB N log γ`, and with
zero spread the entropy window's lower edge is the mean energy.
-/

namespace Domains.Biology.Biophysics.RandomEnergyModel

open MeasureTheory ProbabilityTheory

/-- The expected density of states is nonnegative. -/
example (M : ℕ) (E₀ ΔE E : ℝ) : 0 ≤ densityOfStates M E₀ ΔE E :=
  mul_nonneg (Nat.cast_nonneg _) (gaussianPDFReal_nonneg _ _ _)

/-- At the mean energy the leading-order entropy is `kB N log γ`. -/
example (N : ℕ) (γ E₀ ΔE kB : ℝ) :
    microcanonicalEntropy N γ E₀ ΔE kB E₀ = kB * ((N : ℝ) * Real.log γ) := by
  simp [microcanonicalEntropy]

/-- With zero spread the lower edge of the entropy window is the mean energy. -/
example (N : ℕ) (γ E₀ : ℝ) : lowerSupportEdge N γ E₀ 0 = E₀ := by
  simp [lowerSupportEdge]

end Domains.Biology.Biophysics.RandomEnergyModel
