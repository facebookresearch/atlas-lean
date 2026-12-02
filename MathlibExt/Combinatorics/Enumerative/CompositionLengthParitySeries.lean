/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The roots-of-unity partial fraction identity and both identities of Lemma 9 are proved in
`MathlibExt.Combinatorics.Enumerative.CompositionsOddParts`, which this module re-exports.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
import all MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Composition generating functions by parity of the number of parts -/

namespace MetaMathlibExt

private theorem bowman_half_pair {t a b : PowerSeries ℚ} (h : a + b = t + t) :
    t = (1 / 2 : ℚ) • a + (1 / 2 : ℚ) • b := by
  rw [← smul_add, h, ← two_smul ℚ, smul_smul]
  norm_num

private theorem bowman_factor_pair (J U V W : PowerSeries ℚ)
    (hU : (1 - J) * U = 1) (hV : (1 + J) * V = 1)
    (hW : (1 - J ^ 2) * W = 1) :
    U = (1 + J) * W ∧ V = (1 - J) * W := by
  constructor
  · calc
      U = U * ((1 - J ^ 2) * W) := by rw [hW, mul_one]
      _ = ((1 - J) * U) * ((1 + J) * W) := by ring
      _ = _ := by rw [hU, one_mul]
  · calc
      V = V * ((1 - J ^ 2) * W) := by rw [hW, mul_one]
      _ = ((1 + J) * V) * ((1 - J) * W) := by ring
      _ = _ := by rw [hV, one_mul]

private theorem bowman_ordinary_residue (μ : ℕ → ℕ) {m r : ℕ} (hr : r < m) :
    PowerSeries.mk (fun n => (compositionCountMod μ m r n : ℚ)) =
      partSeries μ ^ r * (1 - partSeries μ ^ m)⁻¹ := by
  rw [← linearSeries_eq μ hr]
  ext n : 1
  simp only [linearSeries, PowerSeries.coeff_mk, linearWeight_eq_sum_powers,
    coeff_power_partSeries, compositionCountMod, Nat.mod_eq_of_lt hr,
    Nat.cast_sum, Nat.cast_prod]

private theorem bowman_inv_right (P : PowerSeries ℚ) (h : P.constantCoeff = 1) :
    P * P⁻¹ = 1 := by
  have hn : P.constantCoeff ≠ 0 := by rw [h]; norm_num
  rw [mul_comm]
  exact PowerSeries.inv_mul_cancel P hn

/-- Corollary 6 (linear and circular parts): for `A ⊆ ℕ` and `q ∈ {0, 1}`,
`f^A_{2,q} = f^A/2 + (1/2)(-1)^q/(1 + j^A)` and
`g^A_{2,q} = g^A/2 + (1/2)(-1)^{q+1} x (d/dx j^A)/(1 + j^A)`, with `f^A = 1/(1 - j^A)` and
`g^A = x (d/dx j^A)/(1 - j^A)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Corollary 6 (`jis-2024-24.3.6-cor-6`). -/
public theorem compositionCountMod_two_generatingFunctions (A : Set ℕ)
    [DecidablePred (· ∈ A)] {q : ℕ} (hq : q < 2) :
    PowerSeries.mk (fun n => (compositionCountMod (setMultiplicity A) 2 q n : ℚ))
        = (1 / 2 : ℚ) • (1 - partSeries (setMultiplicity A))⁻¹
          + (1 / 2 : ℚ) • ((-1) ^ q * (1 + partSeries (setMultiplicity A))⁻¹) ∧
      PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 2 q n : ℚ))
        = (1 / 2 : ℚ) • (PowerSeries.X * PowerSeries.derivative (R := ℚ)
            (partSeries (setMultiplicity A))
              * (1 - partSeries (setMultiplicity A))⁻¹)
          + (1 / 2 : ℚ) • ((-1) ^ (q + 1) * PowerSeries.X
              * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A))
              * (1 + partSeries (setMultiplicity A))⁻¹) := by
  let J := partSeries (setMultiplicity A)
  have hJ : J.constantCoeff = 0 := constantCoeff_partSeries _
  have hU := bowman_inv_right (1 - J) (by simp [hJ])
  have hV := bowman_inv_right (1 + J) (by simp [hJ])
  have hW := bowman_inv_right (1 - J ^ 2) (by simp [hJ])
  obtain ⟨h₁, h₂⟩ := bowman_factor_pair J _ _ _ hU hV hW
  constructor
  · rw [bowman_ordinary_residue _ hq, h₁, h₂]
    apply bowman_half_pair
    interval_cases q <;> dsimp only [J] <;> norm_num <;> ring
  · rw [circularCompositionCountMod_generatingFunction A hq, h₁, h₂]
    apply bowman_half_pair
    interval_cases q <;> dsimp only [J] <;> norm_num <;> ring

end MetaMathlibExt
