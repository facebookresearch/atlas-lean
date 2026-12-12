/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.BridgeTorchThreeUpperBound
import MathlibExt.Combinatorics.BridgeTorchThreeLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The bridge and torch closed form for capacity three

An optimal schedule attains the lower bound rounded up to an integer, which is the
closed form already realized by the upper bound.
-/

set_option autoImplicit false

namespace MetaMathlibExt.BridgeTorchGeneralizations

private theorem bridgeScheduleFrom_mono_capacity {c d : ℕ} {P L : Finset ℕ} {side : Bool}
    {σ : List (Finset ℕ)} (hcd : c ≤ d) (hσ : bridgeScheduleFrom c P L side σ = true) :
    bridgeScheduleFrom d P L side σ = true := by
  induction σ generalizing L side with
  | nil => exact hσ
  | cons A σ ih =>
    cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ ⊢ <;>
      exact ⟨⟨hσ.1.1, hσ.1.2.1.trans hcd, hσ.1.2.2⟩, ih hσ.2⟩

private theorem exists_two_schedule (n : ℕ) (hn : 7 ≤ n) : ∃ σ, IsBridgeSchedule 2 n σ := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hsign : -1 ≤ (-1 : ℝ) ^ n := (abs_le.mp (by simp [abs_pow])).1
  have htwo := bridgeTime_two_closed_form n (by omega)
  have hne : {t | ∃ σ, IsBridgeSchedule 2 n σ ∧ scheduleCost σ = t}.Nonempty := by
    by_contra h
    have hzero : bridgeTime 2 n = 0 := by
      simp [bridgeTime, Set.not_nonempty_iff_eq_empty.mp h]
    rw [hzero, Nat.cast_zero] at htwo
    linarith only [htwo, hn', hsign, sq_nonneg (n : ℝ)]
  obtain ⟨_, σ, hσ, _⟩ := hne
  exact ⟨σ, hσ⟩

/-- **Closed form for capacity three.** Let $T_3(n)$ be the optimal crossing time of $n$ people
with crossing times $1, \dots, n$ on a bridge of capacity $3$ with one torch. For every
$n \ge 7$,
$$T_3(n) = \frac{n^2}{6} + 2n - \frac{181}{36} + \frac{(-1)^n}{4} - \frac{2}{9}\cos(2n\pi/3).$$

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Theorem 20 (`jis-2026-26.5.6-thm-20`). -/
public theorem bridgeTime_three_closed_form (n : ℕ) (hn : 7 ≤ n) :
    (bridgeTime 3 n : ℝ) = (n : ℝ) ^ 2 / 6 + 2 * n - 181 / 36 + (-1 : ℝ) ^ n / 4 -
      2 / 9 * Real.cos (2 * n * Real.pi / 3) := by
  obtain ⟨τ, hτ⟩ := exists_two_schedule n hn
  have hτ' : IsBridgeSchedule 3 n τ := bridgeScheduleFrom_mono_capacity (by decide) hτ
  obtain ⟨σ, hσ, hcost⟩ := Nat.sInf_mem
    (s := {t | ∃ σ, IsBridgeSchedule 3 n σ ∧ scheduleCost σ = t}) ⟨_, τ, hτ', rfl⟩
  change scheduleCost σ = bridgeTime 3 n at hcost
  have hlower := scheduleCost_three_lower_bound n hn σ hσ
  rw [hcost] at hlower
  have hupper := bridgeTime_three_le_closed_form n hn
  obtain ⟨⟨z, hz⟩, _, hgap⟩ := closedForm_U_integral_and_near_V n hn
  rw [hz] at hupper hgap ⊢
  -- No integer lies strictly between `z - 1` and `z`.
  have hstep : ((z - 1 : ℤ) : ℝ) < (bridgeTime 3 n : ℝ) := by
    push_cast
    linarith only [hlower, hgap]
  have hstep' : z - 1 < (bridgeTime 3 n : ℤ) := by exact_mod_cast hstep
  have hle : z ≤ (bridgeTime 3 n : ℤ) := by omega
  exact le_antisymm hupper (by exact_mod_cast hle)

end MetaMathlibExt.BridgeTorchGeneralizations
