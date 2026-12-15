/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Nonexplosion
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Generator

/-!
# Log-count increments of the birth–death–mutation model

Draft. Each event changes one count by `±1`, so from a count `n i ≥ 2` the logarithm moves by at
most `2 / n i`; the generator of `log (n i)` splits into the births, deaths and incoming
mutations at `i`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

namespace LogCount

variable {m : ℕ+}

/-- The vertex an event changes. -/
def tgt : Event m → Fin (m : ℕ)
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr ij) => ij.2

theorem successor_apply_of_ne (e : Event m) (n : Population m) {i : Fin (m : ℕ)}
    (hi : i ≠ tgt e) : successor m e n i = n i := by
  rcases e with j | j | ij <;> simp only [successor, tgt] at hi ⊢ <;>
    exact Function.update_of_ne hi _ _

theorem successor_apply_tgt (e : Event m) (n : Population m) :
    successor m e n (tgt e) = n (tgt e) + 1 ∨ successor m e n (tgt e) = n (tgt e) - 1 := by
  rcases e with j | j | ij <;> simp [successor, tgt]

theorem abs_log_succ_sub_le {k : ℕ} (hk : 2 ≤ k) :
    |Real.log ((k + 1 : ℕ) : ℝ) - Real.log k| ≤ 2 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (((k + 1 : ℕ) : ℝ) / k) :=
    (Real.log_div (by positivity) hk0.ne').symm
  have hge : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) / k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; push_cast; linarith)
  rw [h1, abs_of_nonneg hge]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hk0.ne']
  push_cast
  rw [add_sub_cancel_left]
  exact div_le_div_of_nonneg_right (by norm_num) hk0.le

theorem abs_log_pred_sub_le {k : ℕ} (hk : 2 ≤ k) :
    |Real.log ((k - 1 : ℕ) : ℝ) - Real.log k| ≤ 2 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h1 : Real.log ((k - 1 : ℕ) : ℝ) - Real.log k = -Real.log (k / ((k - 1 : ℕ) : ℝ)) := by
    rw [Real.log_div hk0.ne' hk1.ne']; ring
  have hge : 0 ≤ Real.log (k / ((k - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk1, hcast]; linarith)
  rw [h1, abs_neg, abs_of_nonneg hge]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hk1.ne', hcast, sub_sub_cancel, div_le_div_iff₀ (by rw [← hcast]; exact hk1)
    hk0]
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Log increments.** From a population whose `i`-th count is at least `2`, every event moves
`log (n i)` by at most `2 / n i`. -/
theorem abs_log_successor_sub_le (e : Event m) {n : Population m} {i : Fin (m : ℕ)}
    (hn : 2 ≤ n i) :
    |Real.log (successor m e n i) - Real.log (n i)| ≤ 2 / n i := by
  by_cases hi : i = tgt e
  · subst hi
    rcases successor_apply_tgt e n with h | h <;> rw [h]
    · exact abs_log_succ_sub_le hn
    · exact abs_log_pred_sub_le hn
  · rw [successor_apply_of_ne e n hi, sub_self, abs_zero]
    positivity

end LogCount

end WantedExt.Biology.HamiltonJacobiLimitWanted
