/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MemoryNAdaptiveDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the adaptive dynamics of memory-n strategies

* With one round of memory (`n = 0`) the outcome chain is the memory-one chain `markovMatrix`,
  read on the single outcome of each history.
* The histories `(C s; D s)` and `(D s; C s)` for `s = (C, D)`, and the co-player's view
  exchanging them.
* Uniformly random play, `p = q = 1/2`, makes every history equally likely; its stationary
  distribution is uniform and the long-run payoff is the mean stage payoff.
-/

namespace DomainsTest.Biology.Ecology.MemoryNAdaptiveDynamics

open Matrix WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics

/- With one round of memory the chain is `markovMatrix` on the outcome of each history. -/
example (p q : History 0 → ℝ) (h h' : History 0) :
    transition p q h h' = markovMatrix (fun o => p fun _ => o) (fun o => q fun _ => o) (h 0)
      (h' 0) := by
  have hh : h = fun _ => h 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have hh' : h' = fun _ => h' 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hh, hh']
  have hinit : Fin.init (fun _ : Fin 1 => h' 0) = Fin.tail fun _ : Fin 1 => h 0 :=
    funext fun i => i.elim0
  simp only [transition, Matrix.of_apply]
  rw [ite_eq_left hinit]
  generalize h 0 = o
  generalize h' 0 = o'
  fin_cases o <;> fin_cases o' <;> rfl

/- The histories `(C C D; D C D)` and `(D C D; C C D)` of three rounds. -/
example : historyCD ![true, false] = ![1, 0, 3] ∧ historyDC ![true, false] = ![2, 0, 3] := by
  constructor <;> decide

example : swapOutcomes (historyCD ![true, false]) = historyDC ![true, false] := by
  decide

/- Uniformly random play: the uniform vector is stationary, so it is the stationary distribution,
and the long-run payoff is the mean stage payoff. -/
example (R S T P : ℝ) (n : ℕ) :
    longRunPayoff R S T P (fun _ : History n => 1 / 2) (fun _ => 1 / 2) = (R + S + T + P) / 4 := by
  have hint : IsInterior (fun _ : History n => (1 / 2 : ℝ)) := fun _ => by norm_num
  set N : ℝ := 4 ^ (n + 1) with hN
  have hcard : (Fintype.card (History n) : ℝ) = N := by simp [N, History]
  have hN0 : N ≠ 0 := by positivity
  have hM : ∀ h h' : History n, transition (fun _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) h h' =
      if Fin.init h' = Fin.tail h then 1 / 4 else 0 := by
    intro h h'
    simp only [transition, of_apply]
    split
    · unfold ownFactor coFactor
      split_ifs <;> norm_num
    · rfl
  have hcol : ∀ h' : History n,
      ∑ h : History n, (if Fin.init h' = Fin.tail h then (1 / 4 : ℝ) else 0) = 1 := by
    intro h'
    rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp]
    simp [Fin.consEquiv, Fintype.sum_prod_type]
  have hstat : (fun _ : History n => 1 / N) ᵥ* transition (fun _ => 1 / 2) (fun _ => 1 / 2) =
      fun _ => 1 / N := by
    funext h'
    simp only [vecMul, dotProduct, hM]
    rw [← Finset.mul_sum, hcol, mul_one]
  have hsum : ∑ _h : History n, (1 / N) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  rw [longRunPayoff, ← eq_stationaryVector hint hint hsum hstat]
  simp only [dotProduct, lastPayoff]
  rw [← Finset.mul_sum, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, payoffX, N]
  field_simp
  ring

end DomainsTest.Biology.Ecology.MemoryNAdaptiveDynamics
