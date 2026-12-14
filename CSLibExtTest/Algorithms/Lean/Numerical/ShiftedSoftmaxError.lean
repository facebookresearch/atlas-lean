/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
import CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmaxError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmaxError`

Covers `Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax.exists_relative_error_le` with a positive
nonzero 2-dimensional test on $x = (0, 1)$ (spread $\Delta = 1$, leading coefficient $6$), plus a
genuine negative boundary test showing that dropping `e.Bounded u` allows relative error $1$ even
when the first-order bound $(2 + 2 + 0) u = 4/10 < 1$.
-/

namespace CSLibExtTest.Algorithms.Lean.Numerical.ShiftedSoftmaxError

open Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax

/-- Positive nonzero test: on $x = (0, 1)$ with maximizing index $k = 1$, spread $\Delta = 1$,
and nonzero division error $e_{\mathrm{div}} \equiv u$ (all other errors zero),
`exists_relative_error_le` yields $C \ge 0$ and $u_0 > 0$ such that at $u = \min(u_0, 1/10)$ the
relative infinity-norm error is bounded by $6 u + C u^2$. -/
example :
    let x : Fin 2 → ℝ := ![0, 1]
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      let u := min u₀ (1 / 10)
      let e : Errors 2 :=
        { subtract := 0, exp := 0, addWeight := 0, addOne := 0, divide := fun _ => u }
      ‖Cslib.MachineLearning.softmax x - eval x 1 e‖ /
          ‖Cslib.MachineLearning.softmax x‖ ≤ 6 * u + C * u ^ 2 := by
  intro x
  obtain ⟨C, u₀, hC, hu₀, hbound⟩ := exists_relative_error_le x
  refine ⟨C, u₀, hC, hu₀, ?_⟩
  intro u e
  have hu0 : 0 < u := lt_min hu₀ (by norm_num)
  have hu_le : u ≤ u₀ := min_le_left _ _
  have hk : ∀ i : Fin 2, x i ≤ x 1 := fun i => by fin_cases i <;> simp [x]
  have he : e.Bounded u := by
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      simp [e, abs_of_pos hu0, hu0.le]
  have h := hbound u hu0 hu_le 1 hk e he
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = 0 := by
    refine le_antisymm (Finset.inf'_le x (Finset.mem_univ (0 : Fin 2))) ?_
    exact Finset.le_inf' _ _ fun i _ => by fin_cases i <;> simp [x]
  have hx1 : x 1 = 1 := by simp [x]
  rw [hx1, hinf] at h
  norm_num at h ⊢
  exact h

/-- Genuine negative boundary test: dropping only `e.Bounded u` on $x = (0, 0)$ ($k = 0$,
$\Delta = 0$, $u = 1/10$) by taking $e_{\mathrm{div}} \equiv 1$ (all other errors zero) gives
$\operatorname{eval}(x, 0, e) = 2 \operatorname{softmax}(x)$, so the relative error is $1$,
strictly exceeding the first-order term $((2 : \mathbb{N}) + 2 + 2 \cdot 0) u = 4/10$. -/
example :
    let x : Fin 2 → ℝ := ![0, 0]
    let e : Errors 2 :=
      { subtract := 0, exp := 0, addWeight := 0, addOne := 0, divide := fun _ => 1 }
    ((2 : ℕ) + 2 + 2 * (x 0 - Finset.univ.inf' Finset.univ_nonempty x)) * (1 / 10 : ℝ) <
      ‖Cslib.MachineLearning.softmax x - eval x 0 e‖ /
        ‖Cslib.MachineLearning.softmax x‖ := by
  intro x e
  have hsoft : ∀ i : Fin 2, Cslib.MachineLearning.softmax x i = 1 / 2 := fun i => by
    unfold Cslib.MachineLearning.softmax Real.softmax
    fin_cases i <;> simp [x, Fin.sum_univ_two] <;> norm_num
  have heval : ∀ i : Fin 2, eval x 0 e i = 1 := fun i => by
    rw [eval_apply]
    have hs : roundedSum 0 (roundedWeight x 0 e) e.addWeight = 1 := by
      simp [roundedSum, roundedWeight, e, List.finRange_succ, x]
    rw [hs]
    fin_cases i <;> simp [roundedWeight, e, x]
  have hdiff : ‖Cslib.MachineLearning.softmax x - eval x 0 e‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Pi.sub_apply, hsoft i, heval i, Real.norm_eq_abs]
      norm_num
    · have h0 := norm_le_pi_norm (Cslib.MachineLearning.softmax x - eval x 0 e) 0
      rw [Pi.sub_apply, hsoft 0, heval 0, Real.norm_eq_abs] at h0
      norm_num at h0
      exact h0
  have hnorm : ‖Cslib.MachineLearning.softmax x‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [hsoft i, Real.norm_eq_abs]
      norm_num
    · have h0 := norm_le_pi_norm (Cslib.MachineLearning.softmax x) 0
      rw [hsoft 0, Real.norm_eq_abs] at h0
      norm_num at h0
      exact h0
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = 0 := by
    refine le_antisymm (Finset.inf'_le x (Finset.mem_univ (0 : Fin 2))) ?_
    exact Finset.le_inf' _ _ fun i _ => by fin_cases i <;> simp [x]
  rw [hdiff, hnorm, hinf]
  simp [x]
  norm_num

end CSLibExtTest.Algorithms.Lean.Numerical.ShiftedSoftmaxError
