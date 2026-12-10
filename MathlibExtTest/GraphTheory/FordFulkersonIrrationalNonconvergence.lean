/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.FordFulkersonIrrationalNonconvergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Irrational Ford–Fulkerson nonconvergence tests

Combines the nonconvergent run with the finite max-flow min-cut theorem to obtain an
attained maximum strictly above its limiting value. A four-vertex example checks forward
augmentation and backward cancellation in the same bottleneck step.

## References

* L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962,
  Ch. I, §5–8, `https://doi.org/10.1515/9781400875184`.
* U. Zwick, "The smallest networks on which the Ford–Fulkerson maximum flow procedure may fail
  to terminate", *Theoretical Computer Science* 148(1) (1995), 165–170,
  `https://doi.org/10.1016/0304-3975(95)00022-O`.
-/

namespace MathlibExtTest.GraphTheory.FordFulkersonIrrationalNonconvergence

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
open MathlibExt.GraphTheory.FordFulkersonIrrationalNonconvergenceWanted

example :
    ∃ (n : ℕ) (cap : Fin n → Fin n → ℝ) (s t : Fin n)
      (f : ℕ → Fin n → Fin n → ℝ) (fmax : Fin n → Fin n → ℝ) (L : ℝ),
      s ≠ t ∧ (∃ u v, Irrational (cap u v)) ∧
      f 0 = (fun _ _ => 0) ∧
      (∀ k, IsFeasibleFlow cap s t (f k)) ∧
      (∀ k, IsFFStep cap s t (f k) (f (k + 1))) ∧
      IsFeasibleFlow cap s t fmax ∧
      (∀ f', IsFeasibleFlow cap s t f' → flowValue s f' ≤ flowValue s fmax) ∧
      Filter.Tendsto (fun k => flowValue s (f k)) Filter.atTop (nhds L) ∧
      L < flowValue s fmax := by
  obtain ⟨n, cap, s, t, hst, hcap, hirr, f, L, hzero, hf, hstep, hlim, hsub⟩ :=
    ford_fulkerson_irrational_nonconvergence
  obtain ⟨fmax, hmax, hbest, _⟩ := max_flow_min_cut cap hcap s t hst
  exact ⟨n, cap, s, t, f, fmax, L, hst, hirr, hzero, hf, hstep, hmax, hbest, hlim,
    hsub fmax hmax hbest⟩

private def cap (u v : Fin 4) : ℝ :=
  match u.val, v.val with
  | 1, 2 => 2
  | 0, 1 | 2, 3 | 0, 2 | 1, 3 => 3
  | _, _ => 0

private def before (u v : Fin 4) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 2 else 0

private def after (u v : Fin 4) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)
    then 2 else 0

private def walk (i : ℕ) : Fin 4 :=
  match i with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3

example : IsFFStep cap 0 3 before after ∧ flowValue (0 : Fin 4) after = 4 := by
  constructor
  · refine ⟨3, walk, 2, ⟨rfl, rfl, ?_, ?_⟩, by norm_num, ?_,
      ⟨1, by norm_num, by norm_num [resGap, walk, cap, before]⟩, ?_⟩
    · intro i hi
      interval_cases i <;> norm_num [walk, cap, before]
    · intro i j hi hj h
      interval_cases i <;> interval_cases j <;> norm_num [walk] at h <;> omega
    · intro i hi
      interval_cases i <;> norm_num [resGap, walk, cap, before]
    · have hex (P : ℕ → Prop) : (∃ i, i < 3 ∧ P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
        constructor
        · rintro ⟨i, hi, h⟩
          interval_cases i <;> tauto
        · rintro (h | h | h)
          all_goals exact ⟨_, by omega, h⟩
      funext u v
      simp only [augmentFlow, hex]
      norm_num [walk, cap, before]
      fin_cases u <;> fin_cases v <;> norm_num [after]
  · norm_num [flowValue, after, Fin.sum_univ_succ]

end MathlibExtTest.GraphTheory.FordFulkersonIrrationalNonconvergence
