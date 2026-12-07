/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialPostedPriceComparison

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
open MathlibExt.GameTheory.MechanismDesign SingleItemPricing

/-- A cyclic order and a bid exactly at the common price yield the same revenue as the
inclusive-threshold rule in the welfare model. -/
example : (∑ i, (sequentialPostedPrice (finRotate 3) (fun _ => 4)).pay ![1, 4, 2] i) =
    SequentialPostedPrice.revenue 4 (Set.Ici 4) ![1, 4, 2] :=
  sum_pay_const_eq_threshold_revenue (finRotate 3) 4 ![1, 4, 2]

example : SequentialPostedPrice.revenue 4 (Set.Ici 4) (![1, 4, 2] : Fin 3 → ℝ) = 4 := by
  classical
  rw [SequentialPostedPrice.revenue_eq, ite_eq_left ⟨1, by norm_num [Set.mem_Ici]⟩]

/-- Strict acceptance (`A = (4, ∞)`) at the same bids sells nothing: the comparison needs the
inclusive tie rule. -/
example : SequentialPostedPrice.revenue 4 (Set.Ioi 4) (![1, 4, 2] : Fin 3 → ℝ) = 0 := by
  classical
  rw [SequentialPostedPrice.revenue_eq]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    fin_cases i <;> norm_num [Set.mem_Ioi] at hi
  · rfl

/-- The first acceptor at a common price depends on the order: bids `(4, 4)` at price `4`. -/
example : IsFirstAcceptor (1 : Equiv.Perm (Fin 2)) (fun _ => 4) ![4, 4] 0 ∧
    IsFirstAcceptor (Equiv.swap 0 1) (fun _ => 4) ![4, 4] 1 := by
  refine ⟨(isFirstAcceptor_const_iff_accepts _ _ _ _).2 ⟨?_, fun j hj => ?_⟩,
    (isFirstAcceptor_const_iff_accepts _ _ _ _).2 ⟨?_, fun j hj => ?_⟩⟩
  all_goals
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
    have h2 : (Equiv.swap (0 : Fin 2) 1).symm 1 = 0 := by simp [Equiv.symm_swap]
    simp_all

#print axioms SingleItemPricing.isFirstAcceptor_const_iff_accepts
#print axioms SingleItemPricing.sum_pay_const_eq_threshold_revenue
