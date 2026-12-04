/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.InterdependentSecurity

/-! Tests for the independent-transmission interdependent security game. -/

namespace MathlibExtTest.GameTheory.InterdependentSecurity

open MathlibExt.GameTheory

noncomputable section

private def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
private def quarter : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩
private def certain : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩

private def solo := interdependentSecurityGame (ι := Fin 1)
  (fun _ => 1) (fun _ => 10) (fun _ => half) (fun _ _ => certain)

private theorem solo_peers : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide

-- The diagonal of `q` is one but there are no peers. Only direct risk costs 10/2.
private theorem solo_unprotected : solo.cost 0 (fun _ => false) = 5 := by
  rw [solo, cost_interdependentSecurityGame, solo_peers]
  norm_num [half]

-- Investing eliminates the direct risk, leaving just the cost of one.
private theorem solo_protected : solo.cost 0 (fun _ => true) = 1 := by
  rw [solo, cost_interdependentSecurityGame, solo_peers]
  norm_num

-- At the endpoint `p = 1`, the single noninvesting player pays the full loss.
example : (interdependentSecurityGame (ι := Fin 1) (fun _ => 1) (fun _ => 10)
    (fun _ => certain) (fun _ _ => certain)).cost 0 (fun _ => false) = 10 := by
  rw [cost_interdependentSecurityGame, solo_peers]
  norm_num [certain]

private def two := interdependentSecurityGame (ι := Fin 2)
  (fun _ => 1) (fun _ => 10) (fun _ => half)
  (fun j i => if j = 1 ∧ i = 0 then quarter else certain)

private theorem two_peers : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide

-- With neither protected, the loss probability is 1/2 + (1/2)(1/4) = 5/8,
-- not 3/4 (which would count overlapping disasters twice).
example : two.cost 0 (fun _ => false) = 25 / 4 := by
  rw [two, cost_interdependentSecurityGame, two_peers]
  norm_num [half, quarter]

-- Investing at the recipient leaves incoming risk unchanged: 1 + 10/4.
example : two.cost 0 (fun i => i == 0) = 7 / 2 := by
  rw [two, cost_interdependentSecurityGame, two_peers]
  norm_num [quarter, show (1 : Fin 2) ≠ 0 by decide]

-- Investing at the source removes incoming risk; the recipient still faces direct risk.
example : two.cost 0 (fun i => i == 1) = 5 := by
  rw [two, cost_interdependentSecurityGame, two_peers]
  norm_num [half, show (0 : Fin 2) ≠ 1 by decide]

private theorem three_peers : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide

-- With two unprotected peers, even the protected recipient incurs loss with
-- probability 1/4 + (3/4)(1/2) = 5/8. The cost is 1 + 10(5/8).
example : (interdependentSecurityGame (ι := Fin 3) (fun _ => 1) (fun _ => 10)
    (fun _ => half) (fun j _ => if j = 1 then quarter else half)).cost
    0 (fun i => i == 0) = 29 / 4 := by
  rw [cost_interdependentSecurityGame, three_peers, Finset.prod_insert, Finset.prod_singleton]
  · norm_num [half, quarter, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  · decide

-- A client can use the same game with the existing finite cost-form Nash API.
example : IsPureNash solo.cost (fun _ => true) := by
  apply (StrategicGame.isNash_iff_isPureNash_cost solo _).mp
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hup : Function.update (fun _ : Fin 1 => true) 0 t = fun _ => t := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [Function.update_self]
  rw [hup, ← neg_le_neg_iff, ← StrategicGame.cost_eq, ← StrategicGame.cost_eq]
  cases t
  · rw [solo_unprotected, solo_protected]
    norm_num
  · exact le_rfl

end

end MathlibExtTest.GameTheory.InterdependentSecurity
