/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.PrescribedRootPerturbations
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polynomial tails and sharp perturbations at real and nonreal sites -/

open Polynomial Complex Filter Finset

namespace PrescribedRootPerturbationsTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.5, Exercise 3.5.6(a,b), p. 148, https://www.jirka.org/ra/.
-- Both parity cases share the positive tail. On the other tail evaluate the reflected polynomial.
example (p : ℝ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    Tendsto p.eval atTop atTop ∧ (Even p.natDegree → Tendsto p.eval atBot atTop) ∧
    (Odd p.natDegree → Tendsto p.eval atBot atBot) := by
  have hd' := natDegree_pos_iff_degree_pos.mp hd
  have hc : (p.comp (-X)).leadingCoeff = (-1 : ℝ)^p.natDegree := by
    simp [leadingCoeff_comp (q := (-X : ℝ[X])) (by simp), hp.leadingCoeff]
  have hdeg : 0 < (p.comp (-X)).degree := by simpa using hd'
  refine ⟨tendsto_atTop_of_leadingCoeff_nonneg hd' (by simp [hp.leadingCoeff]), ?_, ?_⟩
  · intro he; apply tendsto_comp_neg_atTop_iff.mp
    have H := tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [hc, he.neg_one_pow]; norm_num)
    simpa [eval_comp] using H
  · intro ho; apply tendsto_comp_neg_atTop_iff.mp
    have H := tendsto_atBot_of_leadingCoeff_nonpos hdeg (by rw [hc, ho.neg_one_pow]; norm_num)
    simpa [eval_comp] using H

private noncomputable def p : ℂ[X] := X ^ 2 + C 3
private def w : Fin 2 → ℝ := ![1, 3]
private lemma hw (i : Fin 2) : 0 ≤ w i := by fin_cases i <;> norm_num [w]
private lemma evalI : p.eval I = 2 := by simp [p, I_sq]; norm_num
private lemma cap : (∑ i : Fin 2, w i * ‖I‖ ^ i.val) = 4 := by norm_num [Fin.sum_univ_succ, w]

-- For z=i the constant term moves by 1/2 and the linear term by 3/2, in different directions.
example (e : Fin 2 → ℂ) : ((∀ i, ‖e i‖ ≤ (1/2) * w i) ∧ (p.perturbLow e).IsRoot I) ↔
    e 0 = -1/2 ∧ e 1 = (3/2) * I := by
  have H := p.optimal_perturbLow_root_iff I_ne_zero hw (show 0 < _ by rw [cap]; norm_num) e
  dsimp only at H; rw [evalI, cap] at H
  have he (i : Fin 2) : ((w i * ‖I‖ ^ i.val / 4) • (-(2 : ℂ))) / I ^ i.val =
      (![-1/2, (3/2)*I] : Fin 2 → ℂ) i := by
    fin_cases i <;> norm_num [w, Complex.real_smul, Complex.div_I]
  simp only [he] at H
  have hn : ‖(2 : ℂ)‖ / 4 = 1/2 := by norm_num
  rw [hn] at H; rw [H]; simp [Fin.forall_fin_succ]

example : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ e : Fin 2 → ℂ,
    (∀ i, ‖e i‖ ≤ r * w i) ∧ (p.perturbLow e).IsRoot I} (1/2) := by
  have H := p.isLeast_perturbLow_root_scale I hw (show 0 < _ by rw [cap]; norm_num)
  rw [evalI, cap] at H; norm_num at H ⊢; exact H

-- At zero, fixing the constant term can rule out a prescribed root at *every* budget.
example (r : ℝ) (hr : 0 ≤ r) : ¬ ∃ e : Fin 2 → ℂ,
    (∀ i, ‖e i‖ ≤ r * (![0, 1] : Fin 2 → ℝ) i) ∧ ((1 : ℂ[X]).perturbLow e).IsRoot 0 := by
  rw [exists_perturbLow_root_iff _ _ (fun i ↦ by fin_cases i <;> norm_num) hr]
  norm_num [Fin.sum_univ_succ]

-- Conversely, at zero an optimal change need not be unique. The linear coefficient is invisible.
example : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ e : Fin 2 → ℂ,
    (∀ i, ‖e i‖ ≤ r) ∧ ((1 : ℂ[X]).perturbLow e).IsRoot 0} 1 ∧
    ∃ e f : Fin 2 → ℂ, e ≠ f ∧ (∀ i, ‖e i‖ ≤ 1 ∧ ‖f i‖ ≤ 1) ∧
    ((1 : ℂ[X]).perturbLow e).IsRoot 0 ∧ ((1 : ℂ[X]).perturbLow f).IsRoot 0 := by
  constructor
  · have H := (1 : ℂ[X]).isLeast_perturbLow_root_scale 0 (w := fun _ : Fin 2 ↦ 1)
      (by norm_num) (by norm_num [Fin.sum_univ_succ])
    simpa [Fin.sum_univ_succ] using H
  refine ⟨![-1,0], ![-1,1], ?_, ?_, ?_, ?_⟩
  · intro h; have H := congrFun h 1; norm_num at H
  · intro i; fin_cases i <;> norm_num
  all_goals norm_num [IsRoot, perturbLow, eval_finsetSum, Fin.sum_univ_succ]

end PrescribedRootPerturbationsTest
