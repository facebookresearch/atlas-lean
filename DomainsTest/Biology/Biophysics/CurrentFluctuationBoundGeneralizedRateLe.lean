/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundGeneralizedRateLe
import Mathlib.Tactic.FinCases

/-!
# Generalized current fluctuations on a biased three-state cycle

Clockwise rate two, reverse rate one, and uniform density give a stationary cycle with
nonzero current on every edge. Unit weights have stationary generalized current one third;
doubled and reversed target currents have positive quadratic costs. The tests also specialize
the bound to the force weights and derive finiteness for every real target.

Sources: T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, "Dissipation bounds all
steady-state current fluctuations", Phys. Rev. Lett. 116 (2016) 120601, Eqs. (4)–(5)
(arXiv:1512.02212).
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationBoundGeneralizedRateLe

open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

private def rates (y z : Fin 3) : ℝ :=
  if y = z then 0 else if z = y + 1 then 2 else 1

private noncomputable def density (_ : Fin 3) : ℝ := 1 / 3

private lemma cycle_setting : Setting rates density := by
  constructor
  · intro y z
    fin_cases y <;> fin_cases z <;> norm_num [rates]
  · intro y z
    fin_cases y <;> fin_cases z <;> norm_num [rates]
  · intro y z
    by_cases hyz : y = z
    · subst z
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      simp only [rates, hyz, ite_eq_right, not_false_eq_true]
      split_ifs <;> norm_num
  · intro y
    norm_num [density]
  · norm_num [density, Fin.sum_univ_three]
  · intro z
    fin_cases z <;> norm_num [density, rates, Fin.sum_univ_three]
  · rintro ⟨y, z⟩ he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    fin_cases y <;> fin_cases z <;> norm_num [rates, density, meanCurrent] at *

private lemma cycle_edges : edges rates = {(0, 1), (0, 2), (1, 2)} := by
  ext ⟨y, z⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases y <;> fin_cases z <;> norm_num [rates]

private lemma cycle_mean :
    generalizedCurrent rates (fun _ _ => 1) (meanCurrent rates density) = 1 / 3 := by
  rw [generalizedCurrent, cycle_edges]
  norm_num [meanCurrent, rates, density]

private lemma cycle_entropy : entropyRate rates density = Real.log 2 := by
  rw [entropyRate, cycle_edges]
  norm_num [meanCurrent, force, rates, density]
  rw [one_div (2 : ℝ), Real.log_inv]
  ring

private lemma cycle_bound (x : ℝ) :
    generalizedRate rates (fun _ _ => 1) x ≤
      ENNReal.ofReal ((x - 1 / 3) ^ 2 * Real.log 2 / (4 * (1 / 3) ^ 2)) := by
  have hd : generalizedCurrent rates (fun _ _ => 1) (meanCurrent rates density) ≠ 0 := by
    rw [cycle_mean]
    norm_num
  simpa only [cycle_mean, cycle_entropy] using
    generalizedRate_le rates density cycle_setting (fun _ _ => 1) hd x

example : generalizedRate rates (fun _ _ => 1) (2 / 3) ≤
    ENNReal.ofReal (Real.log 2 / 4) := by
  convert cycle_bound (2 / 3) using 1
  congr 1
  ring

example : generalizedRate rates (fun _ _ => 1) (-1 / 3) ≤
    ENNReal.ofReal (Real.log 2) := by
  convert cycle_bound (-1 / 3) using 1
  congr 1
  ring

example (x : ℝ) : generalizedRate rates (fun _ _ => 1) x < ⊤ :=
  lt_of_le_of_lt (cycle_bound x) ENNReal.ofReal_lt_top

example : generalizedRate rates (force rates density) (2 * Real.log 2) ≤
    ENNReal.ofReal (Real.log 2 / 4) := by
  have hJ : generalizedCurrent rates (force rates density) (meanCurrent rates density) =
      Real.log 2 := by
    rw [← cycle_entropy]
    simp only [generalizedCurrent, entropyRate, mul_comm]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : generalizedCurrent rates (force rates density) (meanCurrent rates density) ≠ 0 :=
    hJ.trans_ne hpos.ne'
  have hcost : (2 * Real.log 2 - Real.log 2) ^ 2 * Real.log 2 /
      (4 * Real.log 2 ^ 2) = Real.log 2 / 4 := by
    field_simp [hpos.ne']
    ring
  simpa only [hJ, cycle_entropy, hcost] using
    generalizedRate_le rates density cycle_setting (force rates density) hd (2 * Real.log 2)

end DomainsTest.Biology.Biophysics.CurrentFluctuationBoundGeneralizedRateLe
