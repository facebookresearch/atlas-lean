/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ProcessBalances.ScalarRecyclePurgeBypass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regression tests for steady recycle, purge and bypass balances -/

open scoped BigOperators

namespace Domains.Chemistry.ProcessBalances

-- No recycle; and a nonsingular recycle whose unique flow is twice the feed.
example (f : ℝ) : (f = 4 + 0 * f ↔ f = 4) ∧ (f = 4 + (1 / 2) * f ↔ f = 8) := by
  have h := scalar_recycle_purge_bypass.{0}.1
  constructor
  · rw [h 4 0 f (by norm_num) le_rfl (by norm_num)]
    norm_num
  · rw [h 4 (1 / 2) f (by norm_num) (by norm_num) (by norm_num)]
    norm_num

-- Full recycle: positive fresh feed has no real solution, but zero feed allows any flow.
example : ¬ ∃ f : ℝ, f = 4 + 1 * f := by
  rintro ⟨f, h⟩
  have h4 := (scalar_recycle_purge_bypass.{0}.2.1 4 f).1 h
  norm_num at h4

example (f : ℝ) : f = 0 + 1 * f := (scalar_recycle_purge_bypass.{0}.2.1 0 f).2 rfl

-- Half purge with fresh inert feed 6: the three balances hold exactly at loop flow 12,
-- purge 6 and return 6.
example (f purge returned : ℝ) :
    ((6 : ℝ) - purge = 0 ∧ purge = (1 / 2) * f ∧ returned = (1 - 1 / 2) * f) ↔
      (f = 12 ∧ purge = 6 ∧ returned = 6) := by
  constructor
  · rintro ⟨h, hp, hr⟩
    obtain ⟨hf, hpurge, hret⟩ := scalar_recycle_purge_bypass.{0}.2.2.1 6 (1 / 2) f purge
      returned (by norm_num) (by norm_num) (by norm_num) h hp hr
    exact ⟨by rw [hf]; norm_num, hpurge, by rw [hret]; norm_num⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

-- A full purge returns nothing; a positive purge of zero inert feed has zero loop flow,
-- purge and return.
example :
    (∀ a f purge returned : ℝ, 0 ≤ a → a - purge = 0 → purge = 1 * f →
      returned = (1 - 1) * f → returned = 0) ∧
    (∀ f purge returned : ℝ, 0 - purge = 0 → purge = (1 / 2) * f →
      returned = (1 - 1 / 2) * f → f = 0 ∧ purge = 0 ∧ returned = 0) := by
  constructor
  · intro a f purge returned ha h hp hr
    simpa using (scalar_recycle_purge_bypass.{0}.2.2.1 a 1 f purge returned ha one_pos le_rfl
      h hp hr).2.2
  · intro f purge returned h hp hr
    simpa using scalar_recycle_purge_bypass.{0}.2.2.1 0 (1 / 2) f purge returned le_rfl
      (by norm_num) (by norm_num) h hp hr

-- Half of an eight-unit feed gives four units of the first species. The unit returns
-- two units of the second species, not four: the mixture weights are `2/3` and `1/3`.
example :
    let feed : Fin 2 → ℝ := ![8, 0]
    let unitOut : Fin 2 → ℝ := ![0, 2]
    let bypass (s : Fin 2) := (1 / 2) * feed s
    let total (q : Fin 2 → ℝ) := ∑ s, q s
    let mixed (s : Fin 2) := bypass s + unitOut s
    total mixed = 6 ∧ total bypass / total mixed = 2 / 3 ∧
    total unitOut / total mixed = 1 / 3 ∧
    ∀ s, mixed s / total mixed = (![2 / 3, 1 / 3] : Fin 2 → ℝ) s := by
  obtain ⟨htotal, hcomp⟩ := scalar_recycle_purge_bypass.{0}.2.2.2 (S := Fin 2) ![8, 0] ![0, 2]
    (1 / 2) (fun s => by fin_cases s <;> norm_num) (fun s => by fin_cases s <;> norm_num)
    (by norm_num) (by norm_num)
  dsimp only at htotal hcomp ⊢
  have h6 : ∑ s, (1 / 2 * (![8, 0] : Fin 2 → ℝ) s + ![0, 2] s) = 6 := by
    rw [htotal]
    norm_num [Fin.sum_univ_two]
  have hpos : Finset.univ.filter (fun i : Fin 2 =>
      0 < ∑ s, if i = 0 then 1 / 2 * (![8, 0] : Fin 2 → ℝ) s else ![0, 2] s) = Finset.univ := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  obtain ⟨-, hsum, hmix⟩ := hcomp (by rw [h6]; norm_num)
  have h23 : (∑ s, 1 / 2 * (![8, 0] : Fin 2 → ℝ) s) / ∑ s, (1 / 2 * ![8, 0] s + ![0, 2] s) =
      2 / 3 := by
    rw [h6]
    norm_num [Fin.sum_univ_two]
  rw [hpos, Fin.sum_univ_two] at hsum
  simp +decide only [↓reduceIte] at hsum
  refine ⟨h6, h23, by linarith, fun s => ?_⟩
  rw [hmix s, hpos]
  fin_cases s <;> norm_num [Fin.sum_univ_two]

-- A zero bypass is filtered out: only the unit outlet has a positive total, and the mixture
-- has its composition.
example :
    let feed : Fin 2 → ℝ := ![8, 0]
    let unitOut : Fin 2 → ℝ := ![0, 2]
    let inlet (i : Fin 2) (s : Fin 2) := if i = 0 then 0 * feed s else unitOut s
    Finset.univ.filter (fun i => 0 < ∑ s, inlet i s) = {1} ∧
    ∀ s, (0 * feed s + unitOut s) / ∑ t, (0 * feed t + unitOut t) =
      unitOut s / ∑ t, unitOut t := by
  obtain ⟨-, hcomp⟩ := scalar_recycle_purge_bypass.{0}.2.2.2 (S := Fin 2) ![8, 0] ![0, 2] 0
    (fun s => by fin_cases s <;> norm_num) (fun s => by fin_cases s <;> norm_num) le_rfl
    zero_le_one
  dsimp only at hcomp ⊢
  have hfilter : Finset.univ.filter (fun i : Fin 2 =>
      0 < ∑ s, if i = 0 then 0 * (![8, 0] : Fin 2 → ℝ) s else ![0, 2] s) = {1} := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  obtain ⟨-, -, hmix⟩ := hcomp (by norm_num [Fin.sum_univ_two])
  refine ⟨hfilter, fun s => ?_⟩
  rw [hmix s, hfilter, Finset.sum_singleton]
  fin_cases s <;> norm_num [Fin.sum_univ_two]

-- If the unit outlet is zero too, the totals add up to zero: the mixer has zero total
-- (and the theorem asserts no composition).
example : ¬ 0 < ∑ s, (0 * (![8, 0] : Fin 2 → ℝ) s + (0 : Fin 2 → ℝ) s) := by
  obtain ⟨htotal, -⟩ := scalar_recycle_purge_bypass.{0}.2.2.2 (S := Fin 2) ![8, 0] 0 0
    (fun s => by fin_cases s <;> norm_num) (fun _ => le_rfl) le_rfl zero_le_one
  dsimp only at htotal
  rw [htotal]
  simp

-- Client: solve for the pre-split flow, purge, and return in a full purge.
example (f purge returned : ℝ) (h : 6 - purge = 0) (hp : purge = 1 * f)
    (hr : returned = (1 - 1) * f) : f = 6 ∧ purge = 6 ∧ returned = 0 := by
  simpa using scalar_recycle_purge_bypass.{0}.2.2.1 6 1 f purge returned
    (by norm_num) (by norm_num) le_rfl h hp hr

end Domains.Chemistry.ProcessBalances
