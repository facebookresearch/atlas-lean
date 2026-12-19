/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StrongExtractionListAgreement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open InformationTheory.StrongListAgreement Finset

-- Ternary correction: the true TV is 1/3, while the largest atom excess is 1/6.
-- Thus M−1=2 is attained; the factor M/2 in the printed intermediate inequality fails.
private noncomputable def p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
example : (∑ y, p y) = 1 ∧ (∀ y, p y - 1 / 3 ≤ 1 / 6) ∧
    (∑ y, |p y - 1 / 3|) / 2 = 1 / 3 ∧ (3 / 2 : ℝ) * (1 / 6) < 1 / 3 := by
  constructor
  · norm_num [p, Fin.sum_univ_succ]
  constructor
  · intro y; fin_cases y <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_succ]

-- Every seed outputs its own bit. Ignoring the seed gives a fair marginal, but the joint
-- law is supported on the diagonal, so its strong error is 1/2; the identity word detects it.
private def echo (_ : Unit) (d : Bool) := d
example : (∀ y : Bool, (∑ d, mass echo (fun _ ↦ 1) d y) / 2 = 1 / 2) ∧
    distance echo (fun _ ↦ 1) = 1 / 2 ∧ agreement echo id () = 1 := by
  constructor
  · intro y; cases y <;> norm_num [mass, echo, Fintype.sum_bool]
  · rw [distance_eq]; norm_num [Fintype.sum_bool, mass, echo, agreement]

-- Two different labels describe the same word. Both are counted at strict agreement > 1/2;
-- neither is counted once the cutoff is exactly one.
private def duplicates (x : Fin 3) (d : Bool) := if x = 2 then !d else d
example : candidates duplicates 0 id = {0, 1} ∧ candidates duplicates (1 / 2) id = ∅ := by
  constructor <;> ext x <;> fin_cases x <;>
    norm_num [candidates, agreement, duplicates,
      show (univ : Finset Bool) = {true, false} by decide,
      filter_insert, filter_singleton]

-- Forward direction: one seed and two labels with distinct output bits. Cap `1/2` forces the
-- uniform source, which has distance `0`, so the zero-error list of every word has fewer than
-- `2` labels; in fact it has exactly one.
private def bit (x : Bool) (_ : Unit) : Bool := x

example (r : Unit → Bool) : (candidates bit 0 r).card < 2 ∧ (candidates bit 0 r).card = 1 := by
  constructor
  · refine list_of_strong bit (K := 2) (by norm_num) ?_ r
    intro w hw hn
    have ht := (hw true).2
    have hf := (hw false).2
    norm_num at ht hf
    simp only [Fintype.sum_bool] at hn
    have h1 : w true = 1 / 2 := by linarith
    have h2 : w false = 1 / 2 := by linarith
    rw [distance_eq]; simp [mass, bit, h1, h2]
  · rw [show candidates bit 0 r = {r ()} by
      ext x; cases x <;> cases h : r () <;> norm_num [candidates, agreement, bit, h]]
    rfl

-- Converse: all four-bit words with `e = 1/4` and `K = 1`. The strict cutoff `3/4` admits only
-- the received word itself. The source uniform on the four words with coordinates `0` and `1`
-- equal to `false` has joint distance `1/4`, within the `5/16` bound of `binary_converse`.
private def word (x : Fin 4 → Bool) (d : Fin 4) : Bool := x d

private lemma word_list (r : Fin 4 → Bool) : (candidates word (1 / 4) r).card ≤ 1 := by
  have key : ∀ z ∈ candidates word (1 / 4) r, z = r := by
    intro z hz
    simp only [candidates, agreement, mem_filter, mem_univ, true_and, Fintype.card_bool,
      Fintype.card_fin] at hz
    have hc : 3 < (univ.filter fun d => word z d = r d).card := by
      have : (3 : ℝ) < (univ.filter fun d => word z d = r d).card := by norm_num at hz; linarith
      exact_mod_cast this
    have hall : (univ.filter fun d => word z d = r d) = univ := by
      apply eq_univ_of_card
      have := card_le_univ (univ.filter fun d => word z d = r d)
      simp only [Fintype.card_fin] at this ⊢; omega
    funext d
    have hd : d ∈ univ.filter (fun d => word z d = r d) := by rw [hall]; exact mem_univ d
    exact (mem_filter.mp hd).2
  exact card_le_one.mpr fun x hx y hy => (key x hx).trans (key y hy).symm

private noncomputable def src (x : Fin 4 → Bool) : ℝ :=
  if x 0 = false ∧ x 1 = false then 1 / 4 else 0

private lemma mass_src (d : Fin 4) (y : Bool) : mass word src d y =
    (univ.filter fun x : Fin 4 → Bool => x d = y ∧ x 0 = false ∧ x 1 = false).card * (1 / 4) := by
  rw [mass, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [word, src]; split_ifs <;> simp_all

private lemma card_src (d : Fin 4) (y : Bool) :
    (univ.filter fun x : Fin 4 → Bool => x d = y ∧ x 0 = false ∧ x 1 = false).card =
      if d.val < 2 then (if y then 0 else 4) else 2 := by
  fin_cases d <;> cases y <;> decide

example : distance word src = 1 / 4 ∧ distance word src ≤ 5 / 16 := by
  have hd : distance word src = 1 / 4 := by
    rw [distance_eq]
    simp only [mass_src, card_src, Fin.sum_univ_four, Fintype.sum_bool]
    norm_num
  have hs := binary_converse word (K := 1) one_pos (e := 1 / 4) ⟨by norm_num, by norm_num⟩ word_list
  have hsum : ∑ x, src x = 1 := by
    rw [show (∑ x, src x) =
        ∑ x : Fin 4 → Bool, if x 0 = false ∧ x 1 = false then (1 / 4 : ℝ) else 0 from rfl,
      ← sum_filter, sum_const, nsmul_eq_mul]
    rw [show (univ.filter fun x : Fin 4 → Bool => x 0 = false ∧ x 1 = false).card = 4 by decide]
    norm_num
  have hb := hs src (fun x => by unfold src; split_ifs <;> norm_num) hsum
  refine ⟨hd, hb.trans_eq (by norm_num)⟩
