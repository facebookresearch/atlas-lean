/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace MathlibExt.GameTheory.PerfectExpertLower

private def flip {k : ℕ} (t : Fin k) (w : Fin k → Bool) (j : Fin k) : Bool :=
  if j = t then !(w j) else w j

private def flipPerm {k : ℕ} (t : Fin k) : Equiv.Perm (Fin k → Bool) where
  toFun := flip t
  invFun := flip t
  left_inv w := by funext j; by_cases h : j = t <;> simp [flip, h]
  right_inv w := by funext j; by_cases h : j = t <;> simp [flip, h]

private def pastWord {k : ℕ} (t : Fin k) (w : Fin k → Bool) (j : Fin t.val) : Bool :=
  w ⟨j.val, j.isLt.trans t.isLt⟩

private theorem avg {k : ℕ} (predict : (t : Fin k) → (Fin t.val → Bool) → ℝ) :
    (∑ w : Fin k → Bool, ∑ t : Fin k,
      if w t then 1 - predict t (pastWord t w) else predict t (pastWord t w)) /
      (2 : ℝ) ^ k = (k : ℝ) / 2 := by
  rw [Finset.sum_comm]
  have step (t : Fin k) : (∑ w : Fin k → Bool,
      if w t then 1 - predict t (pastWord t w) else predict t (pastWord t w)) = 2 ^ k / 2 := by
    let loss (w : Fin k → Bool) : ℝ :=
      if w t then 1 - predict t (pastWord t w) else predict t (pastWord t w)
    have hf (w) : loss w + loss (flipPerm t w) = 1 := by
      have h : pastWord t (flipPerm t w) = pastWord t w := by
        funext j; change (if (⟨j.val, j.isLt.trans t.isLt⟩ : Fin k) = t then _ else _) = _
        rw [ite_eq_right (fun eq => (Nat.ne_of_lt j.isLt) (congrArg Fin.val eq))]; rfl
      simp only [loss, h]; change (if w t then _ else _) + (if flip t w t then _ else _) = 1
      cases hw : w t <;> simp [flip, hw]
    have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k → Bool))) rfl (fun w _ => hf w)
    rw [Finset.sum_add_distrib, Equiv.sum_comp (flipPerm t) loss] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hh
    change (∑ w, loss w) = _; linarith
  simp_rw [step]; simp; field_simp

/-- **Adversary lower bound with a perfect expert.** For $n>0$ experts, there is a fixed table
of binary advice on $k=\lfloor\log_2 n\rfloor$ rounds such that every binary outcome word has
at least one perfect expert. If the adversary chooses that word uniformly, every prediction
rule makes $k/2$ mistakes in expectation, at least $\lfloor\log_4 n\rfloor$. Its probability
of predicting true may depend on
all advice in the table and the entire past outcome word, but not the current outcome.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.1, Proposition 18.1.3, p. 313. With a perfect expert the
lower bound is $k/2\ge\lfloor\log_4 n\rfloor$ for $k=\lfloor\log_2 n\rfloor$; the proof gets
exactly $k/2$ expected errors over the first $k$ fair outcomes by splitting the surviving experts.
The fixed table covering every outcome word and the identity for predictors allowed to inspect
the whole table in advance are proved here. -/
theorem exists_advice_expected_mistakes (n : ℕ) (hn : n ≠ 0) :
    let k := Nat.log 2 n
    ∃ advice : Fin n → Fin k → Bool, (∀ w, ∃ e, advice e = w) ∧
      (Nat.log 4 n : ℝ) ≤ (k : ℝ) / 2 ∧
      ∀ predict : (t : Fin k) → (Fin n → Fin k → Bool) → (Fin t.val → Bool) → Set.Icc (0 : ℝ) 1,
        (∑ w : Fin k → Bool, ∑ t : Fin k,
          let p := (predict t advice (fun j => w ⟨j.val, j.isLt.trans t.isLt⟩)).val
          if w t then 1 - p else p) / (2 : ℝ) ^ k = (k : ℝ) / 2 := by
  classical
  let k := Nat.log 2 n
  let e := Fintype.equivFin (Fin k → Bool)
  have bound : Fintype.card (Fin k → Bool) ≤ n := by simpa [k] using Nat.pow_log_le_self 2 hn
  let tab (j : Fin n) := if h : j.val < Fintype.card (Fin k → Bool) then e.symm ⟨j.val, h⟩
    else fun _ => false
  have floorBound : 2 * Nat.log 4 n ≤ k := by
    change 2 * Nat.log (2 ^ 2) n ≤ Nat.log 2 n
    rw [Nat.log_pow_left]; omega
  refine ⟨tab, fun w => ?_, (le_div_iff₀ (by norm_num)).2 (by
    rw [mul_comm]; exact_mod_cast floorBound),
    fun predict => avg (fun t p => (predict t tab p).val)⟩
  refine ⟨⟨(e w).val, (e w).isLt.trans_le bound⟩, ?_⟩
  simp only [tab, dite_true, (e w).isLt]
  exact e.symm_apply_apply w

end MathlibExt.GameTheory.PerfectExpertLower
