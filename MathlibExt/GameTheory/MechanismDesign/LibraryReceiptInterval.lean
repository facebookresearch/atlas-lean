/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Attainable public-project pivot receipts at fixed total benefit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LibraryReceiptInterval

open Finset

/-- **Threshold receipts for a funded library.** Write $s=T-C≥0$ for the excess of total
reported benefit over project cost. With nonnegative reports $v_i$ summing to $T$, resident
$i$ pays $\max(0,v_i-s)$ when the library is built, including a tie at $T=C$. Receipts are
the sum of these amounts. The result below concerns the funded case only.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 272, gives the critical payments for
the library. This is their sum written using the funded project's excess benefit. -/
def receipts {I : Type*} [Fintype I] (s : ℝ) (v : I → ℝ) := ∑ i, max 0 (v i - s)

/-- **Exact interval of possible receipts.** For $N=n+1$ residents, nonnegative cost $C$ and
fixed total benefit $T≥C$, put $s=T-C$. The attainable aggregate threshold payments form the
whole interval $[\max(0,T-Ns),C]$. For a desired receipt $r$ in this interval with $n>0$,
give one resident value $s+r$ and divide $C-r$ equally among the other $n$ residents. They
are all nonpivotal, and the first pays exactly $r$. For one resident the interval collapses
to $C$. No report exceeds the total benefit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 272, derives each charge and gives
a case where all charges vanish. The complete interval and inverse construction are proved here. -/
theorem attainable (n : ℕ) (T C : ℝ) (hC : 0 ≤ C) (funded : C ≤ T) :
    let s := T - C
    {r : ℝ | ∃ v : Option (Fin n) → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = T ∧ receipts s v = r} =
      Set.Icc (max 0 (T - ((n : ℝ) + 1) * s)) C := by
  classical
  intro s; have sn : 0 ≤ s := sub_nonneg.mpr funded
  ext r; constructor
  · rintro ⟨v, nn, total, rfl⟩
    have low := sum_le_sum (s := univ) (fun i _ => le_max_right 0 (v i - s))
    rw [sum_sub_distrib, total, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add_one] at low
    refine ⟨max_le (sum_nonneg fun i _ => le_max_left ..) low, ?_⟩
    by_cases pos : ∃ i, s ≤ v i
    · obtain ⟨i, hi⟩ := pos
      have rest := sum_le_sum (s := univ.erase i)
        (fun j _ => max_le (nn j) (by linarith : v j - s ≤ v j))
      have e := sum_erase_add (s := univ) v (mem_univ i)
      have f := sum_erase_add (s := univ) (fun j => max 0 (v j - s)) (mem_univ i)
      rw [max_eq_right (sub_nonneg.mpr hi)] at f; dsimp [receipts, s] at *; linarith
    · have z (i) : max 0 (v i - s) = 0 := max_eq_left (by push Not at pos; linarith [pos i])
      simpa [receipts, z] using hC
  · rintro ⟨lo, hi⟩; have rn := (le_max_left 0 _).trans lo
    have lower := (le_max_right 0 _).trans lo
    cases n with
    | zero =>
      have eq : r=C := by dsimp [s] at lower; norm_num at lower; linarith
      refine ⟨fun _ => T, fun _ => hC.trans funded, by simp, ?_⟩
      simp [receipts, s, eq, hC]
    | succ n =>
      let a := (C - r) / ((n : ℝ) + 1); have den : 0 < (n : ℝ) + 1 := by positivity
      have an : 0 ≤ a := div_nonneg (sub_nonneg.mpr hi) den.le
      have ax : a ≤ s := by apply (div_le_iff₀ den).2; dsimp [s] at *; push_cast at lower; linarith
      let v : Option (Fin (n + 1)) → ℝ := fun i => i.elim (s + r) (fun _ => a)
      refine ⟨v, fun i => by cases i <;> dsimp [v] <;> linarith, ?_, ?_⟩
      · have e : a * ((n : ℝ) + 1) = C - r := div_mul_cancel₀ _ den.ne'
        simp [v, Fintype.sum_option]; dsimp [s] at e ⊢; linarith
      · simp [receipts, v, Fintype.sum_option, max_eq_left (sub_nonpos.mpr ax), rn]

end MathlibExt.GameTheory.LibraryReceiptInterval
