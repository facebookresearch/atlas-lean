/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Recruiting a roster for integer quadratic voting costs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QuadraticVoiceRoster
open Finset

/-- **Equalized spending on a single integer vote target.** With $m+1$ participating
voters and target $d$ votes, divide $d$ by $m+1$ with quotient $q$ and remainder $r$.
Give $q+1$ votes to $r$ members and $q$ to everyone else. Each pays the square of the
number they cast. The resulting expense equals $(2q+1)d-(m+1)q(q+1)$. This is a pooled
spending account; it imposes no separate spending cap on any member.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, concerns a group with
vote targets. Quadratic per-member cost and a reusable roster are specified here. -/
def expense (m d : ℕ) : ℝ :=
  let q : ℝ := (d / (m + 1) : ℕ); (2 * q + 1) * d - (m + 1 : ℕ) * q * (q + 1)

/-- **Recruitment has diminishing savings even when vote targets do not divide evenly.**
Take any finite issue set with integer targets $d_i$. Every voter can support every
issue, costs add across issues, and a nonnegative participation fee is paid once per
voter. For each issue the equalized spending formula is the exact minimum over integer
vote allocations. The saving from the next recruit never increases with roster size.
Among rosters of size one through $H+1$, size $m+1$ is best exactly when dropping one
voter would forgo at least the fee and adding one would save at most the fee. Each test
is omitted at the corresponding endpoint. Equality admits neighboring optimal sizes;
this criterion does not require a unique roster or strictly positive targets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, studies coordinated
voting. The quadratic expense and roster-size optimality tests are derived here. -/
theorem roster {I : Type*} [Fintype I] (d : I → ℕ) (H : ℕ) (F : ℝ) (fee : 0 ≤ F) :
    let spend := fun m => ∑ i, expense m (d i); let save := fun m => spend m - spend (m + 1)
    let bill := fun m => F * (m + 1 : ℕ) + spend m
    (∀ m v : ℕ, IsLeast {z | ∃ x : ℕ → ℕ, (∑ j ∈ range (m + 1), x j)=v ∧
      (∑ j ∈ range (m + 1), (x j : ℝ) ^ 2)=z} (expense m v)) ∧
      Antitone save ∧ (∀ m ≤ H, (∀ t ≤ H, bill m ≤ bill t) ↔
        (0 < m → F ≤ save (m - 1)) ∧ (m < H → save m ≤ F)) ∧ ∀ m, 0 ≤ bill m := by
  intro spend save bill
  let line := fun (m v k : ℕ) => (2 * (k : ℝ) + 1) * v - (m + 1 : ℕ) * (k : ℝ) * (k + 1)
  have lower m k (x : ℕ → ℕ) :
      line m (∑ j ∈ range (m + 1), x j) k ≤ ∑ j ∈ range (m + 1), (x j : ℝ) ^ 2 := by
    have one j : (2 * (k : ℝ) + 1) * x j - k * (k + 1 : ℝ) ≤ (x j : ℝ) ^ 2 := by
      rcases le_or_gt (x j) k with a|a
      · have z : (x j : ℝ) ≤ k := by exact_mod_cast a
        nlinarith only [mul_nonneg (sub_nonneg.mpr z) (show 0 ≤ (k : ℝ) + 1 - x j by linarith)]
      · have z : (k : ℝ) + 1 ≤ x j := by exact_mod_cast a
        nlinarith only [mul_nonneg (show 0 ≤ (x j : ℝ) - k by linarith)
          (show 0 ≤ (x j : ℝ) - k - 1 by linarith)]
    have h := sum_le_sum (fun j (_ : j ∈ range (m + 1)) => one j)
    rw [sum_sub_distrib,← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
    dsimp [line]; push_cast; push_cast at h; linarith only [h]
  have witness m v : ∃ x : ℕ → ℕ, (∑ j ∈ range (m + 1), x j)=v ∧
      (∑ j ∈ range (m + 1), (x j : ℝ) ^ 2)=expense m v := by
    let q := v / (m + 1); let r := v % (m + 1); let x := fun j : ℕ => q + (if j<r then 1 else 0)
    have rm : r < m + 1 := Nat.mod_lt _ (by omega); have div := Nat.mod_add_div v (m + 1)
    change r + (m + 1) * q=v at div
    have f : ((range (m + 1)).filter fun j => j<r)=range r := by ext j; simp; omega
    have sum : ∑ j ∈ range (m + 1), x j=v := by
      dsimp [x]; rw [sum_add_distrib,← sum_filter]; simp [f]; omega
    refine ⟨x, sum, ?_⟩
    have id j : (x j : ℝ) ^ 2=(2 * (q : ℝ) + 1) * (x j) - (q : ℝ) * (q + 1) := by
      dsimp [x]; split_ifs <;> push_cast <;> ring
    simp_rw [id]
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum, sum, sum_const, card_range, nsmul_eq_mul]
    dsimp [expense, q]; push_cast; ring
  have opt m v : IsLeast {z | ∃ x : ℕ → ℕ, (∑ j ∈ range (m + 1), x j)=v ∧
      (∑ j ∈ range (m + 1), (x j : ℝ) ^ 2)=z} (expense m v) := by
    refine ⟨witness m v, ?_⟩; rintro _ ⟨x, e, rfl⟩
    have z := lower m (v / (m + 1)) x; rw [e] at z; exact z
  have dual m v k : line m v k ≤ expense m v := by
    obtain ⟨x, a, b⟩ := witness m v; have h := lower m k x; rw [a, b] at h; exact h
  have convex m v : expense (m + 1) v - expense (m + 2) v ≤ expense m v - expense (m + 1) v := by
    let k := v / (m + 2); have a := dual m v k; have b := dual (m + 2) v k
    change line (m + 1) v k - expense (m + 2) v ≤ expense m v - line (m + 1) v k
    dsimp only [line] at a b ⊢; push_cast at a b ⊢; linarith only [a, b]
  have falling : Antitone save := by
    apply antitone_nat_of_succ_le; intro m; dsimp [save, spend]
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum (fun i _ => convex m (d i))
  have diff m : bill (m + 1) - bill m=F - save m := by dsimp [bill, save]; push_cast; ring
  refine ⟨opt, falling, ?_, ?_⟩
  · intro m mh; constructor
    · intro best; constructor
      · intro mp; have a := best (m - 1) (by omega); have b := diff (m - 1)
        rw [show m - 1 + 1=m by omega] at b; linarith
      · intro small; linarith only [best (m + 1) small, diff m]
    · rintro ⟨left, right⟩ t th; rcases le_or_gt m t with l|l
      · induction t, l using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj ih =>
          have h := falling hj; linarith only [ih (by omega), h, right (by omega), diff j]
      · have sl : ∑ j ∈ Ico t m, (bill (j + 1) - bill j) ≤ 0 := by
          apply sum_nonpos; intro j h; rw [diff]; apply sub_nonpos.mpr
          exact (left (by omega)).trans (falling (by have z := (mem_Ico.mp h).2; omega))
        rw [sum_Ico_sub bill l.le] at sl; linarith only [sl]
  · intro m; apply add_nonneg (mul_nonneg fee (by positivity)); apply sum_nonneg; intro i _
    obtain ⟨x, _, b⟩ := witness m (d i); rw [← b]; exact sum_nonneg (fun _ _ => sq_nonneg _)

end MathlibExt.GameTheory.QuadraticVoiceRoster
