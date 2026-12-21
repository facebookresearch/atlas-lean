/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Working capital for repeated franchise seasons -/

@[expose] public section
namespace MathlibExt.GameTheory.SeasonalFranchiseCapital

/-- **Available cash after a given number of operating stages.** Starting with $x$,
each stage $i$ multiplies the current balance by its gross return $a_i$ and then
collects a fixed charge $f_i$. A negative starting balance in this accounting
function describes an extrapolation, not a right to borrow. The renewal test below
requires the actual cash balance to meet each nonnegative reserve requirement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The operating and renewal rules are specified here. -/
def cash (a f : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => a i * cash a f x i - f i

/-- **A growing franchise needs the greater of a stage reserve and a renewal threshold.**
A season has $n$ stages with positive gross returns, nonnegative fixed charges, and
specified nonnegative required balances at dates zero through $n$. At season end
carry forward all cash and repeat the same operations without outside capital. Assume
the gross multiplier over a season exceeds one. Express each reserve in opening units,
adding back cumulative charges and dividing by growth to its date. Some stage attains
the largest of these requirements. Perpetual renewal is possible exactly from the
larger of that amount and the one-season fixed balance. At the fixed balance season
openings repeat; above it openings grow geometrically away from it, while below it
even the opening reserve eventually fails. Equality is enough for each reserve test.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
alternatives. The distinction between stage and repeat-season capital is derived here. -/
theorem renewable (n : ℕ) (a f m : ℕ → ℝ) (pos : ∀ i < n, 0 < a i)
    (fees : ∀ i < n, 0 ≤ f i) (floor : ∀ i ≤ n, 0 ≤ m i) :
    let G := cash a (fun _ => 0) 1; let F := cash a f 0
    let M := fun i => (m i - F i) / G i
    let K := -F n / (G n - 1)
    let start := fun x => cash (fun _ => G n) (fun _ => -F n) x
    1<G n → 0≤K ∧ ∃ j≤n, (∀ i≤n, M i≤M j) ∧ 0≤M j ∧
      (∀ x k, start x k=K + (G n) ^ k * (x - K)) ∧ ∀ x : ℝ,
        ((∀ k i, i≤n → m i≤cash a f (start x k) i) ↔ max K (M j)≤x) := by
  intro G F M K start growth
  have gp i (hi : i≤n) : 0<G i := by
    induction i with
    | zero => exact zero_lt_one
    | succ i ih =>
      change 0<a i * G i - 0; rw [sub_zero]
      exact mul_pos (pos i (by omega)) (ih (by omega))
  have neg i (hi : i≤n) : F i≤0 := by
    induction i with
    | zero => rfl
    | succ i ih => change a i * F i - f i≤0
                   exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (pos i (by omega)).le
                     (ih (by omega))).trans (fees i (by omega)))
  have aff x i : cash a f x i=G i * x + F i := by
    induction i with
    | zero => change x=1 * x + 0; ring
    | succ i ih => change a i * cash a f x i - f i=(a i * G i - 0) * x + (a i * F i - f i)
                   rw [ih]; ring
  have fix : K * (G n - 1)= -F n := (div_mul_cancel₀ _ (sub_ne_zero.mpr growth.ne'))
  have law x k : start x k=K + (G n) ^ k * (x - K) := by
    induction k with
    | zero => change x=K + (G n) ^ 0 * (x - K); ring
    | succ k ih => change G n * start x k- -F n=_; rw [ih, pow_succ]; nlinarith only [fix]
  have test x i (hi : i≤n) : m i≤cash a f x i ↔ M i≤x := by
    rw [aff]; dsimp [M]; rw [div_le_iff₀ (gp i hi)]; constructor <;> intro h <;> linarith only [h]
  obtain ⟨j, hj, arg⟩ := Finset.exists_max_image (Finset.range (n + 1)) M
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have lim : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have best i (hi : i≤n) : M i≤M j := arg i (Finset.mem_range.mpr (by omega))
  have kn : 0≤K := div_nonneg (neg_nonneg.mpr (neg n le_rfl)) (sub_nonneg.mpr growth.le)
  refine ⟨kn, j, lim, best,
    div_nonneg (sub_nonneg.mpr ((neg j lim).trans (floor j lim))) (gp j lim).le, law, ?_⟩
  intro x; constructor
  · intro live; apply max_le _ ((test x j lim).1 (live 0 j lim))
    by_contra no; have dx : 0<K - x := sub_pos.mpr (lt_of_not_ge no)
    have step := mul_pos (sub_pos.mpr growth) dx
    obtain ⟨k, hk⟩ := exists_nat_gt ((K - m 0) / ((G n - 1) * (K - x)))
    have high := (div_lt_iff₀ step).1 hk
    have big := one_add_mul_le_pow (show -2≤G n - 1 by linarith only [growth]) k
    rw [show 1 + (G n - 1)=G n by ring] at big
    have z := mul_le_mul_of_nonneg_right big dx.le; have paid := live k 0 (Nat.zero_le _)
    change m 0≤start x k at paid; rw [law] at paid; nlinarith only [z, paid, high, dx]
  · intro lo k i hi; apply (test _ i hi).2; rw [law]
    have dx := sub_nonneg.mpr ((le_max_left ..).trans lo)
    have up := mul_le_mul_of_nonneg_right (one_le_pow₀ growth.le (n := k)) dx
    linarith only [up, best i hi, (le_max_right K (M j)).trans lo]

end MathlibExt.GameTheory.SeasonalFranchiseCapital
