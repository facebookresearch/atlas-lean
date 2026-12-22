/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Payoff propagation under noisy reciprocal copying -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReciprocalCopyErrors

/-- **One round of reciprocal copying with errors.** Each binary player copies the other
player's last action, reversing it with respective probability $e$ or $f$. The two errors
are independent of each other and of the previous joint state. The table $P$ contains the
four previous state masses, with the first player's action indexing its row. Both choices
use the old actions; they are not sequential responses to the newly realized actions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.2, p. 130, describes tit-for-tat.
The independent two-sided error transition is defined here. -/
def step (e f : ℝ) (P : Bool → Bool → ℝ) (x y : Bool) :=
  ∑ a,∑ b, P a b * (if x=b then 1 - e else e) * (if y=a then 1 - f else f)

private def sign (x : Bool) : ℝ := if x then 1 else -1
private def cell (M X Y C : ℝ) (a b : Bool) :=
  (M + sign a * X + sign b * Y + sign a * sign b * C) / 4

private theorem update (e f M X Y C : ℝ) : step e f (cell M X Y C) =
    cell M ((1 - 2 * e) * Y) ((1 - 2 * f) * X) ((1 - 2 * e) * (1 - 2 * f) * C) := by
  funext a b; cases a <;> cases b <;> simp [step, cell, sign] <;> ring

/-- **Exact law after any number of noisy copying rounds.** Code actions zero and one as
$-1,+1$. Let $X,Y$ be the initial means of the two signs and $C$ the mean of their product,
with total initial probability one. Put $u=1-2e$, $v=1-2f$ and $d=uv$. After $2k$ rounds
the means are $d^k X,d^kY$; after $2k+1$ rounds they are $u d^kY,v d^kX$. At time $t$ the
product moment is $d^t C$, so disagreement has probability $(1-d^t C)/2$. For signs $a,b$,
the joint mass is one quarter of $1+aX_t+bY_t+abC_t$. The formulas allow a correlated
initial law, unequal noise rates and deterministic endpoint rates; they do not assert Nash
optimality. For initial mass other than one, replace the constant one by that total mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.2, p. 130, prescribes copying
a previous action. The finite-time joint law with copying errors is proved here. -/
theorem evolution (P : Bool → Bool → ℝ) (e f : ℝ) :
    let sign := fun x : Bool => if x then (1 : ℝ) else -1
    let cell := fun M X Y C : ℝ => fun a b =>
      (M + sign a * X + sign b * Y + sign a * sign b * C) / 4
    let M := ∑ i,∑ j, P i j; let X := ∑ i,∑ j, sign i * P i j
    let Y := ∑ i,∑ j, sign j * P i j; let C := ∑ i,∑ j, sign i * sign j * P i j
    let u := 1 - 2 * e; let v := 1 - 2 * f; let d := u * v
    (∀ k, (step e f)^[2 * k] P = cell M (d ^ k * X) (d ^ k * Y) (d ^ (2 * k) * C)) ∧
      (∀ k, (step e f)^[2 * k + 1] P =
                cell M (u * (d ^ k * Y)) (v * (d ^ k * X)) (d ^ (2 * k + 1) * C)) ∧
      ∀ t, let Q := (step e f)^[t] P
        Q true false + Q false true=(M - d ^ t * C) / 2 := by
  dsimp only
  change (let M := ∑ i,∑ j, P i j; let X := ∑ i,∑ j, sign i * P i j
          let Y := ∑ i,∑ j, sign j * P i j; let C := ∑ i,∑ j, sign i * sign j * P i j
          let u := 1 - 2 * e; let v := 1 - 2 * f; let d := u * v
          (∀ k, (step e f)^[2 * k] P = cell M (d ^ k * X) (d ^ k * Y) (d ^ (2 * k) * C)) ∧
            (∀ k, (step e f)^[2 * k + 1] P =
                cell M (u * (d ^ k * Y)) (v * (d ^ k * X)) (d ^ (2 * k + 1) * C)) ∧
            ∀ t, let Q := (step e f)^[t] P
              Q true false + Q false true=(M - d ^ t * C) / 2)
  intro M X Y C u v d
  have start : P=cell M X Y C := by
    funext a b; cases a <;> cases b <;> simp [M, X, Y, C, cell, sign] <;> ring
  have even (k : ℕ) : (step e f)^[2 * k] P = cell M (d ^ k * X) (d ^ k * Y) (d ^ (2 * k) * C) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [Nat.mul_succ]; simp only [Function.iterate_succ_apply', ih, update]
      dsimp only [d, u, v]; congr 1 <;> ring
  have odd (k) : (step e f)^[2 * k + 1] P =
                cell M (u * (d ^ k * Y)) (v * (d ^ k * X)) (d ^ (2 * k + 1) * C) := by
    rw [Function.iterate_succ_apply', even, update]; dsimp only [d, u, v]; congr 1; ring
  refine ⟨even, odd, ?_⟩; intro t; rcases Nat.mod_two_eq_zero_or_one t with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, t=2 * k := ⟨t / 2, by omega⟩; rw [even]; dsimp [cell, sign]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, t=2 * k + 1 := ⟨t / 2, by omega⟩; rw [odd]; dsimp [cell, sign]; ring

end MathlibExt.GameTheory.ReciprocalCopyErrors
