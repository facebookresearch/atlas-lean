/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Testing divisibility inside an open interval in unary -/

@[expose] public section
namespace UnaryDivisor

/-- **Cycle once for each input tally.**
The current remainder increments unless that increment reaches the candidate divisor, in
which case it resets to zero. The mathematical use of the scan requires a positive divisor
and an initial remainder below it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(b), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This tally scan supplies a
division-free inner test for the exercise. -/
def residue (d : Nat) : Nat → List Unit → Nat
  | r,[] => r
  | r,_::w => residue d (if r+1=d then 0 else r+1) w

private theorem scan_ok (d r : Nat) (w : List Unit) (hr : r < d) :
    residue d r w = (r+w.length)%d := by
  induction w generalizing r with
  | nil => simpa [residue] using (Nat.mod_eq_of_lt hr).symm
  | cons a w ih =>
    rw [residue]; by_cases eq : r+1=d
    · rw [ite_eq_left eq,ih 0 (by omega)]; simp only [Nat.zero_add,List.length_cons]
      rw [show r+(w.length+1) = w.length+d by omega,Nat.add_mod_right]
    · rw [ite_eq_right eq,ih _ (by omega)]; simp only [List.length_cons]; congr 1; omega

private def candidates (lo hi : Nat) := (List.range hi).filter (fun d => decide (lo<d))

/-- **Try every positive interior candidate, returning a witness and charged work.**
The three numbers are unary words. Test candidates strictly above the lower length and
strictly below the upper length. Return the first exact divisor if present. The second
component budgets a full pass and one dispatch per tested candidate, conservatively charging
all candidates even when the witness search short-circuits. A zero dividend is allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(b), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the unary
interval-factoring exercise at the tally-update level. -/
@[no_expose] def check (num lo hi : List Unit) : Option Nat × Nat :=
  let ds := candidates lo.length hi.length
  (ds.find? (fun d => residue d 0 num == 0),ds.length*(num.length+1))

/-- **Exact open-interval decision with quadratic tally budget.**
The search succeeds precisely if a strictly interior divisor exists. Every witness returned
satisfies both inequalities and divides the dividend. Writing $N$ for the combined number
of input tallies, the charged work is at most $(N+1)^2$. This bounds the stated abstract
updates, not a binary-input factoring algorithm or single-cell head movements.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 17(b), p. 35,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise requests polynomial time
for unary encoding; the finite witness and operation bound here use the explicit counter
model. -/
theorem specification (num lo hi : List Unit) :
    ((check num lo hi).1.isSome = true ↔ ∃ d, lo.length < d ∧ d < hi.length ∧ d ∣ num.length) ∧
    (∀ d, (check num lo hi).1 = some d → lo.length < d ∧ d < hi.length ∧ d ∣ num.length) ∧
    (check num lo hi).2 ≤ (num.length+lo.length+hi.length+1)^2 := by
  let ds := candidates lo.length hi.length
  have mem (d) : d ∈ ds ↔ lo.length < d ∧ d < hi.length := by simp [ds,candidates,and_comm]
  have divides (d) (hd : d ∈ ds) : (residue d 0 num == 0) = true ↔ d ∣ num.length := by
    rw [scan_ok _ _ _ (by have := (mem d).1 hd; omega)]; simp [Nat.dvd_iff_mod_eq_zero]
  constructor
  · change (ds.find? _).isSome = true ↔ _; rw [List.find?_isSome]
    exact ⟨fun ⟨d,hd,h⟩ => ⟨d,(mem d).1 hd |>.1,(mem d).1 hd |>.2,(divides d hd).1 h⟩,
      fun ⟨d,l,u,p⟩ => ⟨d,(mem d).2 ⟨l,u⟩,(divides _ ((mem d).2 ⟨l,u⟩)).2 p⟩⟩
  constructor
  · intro d e; change ds.find? (fun k => residue k 0 num == 0) = some d at e
    have hd := List.mem_of_find?_eq_some e
    have pos := List.find?_some (p := fun k => residue k 0 num == 0) e
    exact ⟨((mem d).1 hd).1,((mem d).1 hd).2,(divides d hd).1 pos⟩
  · have len : ds.length ≤ hi.length := by
      simpa [ds,candidates] using
        List.length_filter_le (fun d => decide (lo.length < d)) (List.range hi.length)
    change ds.length*(num.length+1) ≤ _; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

end UnaryDivisor
