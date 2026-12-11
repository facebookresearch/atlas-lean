/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private def pathAt (bits : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => bits k :: pathAt bits k
private def progress (bits : ℕ → Bool) : List Bool → ℤ
  | [] => 0
  | b::w => if b::w = pathAt bits (w.length+1) then progress bits w + 1 else progress bits w - 1
private lemma path_len (bits : ℕ → Bool) (k : ℕ) : (pathAt bits k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [pathAt,ih]
private lemma score_path (bits : ℕ → Bool) (k : ℕ) : progress bits (pathAt bits k) = k := by
  induction k with | zero => rfl | succ k ih => simp [pathAt,progress,path_len,ih]
private lemma prefixPath (bits : ℕ → Bool) {h k : ℕ} (le : h ≤ k) :
    (pathAt bits h).reverse <+: (pathAt bits k).reverse := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; rfl
  | succ k ih => rcases (show h=k+1 ∨ h ≤ k by omega) with rfl|l
                 · rfl
                 · exact (ih l).trans (by simp [pathAt])
private lemma decodePath (bits : ℕ → Bool) (h : ℕ) (w : List Bool) (enough : h ≤ progress bits w) :
    (pathAt bits h).reverse <+: w.reverse := by
  induction w with
  | nil => simp [progress] at enough; simp [enough,pathAt]
  | cons b w ih =>
    by_cases ok : b::w = pathAt bits (w.length+1)
    · rw [ok,score_path] at enough; rw [ok]; exact prefixPath bits (by exact_mod_cast enough)
    · have e : progress bits (b::w) = progress bits w-1 := by simp [progress,ok]
      exact (ih (by omega)).trans (by simp)

/-- **Backtracking recovers the target prefix despite navigation errors.**
Fix any infinite target bit path in a binary search tree, and a target prefix length $h$.
Start at the root and take $T$ steps, each appending a branch bit or moving to the parent
(the root is its own parent). On the target path a correct step descends along its next
bit; off it a correct step ascends. If $2e+h\le T$, where $e$ is the number of incorrect
steps, the final address starts with the target's first $h$ bits. Addresses in the run
store their most recent branch first. For first-difference search the target bits name
the nested halves containing the first unequal position; additional bits extend its leaf.

Source: A. Rao and A. Yehudayoff, [*Communication
Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf), 2016-02-22 author
draft, Exercise 3.2(2), p. 51, asks for a correct-choice excess criterion in the
first-difference protocol. The deterministic bound for arbitrary target paths and the stated
root/backtracking convention is proved here. -/
theorem backtracking_first_difference (bits : ℕ → Bool) (h T : ℕ) (w : ℕ → List Bool)
    (start : w 0 = [])
    (move : ∀ i < T, w (i + 1) = (w i).tail ∨ ∃ b, w (i + 1) = b :: w i) :
    let target := fun k => (List.range k).map bits
    let good := fun i => if (w i).reverse = target (w i).length then
      w (i + 1) = bits (w i).length :: w i else w (i + 1) = (w i).tail
    2*((range T).filter fun i => ¬good i).card + h ≤ T → target h <+: (w T).reverse := by
  classical
  intro target good budget
  have rev k : (pathAt bits k).reverse = target k := by
    induction k with | zero => rfl | succ k ih => simp [pathAt,ih,target,List.range_succ]
  have on (i) : (w i).reverse = target (w i).length ↔ w i = pathAt bits (w i).length := by
    rw [← rev]; exact List.reverse_inj
  have step i (hi : i < T) : progress bits (w i) + (if good i then 1 else -1) ≤
      progress bits (w (i + 1)) := by
    by_cases ok : w i = pathAt bits (w i).length
    · have yes := (on i).mpr ok
      by_cases right : w (i + 1) = bits (w i).length :: w i
      · have correct : good i := by simp [good,yes,right]
        have child : w (i + 1) = pathAt bits ((w i).length+1) := by
          rw [right]; exact congrArg (List.cons _) ok
        have atNode : progress bits (w i) = (w i).length := by
          calc _ = progress bits (pathAt bits (w i).length) := congrArg (progress bits) ok
               _ = _ := score_path ..
        rw [ite_eq_left correct,child,score_path,atNode]; omega
      · have wrong : ¬good i := by simp [good,yes,right]
        rw [ite_eq_right wrong]; rcases move i hi with m|⟨b,m⟩ <;> rw [m]
        · cases e : w i with | nil => simp [progress] | cons a v => simp [progress]; split <;> omega
        · simp [progress]; split <;> omega
    · have no := mt (on i).mp ok
      have back (v : List Bool) (off : v ≠ pathAt bits v.length) :
          progress bits v + 1 = progress bits v.tail := by
        cases v with
        | nil => simp [pathAt] at off
        | cons a u => change a::u ≠ pathAt bits (u.length+1) at off; simp [progress,off]
      rcases move i hi with m|⟨b,m⟩
      · have correct : good i := by simpa [good,no] using m
        rw [ite_eq_left correct,m]; exact (back _ ok).le
      · have diff : b :: w i ≠ (w i).tail := by
          intro eq; have len := congrArg List.length eq; simp at len; omega
        have wrong : ¬good i := by simp [good,no,m,diff]
        rw [ite_eq_right wrong,m,progress]; split <;> omega
  have account j (hj : j ≤ T) : (j:ℤ) - 2*((((range j).filter fun i => ¬good i).card):ℤ) ≤
      progress bits (w j) := by
    induction j with
    | zero => simp [start,progress]
    | succ j ih => have prev := ih (by omega); have now := step j (by omega)
                   by_cases g : good j <;> simp [range_add_one,filter_insert,g] at now ⊢ <;> omega
  rw [← rev]; apply decodePath; have := account T le_rfl; omega

end MathlibExt.Computability.CommunicationComplexity
