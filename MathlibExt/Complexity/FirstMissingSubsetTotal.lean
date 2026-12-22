/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Initial gaps in include-or-skip subset totals -/

@[expose] public section
namespace SubsetGap

/-- **A feasible total adds the weights at some subset of positions.**
Skipping or taking a position is allowed even if the same weight occurred earlier.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Example 6.3.3, p. 204 and Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the choice
semantics of SOS in the textbook. -/
def feasible : List Nat → Nat → Prop
  | [],n => n=0
  | a::w,n => feasible w n ∨ ∃ k, feasible w k ∧ n=k+a

/-- **Scan weights until the next one cannot bridge the first uncovered value.**
Start at the bound $b$. Take the weights in list order: while the next weight is at most the
current bound, add it to the bound and continue; stop at the first weight exceeding the bound,
or at the end of the list, and return the current bound. The argument $b$ stands for an
already available interval from zero through $b-1$. Started at 1 on nondecreasing weights, the
result is the first total that is not a sum of a subset of the weights (`leastGap`); for other
inputs it need not be.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Example 6.3.3, p. 204 and Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is an interval
optimization of the given skip-or-take process. -/
def scan (b : Nat) : List Nat → Nat
  | [] => b | a::w => if a≤b then scan (b+a) w else b

/-- **The scan gives the least unattainable total of a sorted list of natural weights.**
A scanned prefix covers all totals below the current threshold. If a new weight exceeds
that threshold, all later weights do too, and cannot fill the missing total. With equal
or zero weights witnesses need not be unique. An empty input yields first gap one.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Example 6.3.3, p. 204 and Algorithm SOS, p. 212,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book asks about
feasibility at one target. The sharp first-gap statement here is for the complete range of
targets on nondecreasing inputs. -/
theorem leastGap (w : List Nat) (sorted : w.Pairwise (· ≤ ·)) :
    (∀ n < scan 1 w, feasible w n) ∧ ¬feasible w (scan 1 w) := by
  let ok (u : List Nat) (b n : Nat) := ∃ i<b, ∃ j, feasible u j ∧ n=i+j
  have zero (u : List Nat) : feasible u 0 := by induction u <;> simp_all [feasible]
  have large (a : Nat) (u : List Nat) (le : ∀ j ∈ u, a≤j) (n : Nat) (h : feasible u n) :
      n=0 ∨ a≤n := by
    induction u generalizing n with
    | nil => exact Or.inl h
    | cons c u ih => rcases h with h|⟨j,h,rfl⟩
                     · exact ih (fun j m => le j (by simp [m])) _ h
                     · exact Or.inr ((le c (by simp)).trans (by omega))
  have aux (u : List Nat) (h : u.Pairwise (· ≤ ·)) (b : Nat) (pos : 0<b) :
      (∀ n < scan b u, ok u b n) ∧ ¬ok u b (scan b u) := by
    induction u generalizing b with
    | nil => simp [scan,ok,feasible]
    | cons a u ih =>
      obtain ⟨all,hs⟩ := List.pairwise_cons.mp h; by_cases hi : a≤b
      · have combine (n : Nat) : ok (a::u) b n ↔ ok u (b+a) n := by
          constructor
          · rintro ⟨i,ib,j,hj,eq⟩; rcases hj with fj|⟨k,fk,e⟩
            · exact ⟨i,by omega,j,fj,eq⟩
            · exact ⟨i+a,by omega,k,fk,by omega⟩
          · rintro ⟨i,ib,j,hj,eq⟩; by_cases sm : i<b
            · exact ⟨i,sm,j,Or.inl hj,eq⟩
            · exact ⟨i-a,by omega,j+a,Or.inr ⟨j,hj,rfl⟩,by omega⟩
        simpa only [scan,ite_eq_left hi,combine] using ih hs (b+a) (by omega)
      · simp only [scan,ite_eq_right hi]; constructor
        · intro n nlt; exact ⟨n,nlt,0,zero _,by omega⟩
        · rintro ⟨i,ib,j,fj,eq⟩; have := large a (a::u) (by simpa using all) _ fj; omega
  simpa [ok] using aux w sorted 1 (by decide)

end SubsetGap
