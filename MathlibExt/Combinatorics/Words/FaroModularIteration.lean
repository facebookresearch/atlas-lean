/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Modular position dynamics of the perfect out-shuffle -/

@[expose] public section
namespace FaroAddress

/-- **Interleave the halves starting with the top card of the first half.**
At each paired step emit one card from each half, preserving both internal orders. When
one list ends append what remains of the other; the position theorem uses equal halves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 15, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the alternating interleaving in the exercise, grouped in pairs of cards. -/
def weave {A : Type*} : List A → List A → List A
  | [],v => v | a::u,[] => a::u | a::u,b::v => a::b::weave u v

/-- **Send an original position to its location after shuffling two equal halves.**
Use zero-based positions. For a half of size $m$, cards from the first half go to even
positions and the corresponding cards from the second half to odd positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 15, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the forward position map of the equal-half interleaving. -/
def dest (m i : Nat) := if i<m then 2*i else 2*(i-m)+1

/-- **Iteration acts by powers of two modulo deck size minus one, except on the final card.**
Take two lists of the same positive length $m$ with $m$ at least two. Weaving places every
card at its indicated destination. The last card stays put, and every smaller position
evolves by modular doubling. Thus after $k$ shuffles the entire position map is the
identity exactly when $2^k$ has residue one modulo $2m-1$. Repeated card values do not
identify positions: the criterion refers to the permutation of indices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 15, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source gives the faro recursion. The iteration law and return criterion for this
out-shuffle convention are derived here. -/
theorem iterate {A : Type*} (u v : List A) (m k : Nat) (hu : u.length = m) (hv : v.length = m)
    (hm : 2 ≤ m) :
    (∀ i, i<2*m → (weave u v)[dest m i]?=(u++v)[i]?) ∧
    (dest m)^[k] (2*m-1)=2*m-1 ∧
    (∀ i, i<2*m-1 → (dest m)^[k] i=(2^k*i)%(2*m-1)) ∧
    ((∀ i, i<2*m → (dest m)^[k] i=i) ↔ 2^k%(2*m-1)=1) := by
  let d := 2*m-1
  have pairs (x y : List A) (h : x.length=y.length) (i : Nat) (hi : i<x.length) :
      (weave x y)[2*i]?=x[i]? ∧ (weave x y)[2*i+1]?=y[i]? := by
    induction x generalizing y i with
    | nil => simp at hi
    | cons a x ih => cases y with
      | nil => simp at h
      | cons b y => cases i with
        | zero => simp [weave]
        | succ i =>
          have sub := ih y (by simpa using h) i (by simpa using hi)
          simpa [weave,Nat.mul_succ,Nat.add_assoc] using sub
  have pos : 1<d := by dsimp [d]; omega
  have one (i : Nat) (hi : i<d) : dest m i=(2*i)%d := by
    by_cases h : i<m
    · simp [dest,h,Nat.mod_eq_of_lt (show 2*i<d by dsimp [d] at *; omega)]
    · have e : 2*i=d+(2*(i-m)+1) := by dsimp [d]; omega
      have small : 2*(i-m)+1<d := by dsimp [d] at *; omega
      simp [dest,h,e,Nat.add_mod_left,Nat.mod_eq_of_lt small]
  have loop (n i : Nat) (hi : i<d) : (dest m)^[n] i=(2^n*i)%d := by
    induction n with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ n ih => rw [Function.iterate_succ_apply',ih,one _ (Nat.mod_lt _ (by omega)),
                        Nat.mul_mod_mod,pow_succ']; congr 1; ring
  have fixed (n : Nat) : (dest m)^[n] d=d := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; unfold dest d; split <;> omega
  refine ⟨?_,fixed k,loop k,?_,?_⟩
  · intro i hi; by_cases top : i<m
    · simpa [dest,top,List.getElem?_append,hu] using (pairs u v (by omega) i (by omega)).1
    · have z := (pairs u v (by omega) (i-m) (by omega)).2
      simpa [dest,top,List.getElem?_append,hu] using z
  · intro h; have t := h 1 (by omega); rw [loop k 1 pos] at t; simpa [d] using t
  · intro h i hi; by_cases last : i=d
    · subst i; exact fixed _
    · have b : i<d := by dsimp [d] at *; omega
      rw [loop _ _ b,Nat.mul_mod]; change 2^k%d=1 at h
      rw [h,Nat.mod_eq_of_lt b,one_mul,Nat.mod_eq_of_lt b]

end FaroAddress
