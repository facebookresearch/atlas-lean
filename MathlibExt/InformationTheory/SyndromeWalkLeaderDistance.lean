/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Shortest walks for syndrome decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan asks about linear-code weight and parity-check
decoding. The shortest-walk budget equivalence and repeated-coordinate shortening argument are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SyndromeWalkLeaderDistance
open Finset
variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

/-- **Support obtained by canceling pairs of coordinate flips.** Read a finite walk's
coordinate list. An index is present exactly when it has been toggled an odd number of
times. A second flip at the same coordinate undoes the previous one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan describes parity checks of binary words. This
computes the error support represented by a syndrome walk. -/
def support : List I → Finset I
  | [] => ∅
  | i::p => if i ∈ support p then (support p).erase i else insert i (support p)

/-- **Repeated flips are strictly wasteful.** Suppose each check column in an additive
commutative group cancels with itself, as for binary syndromes. The sum along any flip
list equals the column sum on its reduced support. Its length is at least the reduced
weight, with equality precisely when all coordinate indices in the walk are distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Problem 5.5 asks about a binary parity-check code. This
column-walk cancellation and exact length criterion are derived here. -/
theorem reduce (c : I → G) (two : ∀ i, c i + c i = 0) (p : List I) :
    (∑ i ∈ support p,c i)=(p.map c).sum ∧ (support p).card ≤ p.length ∧
      ((support p).card=p.length ↔ p.Nodup) := by
  have contained (q : List I) : support q ⊆ q.toFinset := by
    induction q with
    | nil => simp [support]
    | cons i q ih => intro j h; rw [List.toFinset_cons]
                     simp only [support] at h; split_ifs at h with m
                     · exact mem_insert_of_mem (ih (mem_of_mem_erase h))
                     · rcases mem_insert.mp h with rfl|z
                       · exact mem_insert_self ..
                       · exact mem_insert_of_mem (ih z)
  have nodup (q : List I) (h : q.Nodup) : support q=q.toFinset := by
    induction q with
    | nil => rfl
    | cons i q ih => obtain ⟨notmem,tail⟩ := List.nodup_cons.mp h
                     simp [support,ih tail,notmem]
  induction p with
  | nil => simp [support]
  | cons i p ih =>
    by_cases m : i ∈ support p
    · have orig : i ∈ p := List.mem_toFinset.mp (contained p m)
      have sum := sum_erase_add (support p) c m
      simp only [support,ite_eq_left m,List.map_cons,List.sum_cons,List.length_cons,
        card_erase_of_mem m]
      refine ⟨by rw [← ih.1,← sum]; have e := two i; abel_nf at e ⊢; grind,by omega,?_⟩
      simp only [List.nodup_cons,orig,not_true_eq_false,false_and,iff_false]; omega
    · simp only [support,ite_eq_right m,sum_insert m,List.map_cons,List.sum_cons,List.length_cons,
        card_insert_of_notMem m,ih.1,Nat.add_le_add_iff_right,Nat.add_right_cancel_iff]
      refine ⟨trivial,ih.2.1,?_⟩; rw [ih.2.2,List.nodup_cons]; constructor
      · intro h; rw [nodup p h] at m; exact ⟨by simpa using m,h⟩
      · exact And.right

omit [DecidableEq I] in
/-- **Hamming-budget decoding is shortest-walk reachability.** For a finite set of
binary coordinate flips with self-canceling check columns, a target syndrome has an error
support of weight at most $b$ iff a walk using at most $b$ columns reaches it from zero.
Every support has a realizing walk listing each coordinate once; conversely pair cancellation
turns any realizing walk into a support within its budget. Unreachable syndromes satisfy
neither side, so no surjectivity is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Problem 5.4 asks about linear codewords and their weights.
The budget equivalence here concerns syndrome cosets and supplies concrete witnesses in both
directions. -/
theorem budget (c : I → G) (two : ∀ i, c i + c i = 0) (z : G) (b : ℕ) :
    (∃ S : Finset I,S.card ≤ b ∧ ∑ i ∈ S,c i=z) ↔
      ∃ p : List I,p.length ≤ b ∧ (p.map c).sum=z := by
  classical
  constructor
  · rintro ⟨S,h,e⟩; refine ⟨S.toList,by simpa using h,?_⟩; simpa using e
  · rintro ⟨p,h,e⟩; obtain ⟨s,le,_⟩ := reduce c two p; exact ⟨_,le.trans h,s.trans e⟩

end MathlibExt.InformationTheory.SyndromeWalkLeaderDistance
