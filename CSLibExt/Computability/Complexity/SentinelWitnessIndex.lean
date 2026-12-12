/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Positive binary ranks for all bounded witnesses -/

@[expose] public section
namespace WitnessIndex

/-- **Attach a leading one above the witness bits.**
The list stores the least significant bit first. Appending a sentinel at the high end
retains leading zeros of the witness and assigns one to the empty word. Rank zero is not
used. The representation is designed for length blocks, not lexicographic order within them.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3.2, witness search after equation (6.4), pp. 209–210,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This rank avoids the
blank-padding multiplicity in the witness search bound. -/
def rank : List Bool → Nat
  | [] => 1
  | b::s => 2*rank s + b.toNat

/-- **Decode a positive rank using at most the supplied number of witness bits.**
One is the sentinel and completes decoding immediately. Otherwise discard a low bit and
recurse on the quotient. Reject zero and any rank whose sentinel is outside the budget.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3.2, witness search after equation (6.4), pp. 209–210,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This decoder
implements the bounded search over words in the cited algorithm. -/
def readRank : Nat → Nat → Option (List Bool)
  | 0,j => if j=1 then some [] else none
  | p+1,j => if j=1 then some [] else if j=0 then none else
      (readRank p (j/2)).map ((decide (j%2=1))::·)

private theorem bounds (w : List Bool) : 2^w.length ≤ rank w ∧ rank w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [rank,List.length_cons,pow_succ,Bool.toNat_false,
      Bool.toNat_true] <;> omega

private theorem law (p j : Nat) (w : List Bool) : readRank p j = some w ↔
    w.length ≤ p ∧ rank w=j := by
  induction p generalizing j w with
  | zero => cases w <;> by_cases e : j=1 <;> simp [readRank,rank,e,eq_comm]
  | succ p ih =>
    cases w with
    | nil =>
      by_cases e : j=1
      · subst j; simp [readRank,rank]
      by_cases z : j=0 <;> cases q : readRank p (j/2) <;> simp [readRank,rank,e,z,q,Ne.symm e]
    | cons b s =>
      have pos : 0 < rank s := lt_of_lt_of_le (by positivity) (bounds s).1
      by_cases e : j=1
      · subst j; cases b <;> simp [readRank,rank]; omega
      by_cases z : j=0
      · subst j; cases b <;> simp [readRank,rank]; omega
      simp only [readRank,ite_eq_right e,ite_eq_right z,Option.map_eq_some_iff,ih,
        List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff,rank]
      cases b <;> simp <;> omega

/-- **The accepted witness ranks are exactly one consecutive interval.**
For length budget $p$, decoding finds a word exactly at positive ranks below $2^{p+1}$.
The inverse law recovers precisely the words of length at most $p$, without collisions.
Thus scanning these $2^{p+1}-1$ ranks against any Boolean verifier detects a passing
witness exactly when bounded witness search does.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3.2, witness search after equation (6.4), pp. 209–210,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source scans
variable-length certificates; the exact interval, inverse and count here refine the padded
upper bound. -/
theorem search (p : Nat) (test : List Bool → Bool) :
    (∀ j w, readRank p j=some w ↔ w.length ≤ p ∧ rank w=j) ∧
    (∀ j, (readRank p j).isSome ↔ 0<j ∧ j<2^(p+1)) ∧
    ((∃ j, 0<j ∧ j<2^(p+1) ∧ (readRank p j).any test) ↔ ∃ w, w.length ≤ p ∧ test w) := by
  have interval (n j : Nat) : (readRank n j).isSome ↔ 0<j ∧ j<2^(n+1) := by
    induction n generalizing j with
    | zero => by_cases e : j=1 <;> simp [readRank,e]; omega
    | succ n ih =>
      by_cases o : j=1
      · subst j; simp [readRank]
      by_cases z : j=0
      · subst j; simp [readRank]
      simp only [readRank,ite_eq_right o,ite_eq_right z,Option.isSome_map,ih,pow_succ]; omega
  refine ⟨law p,interval p,?_,?_⟩
  · rintro ⟨j,_,_,h⟩; cases e : readRank p j with
    | none => simp [e] at h
    | some w => exact ⟨w,((law ..).mp e).1,by simpa [e] using h⟩
  · rintro ⟨w,h,t⟩; have e := (law p (rank w) w).2 ⟨h,rfl⟩
    have r := (interval p (rank w)).1 (by simp [e]); exact ⟨_,r.1,r.2,by simp [e,t]⟩

end WitnessIndex
