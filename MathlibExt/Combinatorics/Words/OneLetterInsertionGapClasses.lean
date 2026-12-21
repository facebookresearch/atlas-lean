/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Equal outputs at different single-symbol insertion gaps -/

@[expose] public section
namespace GapInsertion

-- Insertion of the letter `a` at gap `i`; on legal gaps it agrees with `List.insertIdx`
-- (`put_eq_insertIdx`), which the public statements use.
private def put {A : Type*} (a : A) : List A → Nat → List A
  | [],_ => [a] | b::w,0 => a::b::w | b::w,i+1 => b::put a w i

private theorem put_eq_insertIdx {A : Type*} (a : A) (w : List A) (i : Nat) (h : i ≤ w.length) :
    put a w i = w.insertIdx i a := by
  induction w generalizing i with
  | nil => obtain rfl : i = 0 := by simpa using h
           rfl
  | cons b w ih => cases i with
    | zero => rfl
    | succ i => rw [put, List.insertIdx_succ_cons, ih i (by simpa using h)]

/-- **Enumerate distinct insertion outputs without generating duplicate positions.**
Keep an initial insertion or move it past the current letter. If the letter matches,
the initial insertion is dropped, since it already occurs in the moved list.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, subsequence by deletion, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The cited section supplies only the definition of a subsequence by deletion; this duplicate-free
enumeration is defined here. -/
def images {A : Type*} [DecidableEq A] (a : A) : List A → List (List A)
  | [] => [[a]]
  | b::w => (if a=b then [] else [a::b::w]) ++ (images a w).map (b::·)

/-- **Two insertion gaps coincide in output exactly across an uninterrupted run of the letter.**
For ordered legal gaps $i,j$, equality requires every symbol in the intervening slice
to equal the inserted symbol. The duplicate-free enumeration contains exactly the legal
outputs, and its length is one plus the number of nonmatching letters.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, subsequence by deletion, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The cited section supplies only the definition of a subsequence by deletion; the gap classification,
the count $1+|\{b\in w : b\ne a\}|$ and the duplicate-free enumeration are derived here. -/
theorem gaps {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    (∀ i j, i≤j → j≤w.length → (w.insertIdx i a=w.insertIdx j a ↔
      ∀ b ∈ (w.drop i).take (j-i), b=a)) ∧ (images a w).Nodup ∧
    (images a w).length=1+w.countP (·!=a) ∧
    ∀ z, z ∈ images a w ↔ ∃ i≤w.length, w.insertIdx i a=z := by
  have slide (s : List A) (j : Nat) (h : j≤s.length) :
      a::s=put a s j ↔ ∀ b ∈ s.take j, b=a := by
    induction s generalizing j with
    | nil => simp_all [put]
    | cons c s ih => cases j with
      | zero => simp [put]
      | succ j => have le : j≤s.length := by simpa using h
                  by_cases e : a=c <;> simp_all [put,eq_comm]; grind
  have eqs (s : List A) (i j : Nat) (ord : i≤j) (lim : j≤s.length) : put a s i=put a s j ↔
      ∀ b ∈ (s.drop i).take (j-i), b=a := by
    induction s generalizing i j with
    | nil => simp_all [put]
    | cons c s ih => cases i with
      | zero => simpa [put] using slide (c::s) j lim
      | succ i => cases j with
        | zero => omega
        | succ j => simpa [put] using ih i j (by omega) (by simpa using lim)
  have contents (s : List A) : (images a s).Nodup ∧ (images a s).length=1+s.countP (·!=a) ∧
      ∀ z, z ∈ images a s ↔ ∃ i≤s.length, put a s i=z := by
    induction s with
    | nil => simp [images,put,eq_comm]
    | cons c s ih =>
      obtain ⟨dn,sz,mem⟩ := ih
      have occupied : a::s ∈ images a s := (mem _).2 ⟨0,by omega,by cases s <;> rfl⟩
      refine ⟨?_,?_,?_⟩
      · have d := dn.map (List.cons_injective (a:=c))
        by_cases e : a=c
        · simpa only [images,ite_eq_left e,List.nil_append] using d
        · simp [images,e,d,Ne.symm e]
      · by_cases e : a=c
        · subst c; simp [images,sz]
        · simp [images,e,sz,Ne.symm e]; omega
      · have liftGap (v : List A) (hv : v ∈ images a s) :
            ∃ i≤(c::s).length, put a (c::s) i=c::v := by
          obtain ⟨i,le,eq⟩ := (mem _).1 hv; exact ⟨i+1,by simp [le],by simp [put,eq]⟩
        intro z; constructor
        · intro hz; rw [images,List.mem_append] at hz
          rcases hz with initial|later
          · by_cases e : a=c <;> simp [e] at initial
            exact ⟨0,by omega,initial.symm⟩
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp later; exact liftGap v hv
        · rintro ⟨i,le,rfl⟩; rw [images,List.mem_append]; cases i with
          | zero => by_cases e : a=c
                    · right; rw [put,e]; exact List.mem_map.mpr ⟨_,e ▸ occupied,rfl⟩
                    · left; simp [e,put]
          | succ i => right; exact List.mem_map.mpr ⟨_,(mem _).2 ⟨i,by simpa using le,rfl⟩,rfl⟩
  refine ⟨fun i j ij jl => ?_, (contents w).1, (contents w).2.1, fun z => ?_⟩
  · rw [← put_eq_insertIdx a w i (by omega), ← put_eq_insertIdx a w j jl]; exact eqs w i j ij jl
  · rw [(contents w).2.2 z]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, (put_eq_insertIdx a w i hi) ▸ e⟩,
      fun ⟨i, hi, e⟩ => ⟨i, hi, (put_eq_insertIdx a w i hi).symm ▸ e⟩⟩

/-- **The first representative of a gap class is initial or follows a nonmatching symbol.**
A gap is earliest for its output when no smaller insertion index gives the same list.
This test needs only the predecessor of that gap, not all the previous outputs.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.10, subsequence by deletion, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The cited section supplies only the definition of a subsequence by deletion; the earliest-gap test
is derived here. -/
theorem earliest {A : Type*} (a : A) (w : List A) (j : Nat) (lim : j ≤ w.length) :
    (∀ i<j, w.insertIdx i a≠w.insertIdx j a) ↔ j=0 ∨ w[j-1]?≠some a := by
  have bridge : (∀ i<j, w.insertIdx i a≠w.insertIdx j a) ↔ (∀ i<j, put a w i≠put a w j) := by
    refine forall₂_congr fun i hi => ?_
    rw [put_eq_insertIdx a w i (by omega), put_eq_insertIdx a w j lim]
  rw [bridge]
  clear bridge
  have init (v : List A) : put a v 0=a::v := by cases v <;> rfl
  induction w generalizing j with
  | nil => have e : j=0 := by simpa using lim
           simp [e]
  | cons b w ih => cases j with
    | zero => simp
    | succ j => cases j with
      | zero => simp [put,init,eq_comm]
      | succ k =>
        have le : k+1≤w.length := by simpa using lim
        have tail := ih (k+1) le
        simp only [Nat.add_one_ne_zero, false_or, Nat.add_sub_cancel,List.getElem?_cons_succ]
        constructor
        · intro h
          apply tail.mp (fun i hi eq => h (i+1) (by omega) (congrArg (b::·) eq)) |>.resolve_left
          omega
        · intro bound i hi eq; have old := tail.mpr (Or.inr bound); cases i with
          | zero => have e := List.cons.inj eq; apply old 0 (by omega)
                    rw [init,e.1]; simpa only [←e.1] using e.2
          | succ i => exact old i (by omega) (List.cons.inj eq).2

end GapInsertion
