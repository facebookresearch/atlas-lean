/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # An append-only prime stream with rolling divisor residues -/

@[expose] public section
namespace PrimeStream

/-- **Build the proper-divisor table for successive integers from two onward.**
At index $n+2$ the table contains the moduli from two through $n+1$ with their current
residues. To advance the table, increment each residue and reset it to zero on reaching
its modulus. The old index itself becomes a new divisor candidate with residue one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(c), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a register
schedule for producing the requested stream of prime bits. -/
def table : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (n+2,1)::(table n).map (fun (d,r) => (d,if r+1=d then 0 else r+1))

/-- **Append a bit after testing the current residue table for zeroes.**
The prefix starts at index two: zero and one, if included in the indexing convention,
can be prefixed by two false bits. Advancing the computation never changes an old output.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(c), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This supplies the
output discipline used in the exercise's stable-stream criterion. -/
def bitsOut : Nat → List Bool
  | 0 => []
  | n+1 => bitsOut n ++ [(table n).all (fun p => p.2 != 0)]

/-- **All table entries and every emitted bit are correct at every stage.**
With $n$ old candidates, the table records exactly their Euclidean remainders at $n+2$.
Consequently the first $n$ generated outputs agree with primality for two onward. A longer
prefix extending the run retains all these answers. No assumption about runtime on a
particular tape layout or bit-cost arithmetic is made.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(c), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for a Turing machine. This proves the arithmetic and output invariants for the rolling table,
without asserting a head-motion implementation. -/
theorem stream (n : Nat) :
    (∀ d r, (d,r) ∈ table n ↔ 2 ≤ d ∧ d < n+2 ∧ r=(n+2)%d) ∧
    bitsOut n = (List.range n).map (fun j => decide (j+2).Prime) ∧
    ∀ k, (bitsOut (n+k)).take n = bitsOut n := by
  have tab (k d r : Nat) : (d,r) ∈ table k ↔ 2 ≤ d ∧ d<k+2 ∧ r=(k+2)%d := by
    induction k generalizing d r with
    | zero => simp [table]; omega
    | succ k ih =>
      simp only [table,List.mem_cons,List.mem_map,Prod.exists,Prod.mk.injEq,ih]
      have step (a : Nat) (h : 2 ≤ a) : (k+2+1)%a =
          if (k+2)%a+1=a then 0 else (k+2)%a+1 := by
        rw [Nat.add_mod]; have small := Nat.mod_lt (k+2) (by omega : 0<a)
        rw [Nat.mod_eq_of_lt (show 1<a by omega)]; split <;> rename_i e
        · rw [e,Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have fresh : (k+2+1)%(k+2)=1 := by
        rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨a,b,⟨h,u,rfl⟩,rfl,rfl⟩)
        · exact ⟨by omega,by omega,fresh.symm⟩
        · exact ⟨h,by omega,(step _ h).symm⟩
      · rintro ⟨h,lt,rfl⟩; by_cases e : d=k+2
        · subst d; exact Or.inl ⟨rfl,fresh⟩
        · exact Or.inr ⟨d,(k+2)%d,⟨h,by omega,rfl⟩,rfl,(step _ h).symm⟩
  have ok (k : Nat) : (table k).all (fun p => p.2 != 0) = decide (k+2).Prime := by
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true,decide_eq_true_eq,Nat.prime_def_lt']
    constructor
    · intro test; refine ⟨by omega,?_⟩; intro d lo hi dv
      have e := test (d,0) ((tab k d 0).2 ⟨lo,hi,(Nat.mod_eq_zero_of_dvd dv).symm⟩); contradiction
    · rintro ⟨_,prime⟩ ⟨d,r⟩ m; obtain ⟨lo,hi,rfl⟩ := (tab ..).1 m
      simp only [bne_iff_ne,ne_eq]; intro eq; exact prime _ lo hi (Nat.dvd_of_mod_eq_zero eq)
  have out (k : Nat) : bitsOut k=(List.range k).map (fun j => decide (j+2).Prime) := by
    induction k with | zero => rfl | succ k ih => simp [bitsOut,ok,ih,List.range_succ]
  refine ⟨tab n,out n,?_⟩; intro k; simp [out,List.range_add]

end PrimeStream
