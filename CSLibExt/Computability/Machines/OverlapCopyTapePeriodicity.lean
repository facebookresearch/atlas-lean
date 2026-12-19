/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Overlapping copy operations on an integer-addressed tape -/

@[expose] public section
namespace CopyTape

/-- **A forward copy reads from the current tape before writing the displaced cell.**
Source positions increase from $a$ through $a+n-1$. The displacement is measured in
cells; one update denotes a read and write, not the running time of a head traversal.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape cells, reads and writes. Defined here. -/
def forward {A : Type*} (a : Int) (d : Nat) : Nat → (Int → A) → Int → A
  | 0,s => s
  | n+1,s => let v := forward a d n s; Function.update v (a+n+d) (v (a+n))

/-- **A backward copy writes the same cells in decreasing order of source address.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
writes to tape cells. Defined here. -/
def backward {A : Type*} (a : Int) (d : Nat) : Nat → (Int → A) → Int → A
  | 0,s => s
  | n+1,s => backward a d n (Function.update s (a+n+d) (s (a+n)))

/-- **Forward overlap repeats a prefix; backward overlap always preserves the snapshot.**
For a positive rightward displacement $d$, destination offset $i<n$ receives the old
symbol at offset $i$ in the backward pass and the old symbol at $i$ modulo $d$ in the
forward pass. The copies agree exactly when the original source block has period $d$;
this is vacuous for nonoverlapping blocks. Outside the destination neither pass changes
any cell, including when the length is zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3, and doubly-infinite tapes, p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the linear tape model and cell updates. Proved here. -/
theorem snapshot {A : Type*} (s : Int → A) (a : Int) (n d : Nat) (pos : 0 < d) :
    (∀ i < n,forward a d n s (a+d+i)=s (a+((i%d : Nat) : Int)) ∧
      backward a d n s (a+d+i)=s (a+i)) ∧
    (∀ x,x<a+d ∨ a+d+n≤x → forward a d n s x=s x ∧ backward a d n s x=s x) ∧
    (forward a d n s=backward a d n s ↔ ∀ i,i+d<n → s (a+i)=s (a+(i+d : Nat))) := by
  have outside (n : Nat) (v : Int → A) (x : Int) (h : x<a+d ∨ a+d+n≤x) :
      forward a d n v x=v x ∧ backward a d n v x=v x := by
    induction n generalizing v with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have ne : x≠a+n+d := by omega
      have hi : x<a+d ∨ a+d+n≤x := by omega
      simp only [forward,backward,Function.update_of_ne ne,(ih v hi).1,(ih _ hi).2,and_self]
  have inside (n : Nat) (v : Int → A) (i : Nat) (h : i<n) :
      forward a d n v (a+d+i)=v (a+((i%d : Nat) : Int)) ∧ backward a d n v (a+d+i)=v (a+i) := by
    induction n generalizing v i with
    | zero => omega
    | succ n ih =>
      have old : ∀ j : Nat,j<n → forward a d n v (a+d+j)=v (a+((j%d : Nat) : Int)) :=
        fun j hj => (ih v j hj).1
      by_cases e : i=n
      · subst i; have src : forward a d n v (a+n)=v (a+((n%d : Nat) : Int)) := by
          by_cases lt : n<d
          · rw [Nat.mod_eq_of_lt lt]; exact (outside _ _ _ (Or.inl (by omega))).1
          · let j := n-d; have ltj : j<n := by dsimp [j]; omega
            have sum : j+d=n := by dsimp [j]; omega
            have mod : j%d=n%d := by rw [←sum,Nat.add_mod_right]
            have idx : a+d+j=a+n := by omega
            simpa only [idx,mod] using old j ltj
        have addr : a+d+n=a+n+d := by omega
        refine ⟨by simp only [forward,addr,Function.update_self,src],?_⟩
        rw [backward,(outside n _ _ (Or.inr (by omega))).2,addr,Function.update_self]
      · have less : i<n := by omega
        have dst : a+d+i≠a+n+d := by omega
        have src : a+i≠a+n+d := by omega
        simp only [forward,backward,Function.update_of_ne dst,(ih v i less).1,(ih _ i less).2,
          Function.update_of_ne src,true_and]
  refine ⟨inside n s,outside n s,?_⟩; constructor
  · intro eq i hi; have lo := inside n s i (by omega); have big := inside n s (i+d) hi
    rw [eq] at lo big; rw [Nat.add_mod_right] at big
    exact lo.2.symm.trans (lo.1.trans (big.1.symm.trans big.2))
  · intro period; funext x; by_cases h : x<a+d ∨ a+d+n≤x
    · exact (outside _ _ _ h).1.trans (outside _ _ _ h).2.symm
    · let i := (x-(a+d)).toNat; have addr : a+d+i=x := by dsimp [i]; omega
      have hi : i<n := by dsimp [i]; omega
      have rep (k : Nat) (lt : k<n) : s (a+((k%d : Nat) : Int))=s (a+k) := by
        induction k using Nat.strong_induction_on with
        | ind k ih => by_cases small : k<d; · rw [Nat.mod_eq_of_lt small]
                      have sum : k-d+d=k := by omega
                      have mod : k%d=(k-d)%d := by conv_lhs => rw [←sum,Nat.add_mod_right]
                      rw [mod,ih _ (by omega) (by omega)]
                      simpa only [sum] using period (k-d) (by omega)
      have v := inside n s i hi; rw [←addr]; exact v.1.trans ((rep _ hi).trans v.2.symm)

end CopyTape
