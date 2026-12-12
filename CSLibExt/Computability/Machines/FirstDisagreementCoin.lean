/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A finite observation of a bias-digit comparator -/

@[expose] public section
namespace PrefixCoin

/-- **Compare successive fair bits with the chosen bias digits.**
Emit true at the first position where the random bit is zero and the bias bit one, and false
for the reverse mismatch. If a word ends first, return no verdict. Also return the number
of compared pairs, including a decisive mismatch.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, p. 124, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
finite-horizon version uses the comparison in the source proof. -/
def compare : List Bool → List Bool → Option Bool × Nat
  | p::ps,b::bs => if p=b then let r := compare ps bs; (r.1,1+r.2) else (some p,1)
  | _,_ => (none,0)

/-- **Enumerate the full fair-coin prefix space without identifying equal outcomes.**
At length zero there is one tape, the empty list. At each new position take first the zero
branch and then the one branch, so repetitions of an output count as separate trials.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, p. 124, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
enumeration supplies the exact finite counting interpretation. -/
def tapes : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (tapes k).map (false::·) ++ (tapes k).map (true::·)

private theorem size (k : Nat) : (tapes k).length = 2^k := by
  induction k with | zero => rfl | succ k ih => simp [tapes,ih,pow_succ]; omega
private def tally (s : List Bool) (o : Option Bool) :=
  ((tapes s.length).map fun w => (compare s w).1).count o
private def spent (s : List Bool) := ((tapes s.length).map fun w => (compare s w).2).sum
private theorem step (b : Bool) (s : List Bool) (o : Option Bool) :
    tally (b::s) o = tally s o + if some b=o then 2^s.length else 0 := by
  cases b <;> simp [tally,tapes,compare,List.map_map,Function.comp_def,
    List.count_replicate,size,Nat.add_comm]
private theorem cost (b : Bool) (s : List Bool) : spent (b::s) = 2*(2^s.length)+spent s := by
  have split : ((tapes s.length).map fun w => 1+(compare s w).2).sum = 2^s.length+spent s := by
    simp [spent,size]
  cases b <;> simp [spent,tapes,compare,List.map_map,Function.comp_def,split,size] at * <;> omega

/-- **Exact heads, tails, undecided tapes and total comparisons.**
For a bias prefix of length $k$ and big-endian value $v$, there are $v$ heads outcomes,
$2^k-v-1$ tails outcomes and exactly one undecided tape. The total comparison count on
all $2^k$ tapes is $2(2^k-1)$, so the mean is less than two even at finite horizon.
No condition on the unobserved digits of the bias enters this identity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemma 7.14, p. 124, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
infinite proof gives the continuation probability at each digit; these exact finite prefix
counts are proved here. -/
theorem law (s : List Bool) :
    let v := s.foldl (fun x b => 2*x+b.toNat) 0
    let out := (tapes s.length).map fun w => (compare s w).1
    out.count (some true) = v ∧ out.count (some false)+v+1 = 2^s.length ∧
      out.count none = 1 ∧
      ((tapes s.length).map fun w => (compare s w).2).sum = 2*(2^s.length-1) := by
  let val : List Bool → Nat := fun w => w.foldl (fun x b => 2*x+b.toNat) 0
  have affine (w : List Bool) (a : Nat) :
      w.foldl (fun x b => 2*x+b.toNat) a = a*2^w.length+val w := by
    induction w generalizing a with
    | nil => simp [val]
    | cons b w ih =>
      change w.foldl _ (2*a+b.toNat) = a*2^(w.length+1)+w.foldl _ (2*0+b.toNat)
      rw [ih,ih (2*0+b.toNat),pow_succ]; ring
  change tally s (some true) = val s ∧ tally s (some false)+val s+1 = 2^s.length ∧
    tally s none = 1 ∧ spent s = 2*(2^s.length-1)
  induction s with
  | nil => decide
  | cons b s ih =>
    have v : val (b::s) = b.toNat*2^s.length+val s := by simpa [val] using affine s b.toNat
    obtain ⟨hh,tt,nn,cc⟩ := ih; have pos : 0 < 2^s.length := by positivity
    cases b <;> simp [step,cost,v,hh,nn,cc,pow_succ] <;> omega

end PrefixCoin
