/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Charging expected communication to the visited protocol nodes -/

@[expose] public section
namespace ActiveMass
open MathlibExt.Computability.CommunicationComplexity

/-- **Aggregate an input-dependent charge with nonnegative integer sample weights.**
Each entry records an input pair, with both components possibly correlated, and its mass, a
natural number; the charge is natural-number valued too. Repeated entries add their weights.
When the total mass is positive, dividing by it over the rationals or reals gives an
expectation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, pp. 221–222 and §12.5, average-case protocols, p. 230,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the unnormalized finite version
of the average protocol-cost definition. -/
def sumCost {X Y : Type*} (s : List ((X × Y) × Nat)) (f : X × Y → Nat) :=
  (s.map (fun p => p.2*f p.1)).sum

/-- **Charge each internal node the weight still active there, up to a chosen depth.**
The sample is a list of input pairs with nonnegative integer weights. A leaf costs nothing. At
each speaking node partition the surviving sample list by the announced bit and recurse on the
corresponding child. The partition uses the row for a
row-speaker node and the column for a column-speaker node; empty branches contribute zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, pp. 221–222 and §12.5, average-case protocols, p. 230,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This computes a truncated weighted
transcript cost by tree traversal. -/
def debit {X Y : Type*} : Nat → Protocol X Y → List ((X × Y) × Nat) → Nat
  | 0,_,_ | _+1,.output _,_ => 0
  | k+1,.alice f l r,s => (s.map Prod.snd).sum + debit k l (s.filter (fun p => !f p.1.1)) +
      debit k r (s.filter (fun p => f p.1.1))
  | k+1,.bob g l r,s => (s.map Prod.snd).sum + debit k l (s.filter (fun p => !g p.1.2)) +
      debit k r (s.filter (fun p => g p.1.2))

/-- **Active-node charges reproduce the full cost and split it at any stopping depth.**
For a binary deterministic protocol and any finite list of input pairs with nonnegative integer
weights, charging only the first $k$ levels gives the weighted sum of the transcript lengths
truncated to $k$. Charging up to the full depth gives the weighted total communication. The
remaining contribution is exactly the weighted sum of the positive excess lengths beyond $k$.
These are equalities of natural numbers and need no positivity assumption. No independence of
the two parties' inputs or optimality of this protocol is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, pp. 221–222 and §12.5, average-case protocols, p. 230,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source averages the number of bits
sent under a joint input distribution. The active-mass recursion and cutoff identity are
established here. -/
theorem accounting {X Y : Type*} (p : Protocol X Y) (s : List ((X × Y) × Nat)) (k : Nat) :
    let len := fun z : X × Y => (p.transcript z.1 z.2).length
    debit k p s=sumCost s (fun z => min k (len z)) ∧ debit p.depth p s=sumCost s len ∧
    debit k p s + sumCost s (fun z => len z-k)=debit p.depth p s := by
  have divide (u : List ((X × Y) × Nat)) (branch : X × Y → Bool) (L R : X × Y → Nat) :
      sumCost u (fun z => 1+if branch z then R z else L z) = (u.map Prod.snd).sum +
        sumCost (u.filter (fun z => !branch z.1)) L +
        sumCost (u.filter (fun z => branch z.1)) R := by
    induction u with
    | nil => rfl
    | cons p u ih => obtain ⟨z,n⟩ := p; cases e : branch z <;>
                     simp [sumCost,e,Nat.mul_add] at * <;> omega
  have trunc (n : Nat) (q : Protocol X Y) (u) : debit n q u=
      sumCost u (fun z => min n (q.transcript z.1 z.2).length) := by
    induction n generalizing q u with
    | zero => simp [debit,sumCost]
    | succ n ih => cases q with
      | output b => simp [debit,sumCost,Protocol.transcript]
      | alice f l r =>
        rw [debit,ih,ih,←divide (branch:=fun z => f z.1)]; congr 1; funext z
        cases h : f z.1 <;> simp [Protocol.transcript,h] <;> omega
      | bob g l r =>
        rw [debit,ih,ih,←divide (branch:=fun z => g z.2)]; congr 1; funext z
        cases h : g z.2 <;> simp [Protocol.transcript,h] <;> omega
  have lenBound (q : Protocol X Y) (z : X × Y) : (q.transcript z.1 z.2).length ≤ q.depth := by
    induction q with
    | output => simp [Protocol.transcript,Protocol.depth]
    | alice f l r il ir => cases e : f z.1 <;> simp [Protocol.transcript,Protocol.depth,e] <;> omega
    | bob g l r il ir => cases e : g z.2 <;> simp [Protocol.transcript,Protocol.depth,e] <;> omega
  intro len; have full : debit p.depth p s=sumCost s len := by
    rw [trunc]; congr 1; funext z; exact Nat.min_eq_right (lenBound p z)
  refine ⟨trunc ..,full,?_⟩; rw [full,trunc]; change sumCost s (fun z => min k (len z))+_=_
  clear full
  induction s with
  | nil => rfl
  | cons a s ih => obtain ⟨z,n⟩ := a; simp only [sumCost,List.map_cons,List.sum_cons] at *
                   have split : min k (len z)+(len z-k)=len z := by omega
                   have h := congrArg (n*·) split; rw [Nat.mul_add] at h; omega

end ActiveMass
