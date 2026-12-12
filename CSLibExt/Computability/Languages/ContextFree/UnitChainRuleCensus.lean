/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # The exact cost of flattening a chain of unit productions -/

@[expose] public section
namespace ChainCensus

/-- **Derive one terminal from a variable in the numbered chain.**
Variable $i$ directly emits its own terminal $i$. It may instead pass control to $i+1$
when that variable exists, consuming no terminal. There are no other productions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, step 5 (unit productions), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a concrete
acyclic family for studying the rule-copying phase. -/
inductive Derives (n : Nat) : Nat → Nat → Prop
  | emit {i} (hi : i<n) : Derives n i i
  | pass {i j} : Derives n (i+1) j → Derives n i j

/-- **Copy terminal alternatives downward from each successor.**
The list at $i$ contains the inherited terminal labels. Starting with a fresh last variable
adds its own terminal and inherits no others. The fuel counts the number of variables
remaining, including the current one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, step 5 (unit productions), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This implements the
source's reverse-order unit elimination on this special chain. -/
def inherited (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => i::inherited (i+1) k

/-- **Unit removal expands a linear chain to a triangular table without redundant entries.**
At each original variable $i<n$, the resulting alternatives are exactly $i$ through $n-1$,
each appearing once. Summing the lengths gives $n(n+1)/2$, compared with $n$ terminal
and $n-1$ unit rules initially when $n>0$. A flat terminal table that preserves the
language of every original variable must include every such entry. This is not a lower
bound against grammars using auxiliary symbols or preserving just the start language.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, step 5 (unit productions), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the general copying estimate. This exact output size and the restricted necessity statement
concern the chain family constructed here. -/
theorem sizeLaw (n : Nat) :
    (∀ i j, j ∈ inherited i (n-i) ↔ Derives n i j) ∧
    (∀ i, (inherited i (n-i)).Nodup) ∧
    2*((List.range n).map (fun i => (inherited i (n-i)).length)).sum=n*(n+1) ∧
    ∀ table : Nat → List Nat, (∀ i j, (j ∈ table i ↔ Derives n i j)) →
      ∀ i, ∀ j ∈ inherited i (n-i), j ∈ table i := by
  have interval (i k j : Nat) : j ∈ inherited i k ↔ i ≤ j ∧ j < i+k := by
    induction k generalizing i with
    | zero => simp [inherited]
    | succ k ih => simp [inherited,ih]; omega
  have path (i j : Nat) : Derives n i j ↔ i ≤ j ∧ j<n := by
    constructor
    · intro h; induction h with | emit => omega | pass _ ih => omega
    · rintro ⟨le,lt⟩
      have walk (a d : Nat) (bound : a+d<n) : Derives n a (a+d) := by
        induction d generalizing a with
        | zero => exact .emit bound
        | succ d ih =>
          apply Derives.pass
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) (by omega)
      have eq : i+(j-i)=j := by omega
      simpa [eq] using walk i (j-i) (by omega)
  have equiv (i j) : j ∈ inherited i (n-i) ↔ Derives n i j := by rw [interval,path]; omega
  have nd (i k) : (inherited i k).Nodup := by
    induction k generalizing i with
    | zero => simp [inherited]
    | succ k ih => simp [inherited,ih,interval]
  have len (i k) : (inherited i k).length=k := by
    induction k generalizing i with | zero => rfl | succ k ih => simp [inherited,ih]
  have tri (k : Nat) : 2*((List.range k).map (fun i => k-i)).sum=k*(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ_eq_map]; simp [List.map_map,Function.comp_def]; nlinarith
  exact ⟨equiv,fun _ => nd ..,by simpa [len] using tri n,
    fun t ht i j h => (ht i j).2 ((equiv i j).1 h)⟩

end ChainCensus
