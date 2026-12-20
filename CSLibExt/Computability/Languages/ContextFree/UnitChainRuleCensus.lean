/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Consecutive lists and reachability on a numbered chain

A counting lemma motivated by the quadratic copying of unit-production removal. No grammar and
no unit-removal algorithm is formalized here. -/

@[expose] public section
namespace ChainCensus

/-- **Reachability on the numbered chain $0,\ldots,n-1$.**
`Derives n i j` holds when $j=i<n$, or when $i+1<n$ and `Derives n (i+1) j`. Read as a chain of
variables, $i$ emits its own terminal $i$ or passes control to $i+1$; no grammar is formalized.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, step 5 (unit productions), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a concrete
acyclic family for studying the rule-copying phase. -/
inductive Derives (n : Nat) : Nat → Nat → Prop
  | emit {i} (hi : i<n) : Derives n i i
  | pass {i j} (hi : i+1<n) : Derives n (i+1) j → Derives n i j

/-- **The list of $k$ consecutive numbers starting at $i$.**
`consecutive i k` is $[i,i+1,\ldots,i+k-1]$, built by putting $i$ in front of the list for
$i+1$ and $k-1$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, step 5 (unit productions), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture copies alternatives downward along unit productions, which motivates this list; the
definition itself is not taken from the lecture. -/
def consecutive (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => i::consecutive (i+1) k

/-- **Consecutive lists and chain reachability.**
For every $i$, the members of `consecutive i (n-i)` are exactly the $j$ with `Derives n i j`,
and this list has no repetitions. Twice the sum of the lengths of these lists over $i<n$ is
$n(n+1)$. Any table whose entry at $i$ has exactly the members $j$ with `Derives n i j`
contains every member of `consecutive i (n-i)`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, step 5 (unit productions), pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
discusses the quadratic worst-case copying of unit-production removal, which motivates this
count; the counting facts are proved here. -/
theorem consecutive_census (n : Nat) :
    (∀ i j, j ∈ consecutive i (n-i) ↔ Derives n i j) ∧
    (∀ i, (consecutive i (n-i)).Nodup) ∧
    2*((List.range n).map (fun i => (consecutive i (n-i)).length)).sum=n*(n+1) ∧
    ∀ table : Nat → List Nat, (∀ i j, (j ∈ table i ↔ Derives n i j)) →
      ∀ i, ∀ j ∈ consecutive i (n-i), j ∈ table i := by
  have interval (i k j : Nat) : j ∈ consecutive i k ↔ i ≤ j ∧ j < i+k := by
    induction k generalizing i with
    | zero => simp [consecutive]
    | succ k ih => simp [consecutive,ih]; omega
  have path (i j : Nat) : Derives n i j ↔ i ≤ j ∧ j<n := by
    constructor
    · intro h; induction h with | emit => omega | pass _ _ ih => omega
    · rintro ⟨le,lt⟩
      have walk (a d : Nat) (bound : a+d<n) : Derives n a (a+d) := by
        induction d generalizing a with
        | zero => exact .emit bound
        | succ d ih =>
          refine Derives.pass (by omega) ?_
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) (by omega)
      have eq : i+(j-i)=j := by omega
      simpa [eq] using walk i (j-i) (by omega)
  have equiv (i j) : j ∈ consecutive i (n-i) ↔ Derives n i j := by rw [interval,path]; omega
  have nd (i k) : (consecutive i k).Nodup := by
    induction k generalizing i with
    | zero => simp [consecutive]
    | succ k ih => simp [consecutive,ih,interval]
  have len (i k) : (consecutive i k).length=k := by
    induction k generalizing i with | zero => rfl | succ k ih => simp [consecutive,ih]
  have tri (k : Nat) : 2*((List.range k).map (fun i => k-i)).sum=k*(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ_eq_map]; simp [List.map_map,Function.comp_def]; nlinarith
  exact ⟨equiv,fun _ => nd ..,by simpa [len] using tri n,
    fun t ht i j h => (ht i j).2 ((equiv i j).1 h)⟩

end ChainCensus
