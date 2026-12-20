/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Frequency order for a sequential interpreter table -/

@[expose] public section
namespace TableOrder

/-- **Count comparisons in a first-match linear scan of instruction keys.**
A miss reads every row and costs the full table length. With no duplicate keys a successful
scan costs its one-based position. Values stored alongside the keys do not enter this cost.

Sources:
- D. D. Sleator and R. E. Tarjan, *Amortized efficiency of list update and paging rules*,
  Communications of the ACM 28(2) (1985), §2, p. 203: accessing the $i$th item of a list costs $i$,
  as a successful scan does here.
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft,
  §1.3, proof sketch of Theorem 1.13, p. 24, <https://theory.cs.princeton.edu/complexity/book.pdf>,
  as context: the universal machine scans a stored transition table to find the next move.
  The cost of a miss is defined here. -/
def probes {A : Type*} [DecidableEq A] (key : A) : List A → Nat
  | [] => 0 | h::t => if key=h then 1 else probes key t+1

/-- **Charge a row's access frequency times its one-based position.**
Each suffix entry pays once more when a row is prepended, in addition to the new row's
own frequency. These costs are totals over a fixed workload, not a probabilistic assumption.

Sources:
- D. D. Sleator and R. E. Tarjan, *Amortized efficiency of list update and paging rules*,
  Communications of the ACM 28(2) (1985), §2, p. 203: accessing the $i$th item of a list costs $i$;
  here these costs are weighted by fixed access counts.
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft,
  §1.3, proof sketch of Theorem 1.13, p. 24, <https://theory.cs.princeton.edu/complexity/book.pdf>,
  as context: the universal machine scans a stored transition table to find the next move. -/
def cost {A : Type*} (f : A → Nat) : List A → Nat
  | [] => 0 | h::t => f h+(t.map f).sum+cost f t

private def floorCost {A : Type*} (f : A → Nat) : List A → Nat
  | [] => 0 | h::t => f h+(t.map (fun a => min (f a) (f h))).sum+floorCost f t

/-- **With distinct keys, the positional cost is the first-match work.**
If the keys of $s$ are distinct, then `cost f s` is the sum over the entries $a$ of $s$ of
$f(a)$ times `probes a s`.

Sources:
- D. D. Sleator and R. E. Tarjan, *Amortized efficiency of list update and paging rules*,
  Communications of the ACM 28(2) (1985), §2, p. 203: accessing the $i$th item of a list costs $i$.
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft,
  §1.3, proof sketch of Theorem 1.13, p. 24, <https://theory.cs.princeton.edu/complexity/book.pdf>,
  as context: the universal machine scans a stored transition table to find the next move.
  This identity is derived here. -/
theorem cost_eq_sum_mul_probes {A : Type*} [DecidableEq A] (f : A → Nat) (s : List A)
    (h : s.Nodup) : cost f s = (s.map (fun a => f a * probes a s)).sum := by
  induction s with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp h
    have row (b) (hb : b ∈ u) : probes b (a::u)=probes b u+1 := by
      have ne : b ≠ a := fun h => absent (h ▸ hb); simp [probes,ne]
    have h := List.map_congr_left (fun b hb => congrArg (f b*·) (row b hb))
    rw [cost,List.map_cons,List.sum_cons,h,ih rest]
    simp [probes,Nat.mul_add,List.sum_map_add]; omega

/-- **Swapping two neighbours.** For all entries $a,b$ and every list $t$,
`cost f (a :: b :: t) + f a = cost f (b :: a :: t) + f b`.

Sources:
- D. D. Sleator and R. E. Tarjan, *Amortized efficiency of list update and paging rules*,
  Communications of the ACM 28(2) (1985), §2, p. 203: accessing the $i$th item of a list costs $i$.
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft,
  §1.3, proof sketch of Theorem 1.13, p. 24, <https://theory.cs.princeton.edu/complexity/book.pdf>,
  as context: the universal machine scans a stored transition table to find the next move.
  This exchange identity is derived here. -/
theorem cost_cons_cons_add {A : Type*} (f : A → Nat) (a b : A) (t : List A) :
    cost f (a::b::t) + f a = cost f (b::a::t) + f b := by
  simp [cost]; omega

private lemma floorCost_perm {A : Type*} (f : A → Nat) (u v : List A) (h : u.Perm v) :
    floorCost f u=floorCost f v := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [floorCost,ih,(h.map _).sum_eq]
  | swap a b u => simp [floorCost,min_comm]; omega
  | trans _ _ ih jh => exact ih.trans jh

private lemma floorCost_le {A : Type*} (f : A → Nat) (u : List A) : floorCost f u ≤ cost f u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have le (xs : List A) : (xs.map (fun b => min (f b) (f a))).sum ≤ (xs.map f).sum := by
      induction xs with
      | nil => rfl
      | cons b xs h => simpa using Nat.add_le_add (min_le_left ..) h
    simp [floorCost,cost]; have := le u; omega

private lemma floorCost_eq {A : Type*} (f : A → Nat) (u : List A)
    (h : u.Pairwise (fun a b => f b ≤ f a)) : floorCost f u=cost f u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨le,p⟩ := List.pairwise_cons.mp h
    simp [floorCost,cost,ih p,List.map_congr_left (fun b hb => min_eq_left (le b hb))]

/-- **Decreasing access frequency minimizes the cost among permutations.**
If the access counts $f$ are nonincreasing along $s$, then `cost f s ≤ cost f t` for every
permutation $t$ of $s$. The entries of $s$ need not be distinct.

Sources:
- D. D. Sleator and R. E. Tarjan, *Amortized efficiency of list update and paging rules*,
  Communications of the ACM 28(2) (1985), §2, p. 203, state, crediting Bentley and
  McGeoch, that among lists that are never rearranged, nonincreasing order of access frequency
  gives the least total access cost.
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft,
  §1.3, proof sketch of Theorem 1.13, p. 24, <https://theory.cs.princeton.edu/complexity/book.pdf>,
  as context: the universal machine scans a stored transition table to find the next move. -/
theorem cost_le_of_perm {A : Type*} (f : A → Nat) {s t : List A}
    (h : s.Pairwise (fun a b => f b ≤ f a)) (hp : s.Perm t) : cost f s ≤ cost f t := by
  rw [←floorCost_eq f s h,floorCost_perm f s t hp]; exact floorCost_le f t

/-- **A miss reads the whole table.** If $k$ is not an entry of $s$, then
`probes k s` is the length of $s$.

Sources:
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft,
  §1.3, proof sketch of Theorem 1.13, p. 24, <https://theory.cs.princeton.edu/complexity/book.pdf>,
  as context: the universal machine scans a stored transition table to find the next move.
  This is derived here. -/
theorem probes_eq_length {A : Type*} [DecidableEq A] {k : A} {s : List A} (h : k ∉ s) :
    probes k s = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp_all [probes]

end TableOrder
