/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Bounds.Defs
public import WantedExt.GraphTheory.DirectedCutDijoinWanted

/-!
# The Lucchesi–Younger theorem

In every finite digraph, the minimum size of a dijoin equals the maximum number of pairwise
arc-disjoint directed cuts, and with nonnegative integer arc weights, the minimum weight of a
dijoin equals the maximum number of directed cuts, counted with repetition, such that each arc
lies in at most its weight of them. Directed cuts and dijoins are those of
`MathlibExt.GraphTheory.DirectedCutDijoinWanted`.

## References

* [C. Chekuri, *CS 598CSC: Approximation Algorithms, lecture of April 22, 2009*
  (§2)][chekuri2009approximation]
* [L. Végh, *Combinatorial optimization: Structures and Algorithms, Lectures 7–9*
  (§1)][vegh2011combinatorial]
-/

@[expose] public section

namespace WantedExt.GraphTheory.LucchesiYoungerWanted

open MathlibExt.GraphTheory.DirectedCutDijoinWanted

/-- **The Lucchesi–Younger theorem.** Let `D` be a digraph on a finite vertex type `V`, with arcs
the ordered pairs `(u, v)` for which `D.Adj u v`. A *directed cut* is the set `δ^in(U)` of arcs
entering a vertex set `U` that is nonempty and proper, that no arc leaves and that some arc
enters (`IsDicutShore`), and a *dijoin* is a set of arcs meeting every directed cut (`IsDijoin`).
Then the minimum size of a finite dijoin equals the maximum number of pairwise disjoint directed
cuts: some `m` is both the least `|J|` over finite dijoins `J` and the greatest `k` for which there
are directed cut shores `U_1, …, U_k` with `δ^in(U_i)` and `δ^in(U_j)` disjoint for `i ≠ j`.

When `D` has no directed cut, the empty set is a dijoin and the empty family is the only family
of shores, so both sides are `0`. A directed cut contains an arc, so `D` need not be weakly
connected; the sources state the theorem for weakly connected digraphs. Arcs are ordered pairs,
so `D` has no parallel arcs, and a loop lies in no directed cut.

Source: [C. Chekuri, *CS 598CSC: Approximation Algorithms, lecture of April 22, 2009*
(§2, Definitions 4–6 and Theorem 5, pp. 2–3)][chekuri2009approximation];
[L. Végh, *Combinatorial optimization: Structures and Algorithms, Lectures 7–9*
(§1, Theorem 1.2, p. 1)][vegh2011combinatorial]. -/
public theorem_wanted lucchesiYounger {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∃ m : ℕ,
      IsLeast {n | ∃ J : Finset (V × V), IsDijoin D ↑J ∧ J.card = n} m ∧
      IsGreatest {k | ∃ U : Fin k → Finset V, (∀ i, IsDicutShore D (U i)) ∧
        Pairwise fun i j => Disjoint (dicut D (U i)) (dicut D (U j))} m

open scoped Classical in
/-- **The weighted Lucchesi–Younger theorem.** Let `D` be a digraph on a finite vertex type `V`,
with arcs the ordered pairs `(u, v)` for which `D.Adj u v`, whose directed cuts are the sets
`δ^in(U)` of arcs entering a vertex set `U` that is nonempty and proper, that no arc leaves and
that some arc enters (`IsDicutShore`), and whose dijoins are the sets of arcs meeting every directed
cut (`IsDijoin`), and let `w(a) ≥ 0` be an integer weight for each arc `a`. Then the minimum
weight `∑_{a ∈ J} w(a)` of a finite dijoin `J` equals the maximum number `k` of directed cut
shores `U_1, …, U_k`, repetitions allowed, such that each arc `a` lies in at most `w(a)` of the
cuts `δ^in(U_1), …, δ^in(U_k)`.

Equivalently, with `y_C` the number of `i` with `δ^in(U_i) = C`, the maximum is that of
`∑_C y_C` over `y_C ∈ ℤ_{≥0}` with `∑_{C ∋ a} y_C ≤ w(a)` for every arc `a`. The weight function
is defined on all ordered pairs; its values off the arcs do not matter. Chekuri states the
theorem for a digraph and arc lengths in `ℤ_+` and obtains it from the unweighted theorem; Végh
states it for a digraph whose underlying undirected graph is connected and costs in `ℝ_+`.

Source: [C. Chekuri, *CS 598CSC: Approximation Algorithms, lecture of April 22, 2009*
(§2, Corollary 6, p. 3)][chekuri2009approximation];
[L. Végh, *Combinatorial optimization: Structures and Algorithms, Lectures 7–9*
(§1, Theorem 1.3, p. 1)][vegh2011combinatorial]. -/
public theorem_wanted lucchesiYounger_weighted {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V × V → ℕ) :
    ∃ m : ℕ,
      IsLeast {n | ∃ J : Finset (V × V), IsDijoin D ↑J ∧ ∑ a ∈ J, w a = n} m ∧
      IsGreatest {k | ∃ U : Fin k → Finset V, (∀ i, IsDicutShore D (U i)) ∧
        ∀ a : V × V, (Finset.univ.filter fun i => a ∈ dicut D (U i)).card ≤ w a} m

end WantedExt.GraphTheory.LucchesiYoungerWanted
