/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Perfect elimination orders and chordal graphs

A vertex is simplicial when its neighbor set is a clique. A perfect elimination order of a
finite simple graph lists every vertex exactly once, with each vertex simplicial in the graph
induced by that vertex and the vertices after it. A finite graph is chordal when it admits
such an order (`SimpleGraph.IsChordal`). The graph on `Fin 0` admits the empty order.

## References

* Sebastian Hack, Daniel Grund, and Gerhard Goos, *Register Allocation for Programs in SSA-Form*,
  Compiler Construction (CC 2006), LNCS 3923, Springer, 2006, pp. 247–262, §3, pp. 250–251.
  <https://compilers.cs.uni-saarland.de/papers/ssara.pdf>
-/

public section

namespace SimpleGraph

variable {V : Type*} {n : ℕ} {G : SimpleGraph V} {e : Fin n ≃ V}

/-- **Perfect elimination order.** The equivalence `e : Fin n ≃ V` lists each vertex of the
simple graph `G` exactly once. The order is perfect if, for every position `i`, the neighbors of
`e i` in the induced graph on `{v | i ≤ e.symm v}` form a clique. This includes `e i` in the
induced graph, but not in its own neighbor set. The condition is vacuous for `n = 0`.

Source: Sebastian Hack, Daniel Grund, and Gerhard Goos, *Register Allocation for Programs in
SSA-Form*, §3, pp. 250–251. -/
def IsPerfectEliminationOrder (G : SimpleGraph V) (e : Fin n ≃ V) : Prop :=
  ∀ i : Fin n,
    let s : Set V := {v | i ≤ e.symm v}
    let v : s := ⟨e i, by simp [s]⟩
    (G.induce s).IsClique ((G.induce s).neighborSet v)

/-- **Criterion by positions for a perfect elimination order.** A listing `e : Fin n ≃ V`
of a simple graph `G` is a perfect elimination order exactly when, for each position `i`,
any two distinct later positions `j` and `k` whose vertices are adjacent to `e i` have
adjacent vertices `e j` and `e k`. -/
theorem isPerfectEliminationOrder_iff :
    G.IsPerfectEliminationOrder e ↔
      ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
        G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k) := by
  simp only [IsPerfectEliminationOrder]
  constructor
  · intro h i j k hij hik hjk hj hk
    refine h i (x := ⟨e j, by simpa using hij.le⟩) hj
      (y := ⟨e k, by simpa using hik.le⟩) hk ?_
    exact fun heq => hjk (e.injective (congrArg Subtype.val heq))
  · intro h i u hu v hv huv
    have huAdj : G.Adj (e i) u := hu
    have hvAdj : G.Adj (e i) v := hv
    have huLater : i < e.symm u :=
      lt_of_le_of_ne u.property fun heq => huAdj.ne (by simpa using congrArg e heq)
    have hvLater : i < e.symm v :=
      lt_of_le_of_ne v.property fun heq => hvAdj.ne (by simpa using congrArg e heq)
    have hneq : e.symm u ≠ e.symm v := fun heq => huv (Subtype.ext (e.symm.injective heq))
    have hadj := h huLater hvLater hneq (by simpa using huAdj) (by simpa using hvAdj)
    simpa using hadj

/-- **Chordal graph.** A simple graph `G` on a finite vertex type `V` (with a `Fintype`
instance) is chordal if some listing `e : Fin (Fintype.card V) ≃ V` is a perfect elimination
order for `G`. This includes the empty graph, for which the listing is empty.

Source: Sebastian Hack, Daniel Grund, and Gerhard Goos, *Register Allocation for Programs in
SSA-Form*, §3, p. 251. -/
def IsChordal (G : SimpleGraph V) [Fintype V] : Prop :=
  ∃ e : Fin (Fintype.card V) ≃ V, G.IsPerfectEliminationOrder e

/-- **Chordality via a finite listing.** A simple graph `G` on a fintype `V` is chordal if and
only if for some natural number `m`, a listing `e : Fin m ≃ V` is a perfect elimination
order for `G`. The equivalence forces `m = Fintype.card V`. -/
theorem isChordal_iff_exists_perfectEliminationOrder [Fintype V] :
    G.IsChordal ↔ ∃ (m : ℕ) (e : Fin m ≃ V), G.IsPerfectEliminationOrder e := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨_, e, he⟩
  · rintro ⟨m, e, he⟩
    have hm : m = Fintype.card V := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e
    subst m
    exact ⟨e, he⟩

end SimpleGraph
