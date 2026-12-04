/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Relation

/-! # Short-reconvergence partition of a de Bruijn graph -/

@[expose] public section

namespace WantedExt.Biology.ShortReconvergencePartitionWanted

/-- A walk in the edge set `H` from `a` to `b`: every edge is present in `H` and
consecutive edges meet head-to-tail. The length of the walk is the list length. -/
def IsWalk {V E : Type*} (src dst : E → V) (H : E → Prop) :
    List E → V → V → Prop
  | [], a, b => a = b
  | e :: p, a, b => H e ∧ src e = a ∧ IsWalk src dst H p (dst e) b

/-- A walk in `H` from `a` to `b` all of whose vertices lie in `C`. -/
def IsWalkOn {V E : Type*} (src dst : E → V) (H : E → Prop) (C : V → Prop) :
    List E → V → V → Prop
  | [], a, b => a = b ∧ C a
  | e :: p, a, b => H e ∧ src e = a ∧ C a ∧ IsWalkOn src dst H C p (dst e) b

/-- `u` passes the outgoing test in `H`: for some other vertex `v`, every outgoing
edge `e` of `u` starts a walk in `H` from `u` to `v` of length at most `w`. -/
def PassesOutgoing {V E : Type*} (src dst : E → V) (H : E → Prop) (w : Nat)
    (u : V) : Prop :=
  ∃ v, v ≠ u ∧ ∀ e, H e → src e = u →
    ∃ p, IsWalk src dst H (e :: p) u v ∧ (e :: p).length ≤ w

/-- `u` passes the incoming test in `H`: for some other vertex `v`, every incoming
edge `e` of `u` ends a walk in `H` from `v` to `u` of length at most `w`. -/
def PassesIncoming {V E : Type*} (src dst : E → V) (H : E → Prop) (w : Nat)
    (u : V) : Prop :=
  ∃ v, v ≠ u ∧ ∀ e, H e → dst e = u →
    ∃ p, IsWalk src dst H (p ++ [e]) v u ∧ (p ++ [e]).length ≤ w

/-- The vertex set `C` has the short-reconvergence property in `H`: every vertex `u`
of `C` has another vertex `v ≠ u` of `C` such that either every outgoing edge of
`u` starts a walk in `C` from `u` to `v` of length at most `w`, or every incoming
edge of `u` ends a walk in `C` from `v` to `u` of length at most `w`. The edges of
`C` are the edges of `H` internal to `C`. -/
def ShortReconvergence {V E : Type*} (src dst : E → V) (H : E → Prop) (w : Nat)
    (C : V → Prop) : Prop :=
  ∀ u, C u → ∃ v, C v ∧ v ≠ u ∧
    ((∀ e, H e → src e = u → C (dst e) →
      ∃ p, IsWalkOn src dst H C (e :: p) u v ∧ (e :: p).length ≤ w) ∨
     (∀ e, H e → dst e = u → C (src e) →
      ∃ p, IsWalkOn src dst H C (p ++ [e]) v u ∧ (p ++ [e]).length ≤ w))

/-- One greedy deletion step: delete every outgoing edge of a vertex that has
outgoing edges yet fails the outgoing test, or every incoming edge of a vertex that
has incoming edges yet fails the incoming test. -/
def GreedyStep {V E : Type*} (src dst : E → V) (w : Nat) (H H' : E → Prop) :
    Prop :=
  (∃ u, (∃ e, H e ∧ src e = u) ∧ ¬ PassesOutgoing src dst H w u ∧
    H' = fun e => H e ∧ ¬(src e = u)) ∨
  (∃ u, (∃ e, H e ∧ dst e = u) ∧ ¬ PassesIncoming src dst H w u ∧
    H' = fun e => H e ∧ ¬(dst e = u))

/-- `G*` is a terminal greedy state from `G`: reachable by deletion steps, with no
step left to apply. -/
def IsGreedyTerminal {V E : Type*} (src dst : E → V) (w : Nat) (G Gstar : E → Prop) :
    Prop :=
  Relation.ReflTransGen (GreedyStep src dst w) G Gstar ∧
    ∀ H', ¬ GreedyStep src dst w Gstar H'

/-- Undirected adjacency in `H`: an edge joining `u` and `v` in either direction. -/
def UndirAdj {V E : Type*} (src dst : E → V) (H : E → Prop) (u v : V) : Prop :=
  ∃ e, H e ∧ ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))

/-- The weak connected component of `u` in `H`: the vertices joined to `u` by an
undirected walk. -/
def Component {V E : Type*} (src dst : E → V) (H : E → Prop) (u : V) :
    V → Prop :=
  fun v => Relation.ReflTransGen (UndirAdj src dst H) u v

/-- **Short-reconvergence partition of a de Bruijn graph (Meta-IDBA greedy
termination).** Let `G*` be the graph at termination of the greedy edge-deletion
algorithm started from `G` with length bound `w ≥ 1`. Every vertex of `G*` passes
the outgoing test or has no outgoing edges in `G*`, and passes the incoming test or
has no incoming edges in `G*`. Consequently every weak connected component of `G*`
with at least two vertices has the short-reconvergence property, while a one-vertex
component never has it. Only this termination guarantee is stated: the source's
further maximality claim (its Theorem 1) is false, as shown by the `w = 2`
counterexample on the page. Termination itself is taken as hypothesis; the source's
graphs built from metagenomic reads are finite, so the greedy process stops.

Source: Y. Peng, H. C. M. Leung, S. M. Yiu and F. Y. L. Chin, "Meta-IDBA: a de Novo
assembler for metagenomic data", Bioinformatics 27 (2011), i94–i101, Section 2.2,
"Divide graph into connected components", graph partition problem, greedy algorithm
and Theorem 1 (whose maximality claim is corrected above),
https://doi.org/10.1093/bioinformatics/btr216. -/
public theorem_wanted greedyTermination_shortReconvergence {V E : Type*}
    (src dst : E → V) (G Gstar : E → Prop) (w : Nat) (hw : 1 ≤ w)
    (hstar : IsGreedyTerminal src dst w G Gstar) :
    (∀ u, (PassesOutgoing src dst Gstar w u ∨ ¬∃ e, Gstar e ∧ src e = u) ∧
      (PassesIncoming src dst Gstar w u ∨ ¬∃ e, Gstar e ∧ dst e = u)) ∧
    (∀ u, (∃ v, v ≠ u ∧ Component src dst Gstar u v) →
      ShortReconvergence src dst Gstar w (Component src dst Gstar u)) ∧
    (∀ u, (∀ v, Component src dst Gstar u v → v = u) →
      ¬ ShortReconvergence src dst Gstar w (Component src dst Gstar u))

end WantedExt.Biology.ShortReconvergencePartitionWanted
