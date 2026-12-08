/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

namespace WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame

open scoped BigOperators

abbrev Bisection (V : Type*) (n : ℕ) := {S : Finset V // S.card = n / 2}

/-- A perfect matching across a cut, represented by a bijection of its two sides. -/
abbrev Matching {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (S : Bisection V n) := ↥S.val ≃ ↥S.valᶜ

/-- A game state: a multigraph (Mathlib `Graph`) with vertices in `V` whose edges carry
identities in `ℕ × V`. In the game, the edge `(t, x)` is the edge added in round `t` at the
vertex `x` of that round's chosen side. -/
abbrev State (V : Type*) := Graph V (ℕ × V)

abbrev CutPlayer (V : Type*) (n : ℕ) := ℕ → State V → Bisection V n

abbrev MatchingPlayer (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) :=
  ℕ → State V → (S : Bisection V n) → Matching S

/-- The edge expansion of a multigraph `H` with vertices in `V`, relative to `n`: the minimum
of `|E_H(S, V \ S)| / |S|` over nonempty `S ⊆ V` with `|S| ≤ n / 2`, where `E_H(S, V \ S)` is
the set of edges of `H` with one end in `S` and the other outside `S` (parallel edges count
separately). It is `0` when no such `S` exists. -/
noncomputable def edgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (H : State V) : ℝ := by
  classical
  let ratios := ((Finset.univ : Finset V).powerset.filter
    fun S => S.Nonempty ∧ S.card ≤ n / 2).image fun S =>
      ({e : ℕ × V | ∃ u ∈ S, ∃ v : V, v ∉ S ∧ H.IsLink e u v}.ncard : ℝ) /
        (S.card : ℝ)
  exact if h : ratios.Nonempty then ratios.min' h else 0

/-- A routing of `M` in `G`: for each `x ∈ S`, nonnegative weights summing to `1` on finitely
many walks of `G` from `x` to `M x` (a walk decomposition of a single-commodity flow with unit
supply on `S` and unit demand on its complement). -/
structure Routing {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) (S : Bisection V n) (M : Matching S) where
  paths : ∀ x : S.val, (G.Walk x.val (M x).val) →₀ ℝ
  nonneg : ∀ (x : S.val) p, 0 ≤ paths x p
  unit : ∀ x : S.val, (paths x).sum (fun _ w => w) = 1

/-- The load of a routing `R` on an edge `e`: the sum, over the terminals `x ∈ S` and the walks
`p` that `R` weights for `x`, of the weight of `p` times the number of times `p` traverses `e`.
Repeated traversals of the same edge each count. -/
noncomputable def Routing.load {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} {S : Bisection V n} {M : Matching S}
    (R : Routing G S M) (e : Sym2 V) : ℝ := by
  classical
  exact ∑ x : S.val, (R.paths x).sum fun p w => w * (p.edges.count e : ℝ)

structure Game (V : Type*) [Fintype V] [DecidableEq V] (n T : ℕ) where
  run : CutPlayer V n → MatchingPlayer V n → Fin (T + 1) → State V
  vertices : ∀ cut response t, (run cut response t).vertexSet = Set.univ
  initial : ∀ cut response, run cut response 0 = Graph.noEdge Set.univ (ℕ × V)
  step : ∀ cut response (t : Fin T) (e : ℕ × V) (u v : V),
    let H := run cut response t.castSucc
    let S := cut (t.val + 1) H
    let M := response (t.val + 1) H S
    (run cut response t.succ).IsLink e u v ↔ H.IsLink e u v ∨
      ∃ x : S.val, e = (t.val + 1, x.val) ∧
        ((u = x.val ∧ v = (M x).val) ∨ (v = x.val ∧ u = (M x).val))
  Wins : CutPlayer V n → ℝ → Prop
  wins_iff : ∀ cut γ, Wins cut γ ↔
    0 < γ ∧ ∀ response, γ ≤ edgeExpansion n (run cut response (Fin.last T))
  IsRoutedWithCongestion : CutPlayer V n → MatchingPlayer V n → SimpleGraph V → ℝ → Prop
  routed_iff : ∀ cut response G κ, IsRoutedWithCongestion cut response G κ ↔
    0 ≤ κ ∧ ∃ R : ∀ t : Fin T,
      let H := run cut response t.castSucc
      let S := cut (t.val + 1) H
      Routing G S (response (t.val + 1) H S),
      ∀ e ∈ G.edgeSet, (∑ t : Fin T, (R t).load e) ≤ κ

/-- **The Khandekar–Rao–Vazirani cut-matching game.** For an even `n = |V|` and
`T` rounds, start with the empty multigraph on `V`. In round `t + 1`, the cut
player sees `H_t` and chooses a bisection of size `n / 2`; the matching player
may choose any perfect matching between its two sides. Add that matching with
multiplicity to obtain `H_{t+1}`. The cut player wins with target `γ > 0` exactly
when every matching-player response gives terminal edge expansion at least `γ`,
where expansion is the minimum of `|E_H(S, V \ S)| / |S|` over nonempty `S` with
`|S| ≤ n / 2`.

For the algorithmic interpretation, each matching is routed by a single-commodity
flow in an input graph with unit edge capacities. The path decompositions embed
all round-labelled edges of `H_T`; congestion at most `κ` means their aggregate
load on every input edge is at most `κ`. Flows may split among finitely many walks.
The condition `n ≥ 2` excludes the empty vertex set, for which the displayed
minimum has no admissible cut.

Sources: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single
Commodity Flows*, STOC (2006), J. ACM 56(4) (2009); L. Orecchia, L. J. Schulman,
U. V. Vazirani and N. K. Vishnoi, *On Partitioning Graphs via Single Commodity
Flows*, STOC (2008). -/
def_wanted cutMatchingGame (V : Type*) [Fintype V] [DecidableEq V]
    (n T : ℕ) (hcard : Fintype.card V = n) (heven : Even n) (hn : 2 ≤ n) : Game V n T

end WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame
