/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Imported from formal-math with the original source and Apache-2.0 notice retained below.
The ATLAS integration adds this header; see OpenConjectures/SOURCES.md.
-/

/-
Copyright (c) 2026 The formal-math Contributors.
SPDX-License-Identifier: Apache-2.0

Module: OpenConjectures.ComputerScience.ConstantRoundLCLTreeDecidability.Statement
Final statement: effective (Turing-computability) form of the open problem on
deciding constant-round deterministic LOCAL solvability of an LCL on
bounded-degree unrooted trees.

Sources: Brandt, Oberwolfach Report 8/2022, Open Problem 2;
Grunau–Rozhoň–Brandt, arXiv:2202.04724v2, Question 1.7;
Rozhoň, arXiv:2406.19430v2, Problem 2.34.
The problem remains open as of 2026-09-17.

Model (deterministic bounded-degree unrooted-tree LOCAL model):
* Networks are finite unrooted trees of maximum degree `P.maxDegree`.
* Each vertex carries an arbitrary legal input label below `P.inSize`.
* Vertices have unique identifiers in `{1, ..., n ^ c}` for a fixed positive
  identifier exponent `c` (with `0 < c`), where `n` is the network size.
* Every vertex knows `n` (recorded as `Observation.globalSize`) and the fixed
  problem data (hence the degree bound); the local rule is selected once per
  LCL and is therefore uniform across all network sizes.
* Edges carry port numbers: at each endpoint, incident edges are numbered by
  distinct ports below the endpoint degree. Ports on nonedges are meaningless
  and carry no information (all view/match/equivalence relations below
  constrain ports only where the corresponding adjacency holds, and all
  encodings normalize nonedge ports to zero).
* Standard radius-view characterization of synchronous LOCAL rounds: in `t`
  deterministic rounds, the output at a vertex is a function of its radius-`t`
  neighborhood (topology, input labels, identifiers, degrees, edge ports) plus
  knowledge of `n`; `IsRadiusViewOf` codes exactly this radius-`t` ball.
-/

import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace OpenConjectures.ComputerScience.ConstantRoundLCLTreeDecidability

/-! # Model summary

Deterministic LOCAL computation on bounded-degree unrooted trees: finite tree
networks with legal input labels, unique identifiers in `{1, ..., n ^ c}`
for a fixed positive identifier exponent `c` (with `0 < c`),
knowledge of the network size `n` and of the fixed problem/degree bound, and
port numbering on incident half-edges. A `t`-round deterministic algorithm is
exactly a uniform rule mapping each radius-`t` view (`Observation`) to an
output label; the rule below is required to be Turing-computable
(`IsComputableRule`, unbounded time) and invariant under view isomorphism
(`RuleInvariant`), so in particular it cannot inspect port values on
nonedges. `ConstantRoundSolvableOnTrees` fixes the round count `t` and the
positive identifier exponent `c` (with `0 < c`) once per LCL, uniformly over
all network sizes. -/

/-- Finite rooted neighborhood code on natural indices with Boolean adjacency.
`fullDegree` stores each vertex's total degree in the ambient graph
(dangling half-edge information); `adj` shows only edges internal to the
ball, so boundary degrees cannot be inferred from `adj` alone. -/
structure NeighborhoodCode where
  vertexCount : Nat
  root : Nat
  adj : Nat → Nat → Bool
  inLabel : Nat → Nat
  outLabel : Nat → Nat
  fullDegree : Nat → Nat
  port : Nat → Nat → Nat

/-- Index is a live vertex. -/
def NeighborhoodCode.InRange (c : NeighborhoodCode) (v : Nat) : Prop :=
  v < c.vertexCount

/-- Adjacency is symmetric on live vertices. -/
def IsSymmetricAdj (c : NeighborhoodCode) : Prop :=
  ∀ u v : Nat, u < c.vertexCount → v < c.vertexCount →
    c.adj u v = c.adj v u

/-- Adjacency is irreflexive on live vertices. -/
def IsIrreflexiveAdj (c : NeighborhoodCode) : Prop :=
  ∀ u : Nat, u < c.vertexCount → c.adj u u = false

/-- Finite list walk with endpoints and adjacent consecutive entries. -/
def IsWalk (c : NeighborhoodCode) (w : List Nat) (u v : Nat) : Prop :=
  (∀ x : Nat, x ∈ w → x < c.vertexCount) ∧
    w.head? = some u ∧ w.getLast? = some v ∧
    List.IsChain (fun a b => c.adj a b = true) w

/-- Bounded reachability: a walk of at most `k` edges. -/
def ReachableWithin (c : NeighborhoodCode) (u v k : Nat) : Prop :=
  ∃ w : List Nat, IsWalk c w u v ∧ w.length ≤ k + 1

/-- Vertex degree via a filtered `Finset.range` (edges internal to the code). -/
def neighborhoodDegree (c : NeighborhoodCode) (v : Nat) : Nat :=
  ((Finset.range c.vertexCount).filter (fun w => c.adj v w = true)).card

/-- Connectedness on live vertices. -/
def IsConnectedNeighborhood (c : NeighborhoodCode) : Prop :=
  ∀ u v : Nat, u < c.vertexCount → v < c.vertexCount →
    ∃ w : List Nat, IsWalk c w u v

/-- Acyclicity: every closed walk on at least four vertices repeats a vertex in
`w.dropLast` (so the two-edge backtracking walk `[u, v, u]` is permitted).
Self-loops are excluded separately by `IsIrreflexiveAdj`. -/
def IsAcyclicNeighborhood (c : NeighborhoodCode) : Prop :=
  ∀ (w : List Nat) (u : Nat), u < c.vertexCount →
    IsWalk c w u u → 4 ≤ w.length → ¬ w.dropLast.Nodup

/-- Input/output labels lie below the alphabet sizes. -/
def LabelsInRange (c : NeighborhoodCode) (inSize outSize : Nat) : Prop :=
  ∀ v : Nat, v < c.vertexCount →
    c.inLabel v < inSize ∧ c.outLabel v < outSize

/-- Internal degree is bounded by the stored total degree, bounded by `D`. -/
def NeighborhoodDegreeBounded (c : NeighborhoodCode) (D : Nat) : Prop :=
  ∀ v : Nat, v < c.vertexCount →
    neighborhoodDegree c v ≤ c.fullDegree v ∧ c.fullDegree v ≤ D

/-- Directed port numbers are locally injective and below the stored total degree. -/
def ValidNeighborhoodPorts (c : NeighborhoodCode) : Prop :=
  ∀ v w : Nat, v < c.vertexCount → w < c.vertexCount →
    c.adj v w = true →
      c.port v w < c.fullDegree v ∧
      (∀ w₁ w₂ : Nat, w₁ < c.vertexCount → w₂ < c.vertexCount →
        c.adj v w₁ = true → c.adj v w₂ = true →
        c.port v w₁ = c.port v w₂ → w₁ = w₂)

/-- Finite LCL code: alphabet sizes, degree/radius bounds, allowed patterns. -/
structure LCLCode where
  inSize : Nat
  outSize : Nat
  maxDegree : Nat
  checkRadius : Nat
  patterns : List NeighborhoodCode

/-- Vertices strictly inside the radius see all their neighbors, so the stored
total degree equals the internal degree. -/
def InteriorFullDegreeExact (P : LCLCode) (q : NeighborhoodCode) : Prop :=
  ∀ v : Nat, v < q.vertexCount →
    (∃ k : Nat, k < P.checkRadius ∧ ReachableWithin q q.root v k) →
    q.fullDegree v = neighborhoodDegree q v

/-- One pattern is a rooted finite tree neighborhood within the radius bound,
with total degrees extending the internal adjacency at the boundary. -/
def NeighborhoodWellFormed (P : LCLCode) (q : NeighborhoodCode) : Prop :=
  q.root < q.vertexCount ∧
    IsSymmetricAdj q ∧
    IsIrreflexiveAdj q ∧
    IsConnectedNeighborhood q ∧
    IsAcyclicNeighborhood q ∧
    (∀ v : Nat, v < q.vertexCount → ReachableWithin q q.root v P.checkRadius) ∧
    LabelsInRange q P.inSize P.outSize ∧
    NeighborhoodDegreeBounded q P.maxDegree ∧
    ValidNeighborhoodPorts q ∧
    InteriorFullDegreeExact P q

/-- LCL well-formedness: positive alphabets and well-formed patterns.
This is the finite syntactic-domain predicate on LCL codes (all quantifiers
range over the live finite prefix of each code). No classical `Decidable`
instance is claimed here. -/
def WellFormed (P : LCLCode) : Prop :=
  0 < P.inSize ∧ 0 < P.outSize ∧
    ∀ q : NeighborhoodCode, q ∈ P.patterns → NeighborhoodWellFormed P q

/-- Finite network code on natural indices with Boolean adjacency. -/
structure Network where
  vertexCount : Nat
  adj : Nat → Nat → Bool
  inLabel : Nat → Nat
  ident : Nat → Nat
  port : Nat → Nat → Nat

/-- Network adjacency is symmetric on live vertices. -/
def NetworkSymmetricAdj (X : Network) : Prop :=
  ∀ u v : Nat, u < X.vertexCount → v < X.vertexCount →
    X.adj u v = X.adj v u

/-- Network adjacency is irreflexive on live vertices. -/
def NetworkIrreflexiveAdj (X : Network) : Prop :=
  ∀ u : Nat, u < X.vertexCount → X.adj u u = false

/-- Network list walk with endpoints and adjacent consecutive entries. -/
def NetworkIsWalk (X : Network) (w : List Nat) (u v : Nat) : Prop :=
  (∀ x : Nat, x ∈ w → x < X.vertexCount) ∧
    w.head? = some u ∧ w.getLast? = some v ∧
    List.IsChain (fun a b => X.adj a b = true) w

/-- Bounded network reachability: a walk of at most `k` edges. -/
def NetworkReachableWithin (X : Network) (u v k : Nat) : Prop :=
  ∃ w : List Nat, NetworkIsWalk X w u v ∧ w.length ≤ k + 1

/-- Network vertex degree via a filtered `Finset.range`. -/
def networkDegree (X : Network) (v : Nat) : Nat :=
  ((Finset.range X.vertexCount).filter (fun w => X.adj v w = true)).card

/-- Network connectedness on live vertices. -/
def NetworkConnected (X : Network) : Prop :=
  ∀ u v : Nat, u < X.vertexCount → v < X.vertexCount →
    ∃ w : List Nat, NetworkIsWalk X w u v

/-- Network acyclicity: every closed walk on at least four vertices repeats a vertex
in `w.dropLast` (so the two-edge backtracking walk `[u, v, u]` is permitted).
Self-loops are excluded separately by `NetworkIrreflexiveAdj`. -/
def NetworkAcyclic (X : Network) : Prop :=
  ∀ (w : List Nat) (u : Nat), u < X.vertexCount →
    NetworkIsWalk X w u u → 4 ≤ w.length → ¬ w.dropLast.Nodup

/-- Valid network for `P`: positive finite unrooted tree with degree, label,
port, and identifier bounds. Identifiers are injective and lie in
`1 .. X.vertexCount ^ c`. -/
def ValidNetwork (P : LCLCode) (c : Nat) (X : Network) : Prop :=
  0 < X.vertexCount ∧
    NetworkSymmetricAdj X ∧
    NetworkIrreflexiveAdj X ∧
    NetworkConnected X ∧
    NetworkAcyclic X ∧
    (∀ v : Nat, v < X.vertexCount → networkDegree X v ≤ P.maxDegree) ∧
    (∀ v : Nat, v < X.vertexCount → X.inLabel v < P.inSize) ∧
    (∀ v w : Nat, v < X.vertexCount → w < X.vertexCount →
      X.adj v w = true →
        X.port v w < networkDegree X v ∧
        (∀ w₁ w₂ : Nat, w₁ < X.vertexCount → w₂ < X.vertexCount →
          X.adj v w₁ = true → X.adj v w₂ = true →
          X.port v w₁ = X.port v w₂ → w₁ = w₂)) ∧
    (∀ u v : Nat, u < X.vertexCount → v < X.vertexCount →
      X.ident u = X.ident v → u = v) ∧
    (∀ v : Nat, v < X.vertexCount →
      1 ≤ X.ident v ∧ X.ident v ≤ X.vertexCount ^ c)

/-- Finite code for what a node sees in `t` deterministic LOCAL rounds:
local vertex count and root, global network size `n`, Boolean adjacency,
input labels, unique identifiers, total ambient degrees, and directed
endpoint ports. -/
structure Observation where
  vertexCount : Nat
  root : Nat
  globalSize : Nat
  adj : Nat → Nat → Bool
  inLabel : Nat → Nat
  ident : Nat → Nat
  fullDegree : Nat → Nat
  port : Nat → Nat → Nat

/-- Observation list walk with endpoints and adjacent consecutive entries. -/
def ObservationIsWalk (O : Observation) (w : List Nat) (u v : Nat) : Prop :=
  (∀ x : Nat, x ∈ w → x < O.vertexCount) ∧
    w.head? = some u ∧ w.getLast? = some v ∧
    List.IsChain (fun a b => O.adj a b = true) w

/-- Bounded observation reachability: a walk of at most `k` edges. -/
def ObservationReachableWithin (O : Observation) (u v k : Nat) : Prop :=
  ∃ w : List Nat, ObservationIsWalk O w u v ∧ w.length ≤ k + 1

/-- Observation internal vertex degree via a filtered `Finset.range`. -/
def observationDegree (O : Observation) (v : Nat) : Nat :=
  ((Finset.range O.vertexCount).filter (fun w => O.adj v w = true)).card

/-- Observation adjacency is symmetric on live vertices. -/
def ObservationSymmetricAdj (O : Observation) : Prop :=
  ∀ u v : Nat, u < O.vertexCount → v < O.vertexCount →
    O.adj u v = O.adj v u

/-- Observation adjacency is irreflexive on live vertices. -/
def ObservationIrreflexiveAdj (O : Observation) : Prop :=
  ∀ u : Nat, u < O.vertexCount → O.adj u u = false

/-- Observation connectedness on live vertices. -/
def ObservationConnected (O : Observation) : Prop :=
  ∀ u v : Nat, u < O.vertexCount → v < O.vertexCount →
    ∃ w : List Nat, ObservationIsWalk O w u v

/-- Observation acyclicity with two-edge backtracking permitted. -/
def ObservationAcyclic (O : Observation) : Prop :=
  ∀ (w : List Nat) (u : Nat), u < O.vertexCount →
    ObservationIsWalk O w u u → 4 ≤ w.length → ¬ w.dropLast.Nodup

/-- Observation directed ports are locally injective and below the stored total degree. -/
def ObservationValidPorts (O : Observation) : Prop :=
  ∀ v w : Nat, v < O.vertexCount → w < O.vertexCount →
    O.adj v w = true →
      O.port v w < O.fullDegree v ∧
      (∀ w₁ w₂ : Nat, w₁ < O.vertexCount → w₂ < O.vertexCount →
        O.adj v w₁ = true → O.adj v w₂ = true →
        O.port v w₁ = O.port v w₂ → w₁ = w₂)

/-- An observation is structurally valid at radius `t`: a rooted tree ball
covering exactly the radius-`t` reachable vertices, with input labels in range,
internal degree below the stored total degree below `P.maxDegree`, valid ports,
exact stored degrees strictly inside the radius, and injective identifiers. -/
def ObservationWellFormed (P : LCLCode) (t : Nat) (O : Observation) : Prop :=
  O.root < O.vertexCount ∧
    ObservationSymmetricAdj O ∧
    ObservationIrreflexiveAdj O ∧
    ObservationConnected O ∧
    ObservationAcyclic O ∧
    (∀ v : Nat, v < O.vertexCount → ObservationReachableWithin O O.root v t) ∧
    (∀ v : Nat, v < O.vertexCount → O.inLabel v < P.inSize) ∧
    (∀ v : Nat, v < O.vertexCount →
      observationDegree O v ≤ O.fullDegree v ∧ O.fullDegree v ≤ P.maxDegree) ∧
    ObservationValidPorts O ∧
    (∀ v : Nat, v < O.vertexCount →
      (∃ k : Nat, k < t ∧ ObservationReachableWithin O O.root v k) →
      O.fullDegree v = observationDegree O v) ∧
    (∀ u v : Nat, u < O.vertexCount → v < O.vertexCount →
      O.ident u = O.ident v → u = v)

/-- A node's `t`-round view: `O` codes exactly the radius-`t` ball around
`center` via an existential finite bijection. Global vertex numbers reach the
eventual algorithm only through this correspondence; no canonical numbering
is required. Directed edge ports are preserved with endpoint orientation;
ports on nonedges are meaningless and unconstrained. -/
def IsRadiusViewOf (P : LCLCode) (t : Nat) (X : Network) (center : Nat)
    (O : Observation) : Prop :=
  center < X.vertexCount ∧
    ObservationWellFormed P t O ∧
    ∃ f : Nat → Nat, ∃ g : Nat → Nat,
      f O.root = center ∧
      (∀ i : Nat, i < O.vertexCount → f i < X.vertexCount) ∧
      (∀ i j : Nat, i < O.vertexCount → j < O.vertexCount →
        f i = f j → i = j) ∧
      (∀ i : Nat, i < O.vertexCount → g (f i) = i) ∧
      (∀ i : Nat, i < O.vertexCount →
        NetworkReachableWithin X center (f i) t) ∧
      (∀ x : Nat, x < X.vertexCount →
        NetworkReachableWithin X center x t →
        g x < O.vertexCount ∧ f (g x) = x) ∧
      (∀ x : Nat, x < X.vertexCount →
        NetworkReachableWithin X center x t →
        ∃ i : Nat, i < O.vertexCount ∧ f i = x) ∧
      O.globalSize = X.vertexCount ∧
      (∀ i j : Nat, i < O.vertexCount → j < O.vertexCount →
        O.adj i j = X.adj (f i) (f j)) ∧
      (∀ i : Nat, i < O.vertexCount → O.inLabel i = X.inLabel (f i)) ∧
      (∀ i : Nat, i < O.vertexCount → O.ident i = X.ident (f i)) ∧
      (∀ i : Nat, i < O.vertexCount →
        O.fullDegree i = networkDegree X (f i)) ∧
      (∀ i j : Nat, i < O.vertexCount → j < O.vertexCount →
        O.adj i j = true → O.port i j = X.port (f i) (f j))

/-- A listed pattern matches at `center`: the pattern codes exactly the
radius-`P.checkRadius` ball via an existential finite bijection, preserving
adjacency, input/output labels, total degrees, and directed edge ports with
endpoint orientation; ports on nonedges are meaningless and unconstrained. -/
def PatternMatches (P : LCLCode) (X : Network) (out : Nat → Nat)
    (center : Nat) (q : NeighborhoodCode) : Prop :=
  center < X.vertexCount ∧
    NeighborhoodWellFormed P q ∧
    ∃ f : Nat → Nat, ∃ g : Nat → Nat,
      f q.root = center ∧
      (∀ i : Nat, i < q.vertexCount → f i < X.vertexCount) ∧
      (∀ i j : Nat, i < q.vertexCount → j < q.vertexCount →
        f i = f j → i = j) ∧
      (∀ i : Nat, i < q.vertexCount → g (f i) = i) ∧
      (∀ i : Nat, i < q.vertexCount →
        NetworkReachableWithin X center (f i) P.checkRadius) ∧
      (∀ x : Nat, x < X.vertexCount →
        NetworkReachableWithin X center x P.checkRadius →
        g x < q.vertexCount ∧ f (g x) = x) ∧
      (∀ x : Nat, x < X.vertexCount →
        NetworkReachableWithin X center x P.checkRadius →
        ∃ i : Nat, i < q.vertexCount ∧ f i = x) ∧
      (∀ i j : Nat, i < q.vertexCount → j < q.vertexCount →
        q.adj i j = X.adj (f i) (f j)) ∧
      (∀ i : Nat, i < q.vertexCount → q.inLabel i = X.inLabel (f i)) ∧
      (∀ i : Nat, i < q.vertexCount → q.outLabel i = out (f i)) ∧
      (∀ i : Nat, i < q.vertexCount →
        q.fullDegree i = networkDegree X (f i)) ∧
      (∀ i j : Nat, i < q.vertexCount → j < q.vertexCount →
        q.adj i j = true → q.port i j = X.port (f i) (f j))

/-- Output labels lie below the output alphabet size on live vertices. -/
def OutputInRange (P : LCLCode) (X : Network) (out : Nat → Nat) : Prop :=
  ∀ v : Nat, v < X.vertexCount → out v < P.outSize

/-- Every live vertex sees some listed allowed pattern around it. With an
empty pattern list this is unsatisfiable on a positive network. -/
def LocallyAccepted (P : LCLCode) (X : Network) (out : Nat → Nat) : Prop :=
  OutputInRange P X out ∧
    ∀ v : Nat, v < X.vertexCount →
      ∃ q : NeighborhoodCode, q ∈ P.patterns ∧ PatternMatches P X out v q

/-- Explicit rooted labeled isomorphism of observations, preserving global
size, root, graph, input labels, identifiers, full degrees, and directed
edge ports with endpoint orientation. Ports on nonedges are meaningless:
no condition is imposed on them, so two observations differing only in
nonedge port garbage are equivalent. -/
def ObservationEquivalent (O O' : Observation) : Prop :=
  O.globalSize = O'.globalSize ∧
    O.vertexCount = O'.vertexCount ∧
    ∃ f : Nat → Nat, ∃ g : Nat → Nat,
      f O.root = O'.root ∧
      (∀ i : Nat, i < O.vertexCount → f i < O'.vertexCount) ∧
      (∀ j : Nat, j < O'.vertexCount → g j < O.vertexCount) ∧
      (∀ i : Nat, i < O.vertexCount → g (f i) = i) ∧
      (∀ j : Nat, j < O'.vertexCount → f (g j) = j) ∧
      (∀ i j : Nat, i < O.vertexCount → j < O.vertexCount →
        f i = f j → i = j) ∧
      (∀ j : Nat, j < O'.vertexCount →
        ∃ i : Nat, i < O.vertexCount ∧ f i = j) ∧
      (∀ i j : Nat, i < O.vertexCount → j < O.vertexCount →
        O.adj i j = O'.adj (f i) (f j)) ∧
      (∀ i : Nat, i < O.vertexCount → O.inLabel i = O'.inLabel (f i)) ∧
      (∀ i : Nat, i < O.vertexCount → O.ident i = O'.ident (f i)) ∧
      (∀ i : Nat, i < O.vertexCount →
        O.fullDegree i = O'.fullDegree (f i)) ∧
      (∀ i j : Nat, i < O.vertexCount → j < O.vertexCount →
        O.adj i j = true → O.port i j = O'.port (f i) (f j))

/-! ## Effective encodings over `List Computability.Γ'`

Framed self-delimiting encodings: each natural is a `bra`-`ket` block around
its binary `Γ'` encoding (which never uses `bra`, `ket`, `comma`, or `blank`),
each Boolean is a `bra`-`bit`-`ket` block, blocks are joined with `comma`
separators, and each record is wrapped in an outer `bra`-`ket` frame. Every
block count (vertex counts, pattern-list length) is stored explicitly up
front, so blocks are self-delimiting. Only the live prefix (indices below
`vertexCount`, patterns in the list) is semantic; values outside it are not
encoded. Nonedge ports are normalized to zero. -/

/-- Encode a natural as one framed `bra`-`ket` block over `Γ'`. -/
def frameNat (n : Nat) : List Computability.Γ' :=
  Computability.Γ'.bra :: Computability.encodingNatΓ'.encode n ++
    [Computability.Γ'.ket]

/-- Encode a Boolean as one framed `bra`-`bit`-`ket` block over `Γ'`. -/
def frameBool (b : Bool) : List Computability.Γ' :=
  [Computability.Γ'.bra, Computability.Γ'.bit b, Computability.Γ'.ket]

/-- Join framed blocks with `comma` separators. -/
def joinBlocks : List (List Computability.Γ') → List Computability.Γ'
  | [] => []
  | [b] => b
  | b :: bs => b ++ Computability.Γ'.comma :: joinBlocks bs

/-- Encode the live prefix `f 0, …, f (n - 1)` as comma-separated framed nats. -/
def encodeNatVec (f : Nat → Nat) (n : Nat) : List Computability.Γ' :=
  joinBlocks ((List.range n).map (fun i => frameNat (f i)))

/-- Encode the live `n × n` adjacency prefix, row-major, as framed Booleans. -/
def encodeAdjMatrix (adj : Nat → Nat → Bool) (n : Nat) :
    List Computability.Γ' :=
  joinBlocks
    ((List.range n).flatMap (fun i => (List.range n).map (fun j => frameBool (adj i j))))

/-- Encode live directed ports, normalizing nonedge entries to zero. -/
def encodePortMatrix (adj : Nat → Nat → Bool) (port : Nat → Nat → Nat)
    (n : Nat) : List Computability.Γ' :=
  joinBlocks
    ((List.range n).flatMap (fun i =>
      (List.range n).map (fun j => frameNat (if adj i j = true then port i j else 0))))

/-- Framed encoding of a neighborhood pattern: counts, root, every live input
label, output label, and total degree, the live adjacency matrix, and live
edge ports (nonedges normalized to zero). -/
def encodeNeighborhoodCode (q : NeighborhoodCode) : List Computability.Γ' :=
  Computability.Γ'.bra ::
    joinBlocks
      [frameNat q.vertexCount, frameNat q.root,
        encodeNatVec q.inLabel q.vertexCount,
        encodeNatVec q.outLabel q.vertexCount,
        encodeNatVec q.fullDegree q.vertexCount,
        encodeAdjMatrix q.adj q.vertexCount,
        encodePortMatrix q.adj q.port q.vertexCount] ++
    [Computability.Γ'.ket]

/-- Framed encoding of an observation: counts, root, global size `n`, every
live input label, identifier, and total degree, the live adjacency matrix,
and live edge ports (nonedges normalized to zero). -/
def encodeObservation (O : Observation) : List Computability.Γ' :=
  Computability.Γ'.bra ::
    joinBlocks
      [frameNat O.vertexCount, frameNat O.root, frameNat O.globalSize,
        encodeNatVec O.inLabel O.vertexCount,
        encodeNatVec O.ident O.vertexCount,
        encodeNatVec O.fullDegree O.vertexCount,
        encodeAdjMatrix O.adj O.vertexCount,
        encodePortMatrix O.adj O.port O.vertexCount] ++
    [Computability.Γ'.ket]

/-- Framed encoding of an LCL: alphabet sizes, degree and radius bounds, the
pattern count, then every listed pattern encoding. -/
def encodeLCLCode (P : LCLCode) : List Computability.Γ' :=
  Computability.Γ'.bra ::
    joinBlocks
      [frameNat P.inSize, frameNat P.outSize, frameNat P.maxDegree,
        frameNat P.checkRadius, frameNat P.patterns.length,
        joinBlocks (P.patterns.map encodeNeighborhoodCode)] ++
    [Computability.Γ'.ket]

/-- Binary `Γ'` encoding of a natural (output alphabet for local rules). -/
def encodeNat : Nat → List Computability.Γ' :=
  Computability.encodingNatΓ'.encode

/-- Single-symbol `Γ'` encoding of a Boolean (output alphabet for classifiers). -/
def encodeBool : Bool → List Computability.Γ' :=
  fun b => [Computability.inclusionBoolΓ' b]

/-! ## Uniform local rules, production, and constant-round solvability -/

/-- A uniform deterministic local rule maps an observation to an output label.
LOCAL computation time is unbounded; only Turing-computability is required. -/
def IsComputableRule (rule : Observation → Nat) : Prop :=
  Nonempty (Turing.TM2Computable encodeObservation encodeNat rule)

/-- A rule is invariant if isomorphic observations give the same output.
Since `ObservationEquivalent` ignores nonedge ports, no invariant rule can
inspect nonedge port garbage. -/
def RuleInvariant (rule : Observation → Nat) : Prop :=
  ∀ O O' : Observation, ObservationEquivalent O O' → rule O = rule O'

/-- The rule non-vacuously produces `out` at radius `t`: outputs are in range,
and at every live vertex at least one valid radius view exists and every
valid radius view maps under the rule to the vertex output, so arbitrary
observation numbering cannot choose the result. -/
def ProducesAt (P : LCLCode) (t : Nat) (X : Network) (rule : Observation → Nat)
    (out : Nat → Nat) : Prop :=
  OutputInRange P X out ∧
    ∀ v : Nat, v < X.vertexCount →
      (∃ O : Observation, IsRadiusViewOf P t X v O) ∧
      (∀ O : Observation, IsRadiusViewOf P t X v O → rule O = out v)

/-- Constant-round solvability on trees: fixed round count `t`, fixed positive
identifier exponent `c` (with `0 < c`), and one computable invariant rule,
uniform across all network sizes, producing a locally accepted labeling on
every valid network.
With an empty (or otherwise unsatisfiable) pattern list, `LocallyAccepted`
is unsatisfiable on positive networks, so such LCLs are not solvable. -/
def ConstantRoundSolvableOnTrees (P : LCLCode) : Prop :=
  ∃ t c, 0 < c ∧ ∃ rule : Observation → Nat,
    IsComputableRule rule ∧ RuleInvariant rule ∧
    ∀ X : Network, ValidNetwork P c X →
      ∃ out : Nat → Nat,
        ProducesAt P t X rule out ∧ LocallyAccepted P X out

/-- The positive open conjecture in effective form (not Lean's classical
`Decidable`): a Turing-computable classifier over the framed LCL encoding
decides constant-round solvability on trees for well-formed LCLs. -/
def conjecture : Prop :=
  ∃ classify : LCLCode → Bool,
    Nonempty (Turing.TM2Computable encodeLCLCode encodeBool classify) ∧
    ∀ P, WellFormed P →
      (classify P = true ↔ ConstantRoundSolvableOnTrees P)

end OpenConjectures.ComputerScience.ConstantRoundLCLTreeDecidability
