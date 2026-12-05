/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
OWR-2489-003: in a single-source network satisfying the no-bottleneck
condition, every splittable demand flow admits an unsplittable flow for the
same demands that overflows each edge by at most the maximum demand and
costs no more.

Networks are finite (`Fin` vertices/edges) with rational capacities, costs,
and demands. A splittable flow assigns each edge a nonnegative rational
value with flow conservation against the source/sink supplies. An
unsplittable flow additionally routes each demand along a single
source-sink path. The conjecture bounds the per-edge overflow by `dmax`
and the total cost.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Rat.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped BigOperators

namespace MathlibExt.ComputerScience.UnsplittableFlowConversionWanted

/-! Source record `OWR-2489-003`. -/

/-- A single-source multi-sink network with rational data. -/
structure Network where
  /-- The number of vertices; the vertices are `Fin V`. -/
  V : ℕ
  /-- The number of directed edges; the edges are `Fin E`. -/
  E : ℕ
  /-- The number of demands; demand `i : Fin S` is delivered to `sink i`. -/
  S : ℕ
  /-- The tail vertex of each edge. -/
  src : Fin E → Fin V
  /-- The head vertex of each edge. -/
  tgt : Fin E → Fin V
  /-- The capacity of each edge. -/
  cap : Fin E → ℚ
  /-- The cost per unit of flow on each edge. -/
  cost : Fin E → ℚ
  /-- The common source vertex of all demands. -/
  source : Fin V
  /-- The vertex to which each demand is delivered; distinct demands may share a vertex. -/
  sink : Fin S → Fin V
  /-- The amount of each demand. -/
  dem : Fin S → ℚ

/-- Net supply required at a vertex: total demand at the source, minus the
demands sunk at each sink, zero elsewhere. -/
def supply (N : Network) (v : Fin N.V) : ℚ :=
  (if v = N.source then ∑ i : Fin N.S, N.dem i else 0) -
    ∑ i ∈ Finset.univ.filter (fun i => N.sink i = v), N.dem i

/-- Net outflow of `x` at `v`. -/
def outflow (N : Network) (x : Fin N.E → ℚ) (v : Fin N.V) : ℚ :=
  (∑ e ∈ Finset.univ.filter (fun e => N.src e = v), x e) -
    (∑ e ∈ Finset.univ.filter (fun e => N.tgt e = v), x e)

/-- A splittable flow: nonnegative edge values meeting every vertex supply. -/
def IsFlow (N : Network) (x : Fin N.E → ℚ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ v, outflow N x v = supply N v

/-- A simple directed path from `s` to `t`: consecutive edges link, the
first starts at `s`, the last ends at `t`, and no vertex repeats (empty
paths only join a vertex to itself). -/
def IsPath (N : Network) (s t : Fin N.V) (p : List (Fin N.E)) : Prop :=
  List.IsChain (fun e₁ e₂ => N.tgt e₁ = N.src e₂) p ∧
  List.Nodup (s :: p.map N.tgt) ∧
  (∀ e, p.head? = some e → N.src e = s) ∧
  (∀ e, p.getLast? = some e → N.tgt e = t) ∧
  (p = [] → s = t)

/-- An unsplittable flow: each demand rides a single source-sink path. -/
def IsUnsplittable (N : Network) (y : Fin N.E → ℚ) : Prop :=
  ∃ paths : Fin N.S → List (Fin N.E),
    (∀ i, IsPath N N.source (N.sink i) (paths i)) ∧
    ∀ e, y e = ∑ i ∈ Finset.univ.filter (fun i => e ∈ paths i), N.dem i

/-- Maximum demand (`0` when there are no sinks). -/
def dmax (N : Network) : ℚ :=
  (List.finRange N.S).foldl (fun m i => max m (N.dem i)) 0

/-- Total cost of a flow. -/
def totalCost (N : Network) (x : Fin N.E → ℚ) : ℚ :=
  ∑ e : Fin N.E, N.cost e * x e

/-- Valid networks: strictly positive demands, nonnegative costs, and
sinks away from the source (standard flow conventions; the source record
is silent on signs). -/
def IsValid (N : Network) : Prop :=
  (∀ i, 0 < N.dem i) ∧ (∀ e, 0 ≤ N.cost e) ∧
    ∀ i, N.sink i ≠ N.source

/-- A flow respects edge capacities. -/
def IsCapacityFeasible (N : Network) (x : Fin N.E → ℚ) : Prop :=
  ∀ e, x e ≤ N.cap e

/-- [OWR-2489-003] Under the no-bottleneck condition, every capacity-feasible
splittable flow converts to an unsplittable flow overflowing each edge by
at most `dmax` at no greater cost (the output keeps the relaxed bound). -/
def conjecture : Prop :=
  ∀ N : Network, IsValid N →
    ∀ x : Fin N.E → ℚ, IsFlow N x → IsCapacityFeasible N x →
      (∀ i e, N.dem i ≤ N.cap e) →
      ∃ y : Fin N.E → ℚ, IsFlow N y ∧ IsUnsplittable N y ∧
        (∀ e, y e ≤ x e + dmax N) ∧ totalCost N y ≤ totalCost N x

/--
Resolved false: Refuted: Rybin's 2026 seven-vertex counterexample, Isabelle-verified in the
Archive of Formal Proofs, has a fractional flow of cost 58 for which every unsplittable flow
within fractional load plus d_max costs at least 60. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: A. Freitas Ramos, D.
Barros Hulak, R. J. G. B. de Queiroz, A Formal Counterexample to the Cost-Preserving
Single-Source Unsplittable Flow Conjecture, Archive of Formal Proofs (2026),
https://isa-afp.org/entries/Dinitz_Garg_Goemans_Counterexample.html. Moved from
`OpenConjectures/ComputerScience/UnsplittableFlowConversion`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.ComputerScience.UnsplittableFlowConversionWanted
