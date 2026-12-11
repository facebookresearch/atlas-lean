/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MarkedPathFlow

/-!
# Max-flow bounds for marked-path abundance

The OR-Quant interval and its reduction to two maximum-flow oracle calls.
-/

@[expose] public section

namespace WantedExt.Biology.ORQuantBoundsWanted

open MathlibExt.Combinatorics.Graph.ArcNetwork

/-- A labeled input arc with a stored marking bit; capacities are real-valued. -/
structure ArcRecord (V E : Type) where
  label : E
  tail : V
  head : V
  capacity : ℝ
  marked : Bool

/-- An explicitly listed network supplied to a maximum-flow oracle. Arc positions retain
parallel arcs separately; the label field records their original identities. -/
structure FlowQuery (V E : Type) where
  vertices : List V
  arcs : List (ArcRecord V E)
  source : V
  sink : V

/-- Mathematical semantics of a maximum-flow query, using the existing arc-flow model. -/
noncomputable def queryValue {V E : Type} [Fintype V] [DecidableEq V]
    (q : FlowQuery V E) : ℝ :=
  maximumArcFlowValue (fun i : Fin q.arcs.length => (q.arcs.get i).tail)
    (fun i => (q.arcs.get i).head) (fun i => (q.arcs.get i).capacity) q.source q.sink

/-- An oracle program. A `step` charges one constant-size record read, marking-bit test,
record/list-cell write, or scalar subtraction in a unit-cost real RAM model. Oracle calls
are separate instructions; their running times are excluded from these local steps. -/
inductive FlowProgram (V E : Type) where
  | result : ℝ × ℝ → FlowProgram V E
  | step : FlowProgram V E → FlowProgram V E
  | maxFlow : FlowQuery V E → (ℝ → FlowProgram V E) → FlowProgram V E

/-- Execute a program with an oracle, returning its answer, local steps, and query count. -/
def execute {V E : Type} (oracle : FlowQuery V E → ℝ) :
    FlowProgram V E → (ℝ × ℝ) × ℕ × ℕ
  | .result bounds => (bounds, 0, 0)
  | .step p =>
      let r := execute oracle p
      (r.1, r.2.1 + 1, r.2.2)
  | .maxFlow q next =>
      let r := execute oracle (next (oracle q))
      (r.1, r.2.1, r.2.2 + 1)

/-- Copy the old vertices into `Option V`, charging a read, embedding, and list-cell write
per vertex. The empty-list case charges one termination step. -/
def copyVertices {V E : Type} : List V →
    (List (Option V) → FlowProgram (Option V) E) → FlowProgram (Option V) E
  | [], next => .step (next [])
  | v :: vs, next =>
      .step (copyVertices vs (fun rest => .step (.step (next (some v :: rest)))))

/-- Scan tagged arc records once. Each iteration charges a read and a marking-bit test,
then one redirected-record write and, for unmarked arcs, one avoiding-record write.
Both output records retain the original label, tail, and capacity. -/
def splitArcs {V E : Type} : List (ArcRecord V E) →
    (List (ArcRecord (Option V) E) → List (ArcRecord (Option V) E) →
      FlowProgram (Option V) E) → FlowProgram (Option V) E
  | [], next => .step (next [] [])
  | a :: arcs, next =>
      .step (.step (splitArcs arcs (fun minus plus =>
        if a.marked then
          .step (next minus (⟨a.label, some a.tail, none, a.capacity, false⟩ :: plus))
        else
          let b : ArcRecord (Option V) E :=
            ⟨a.label, some a.tail, some a.head, a.capacity, false⟩
          .step (.step (next (b :: minus) (b :: plus))))))

/-- Construct the deletion and head-redirection networks, call maximum flow on each,
and subtract the avoiding value from the supplied total flow. Input marking bits are
already stored in the arc records, so testing a mark costs one step. -/
def orQuantProgram {V E : Type} (vertices : List V) (arcs : List (ArcRecord V E))
    (s t : V) (U : ℝ) : FlowProgram (Option V) E :=
  copyVertices vertices (fun vs => splitArcs arcs (fun minus plus =>
    .step (.maxFlow ⟨vs, minus, some s, some t⟩ (fun avoiding =>
      .maxFlow ⟨none :: vs, plus, some s, none⟩ (fun firstHit =>
        .step (.result (U - avoiding, firstHit)))))))

/-- **Max-flow bounds on good flow over all decompositions (OR-Quant).** In a finite DAG
with distinct source `s` and sink `t`, nonnegative real arc loads `f`, and conservation
away from the terminals, the attainable good-flow values form the closed interval
`[U - maximumAvoidingFlow, maximumFirstHitFlow]`, where `U` is the net outflow of `f` at `s`
(the total flow, since no arc enters `s`), with both endpoints attained.
The source/sink convention is explicit: no arc enters `s` and no arc leaves `t`.
A strictly increasing natural-number rank expresses acyclicity. Existing walk
and traversal-volume definitions therefore describe paths and edge-membership loads;
`markedPathWeight` counts each good path's coefficient once, even with several marked arcs.

The reduction is also specified on duplicate-free vertex and arc listings, with a stored
marking bit per input arc. Its unit-cost real RAM oracle program constructs both auxiliary
networks in at most `3 |V| + 4 |E| + 4` local steps (including final subtraction), and makes
exactly two maximum-flow queries. An oracle must return the existing mathematical maximum
flow of the network it receives; no correctness or complexity conclusion is assumed.
Thus the remaining running time is that of these two maximum-flow computations.

For transcript quantification, this interval is the range of total abundance of transcripts
using at least one selected splice junction, among decompositions explaining the same flow.

Source: H. Zheng, C. Ma and C. Kingsford, *Deriving ranges of optimal estimated transcript
expression due to nonidentifiability*, Journal of Computational Biology 29(2):121–139
(2022), §2.4.1, Definitions 2–6, Lemma 2 and Theorems 1, 3 (Diff-Flow), 4 (Split-Flow),
<https://doi.org/10.1089/cmb.2021.0444>. -/
public theorem_wanted orQuant_eq_maxFlow_interval
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (s t : V) (hst : s ≠ t)
    (rank : V → ℕ) (hdag : ∀ e, rank (tail e) < rank (head e))
    (hsource : ∀ e, head e ≠ s) (hsink : ∀ e, tail e ≠ t)
    (f : E → ℝ) (hnonneg : ∀ e, 0 ≤ f e)
    (hconservation : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec f v = 0)
    (M : Finset E) (U : ℝ) (hU : U = -((incidenceMatrix tail head).mulVec f s))
    (vertices : List V) (hvertices : vertices.Nodup) (hV : ∀ v, v ∈ vertices)
    (edges : List E) (hedges : edges.Nodup) (hE : ∀ e, e ∈ edges)
    (arcs : List (ArcRecord V E))
    (harcs : arcs = edges.map (fun e => ⟨e, tail e, head e, f e, decide (e ∈ M)⟩))
    (oracle : FlowQuery (Option V) E → ℝ)
    (horacle : ∀ q, oracle q = queryValue q) :
    let attainable := attainableMarkedWeights tail head s t f M
    let lower := U - maximumAvoidingFlow tail head f s t M
    let upper := maximumFirstHitFlow tail head f s M
    attainable = Set.Icc lower upper ∧
      IsLeast attainable lower ∧ IsGreatest attainable upper ∧
      let run := execute oracle (orQuantProgram vertices arcs s t U)
      run.1 = (lower, upper) ∧
        run.2.1 ≤ 3 * Fintype.card V + 4 * Fintype.card E + 4 ∧ run.2.2 = 2

end WantedExt.Biology.ORQuantBoundsWanted
