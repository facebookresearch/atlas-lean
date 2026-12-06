/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM EDGE-COST FLOW is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND32] MINIMUM EDGE-COST FLOW (p. 214;
credited there to S. Even and D. S. Johnson, 1977, unpublished; transformation from X3C).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)

/-!
# MINIMUM EDGE-COST FLOW is NP-complete

INSTANCE: a directed graph `G = (V, A)`, specified vertices `s` and `t`, a capacity
`c(a) ∈ ℤ⁺` and a price `p(a) ∈ ℤ₀⁺` for each `a ∈ A`, a requirement `R ∈ ℤ⁺`, and a bound
`B ∈ ℤ⁺`.
QUESTION: is there a flow function `f : A → ℤ₀⁺` such that (1) `f(a) ≤ c(a)` for all `a ∈ A`,
(2) for each `v ∈ V - {s, t}`, `∑_{(u, v) ∈ A} f((u, v)) = ∑_{(v, u) ∈ A} f((v, u))`, i.e., flow is
"conserved" at `v`, (3) `∑_{(u, t) ∈ A} f((u, t)) - ∑_{(t, u) ∈ A} f((t, u)) ≥ R`, i.e., the net
flow into `t` is at least `R`, and (4) if `A' = {a ∈ A : f(a) ≠ 0}`, then `∑_{a ∈ A'} p(a) ≤ B`?

Vertices are `0, ..., n - 1`, and arcs are listed as `(tail, head, capacity, price)`. A flow is a
function `f : Fin n → Fin n → ℕ` on ordered pairs of vertices; conditions (1) and (2) are
MathlibExt's `IsFeasibleFlow` for the capacity `capacity i u v` (`0` off the arcs, so `f`
vanishes there), as in `DirectedTwoCommodityIntegralFlowWanted`. Numbers use the binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM EDGE-COST FLOW belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minimumEdgeCostFlow_mem_NP :
    minimumEdgeCostFlowDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM EDGE-COST FLOW.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND32] (Even and Johnson, 1977,
unpublished). -/
public theorem_wanted satDec_polyManyOneRed_minimumEdgeCostFlow :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumEdgeCostFlowDec

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow
