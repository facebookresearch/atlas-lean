/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNDIRECTED FLOW WITH LOWER BOUNDS with non-integral flows is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 216, problem [ND37] UNDIRECTED FLOW
WITH LOWER BOUNDS, comment: "Problem is NP-complete in the strong sense, even if
non-integral flows are allowed";
A. Itai, "Two-commodity flow", Journal of the ACM 25 (1978), 596-611,
doi:10.1145/322092.322100 (the reference Garey and Johnson give for [ND37]).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegralDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral

open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-!
# UNDIRECTED FLOW WITH LOWER BOUNDS with non-integral flows is NP-complete

INSTANCE: a graph `G = (V, E)`, specified vertices `s` and `t`, a capacity `c(e) ∈ ℤ⁺` and a
lower bound `l(e) ∈ ℤ₀⁺` for each `e ∈ E`, and a requirement `R ∈ ℤ⁺`. QUESTION: is there a
flow function `f : {(u, v), (v, u) : {u, v} ∈ E} → ℝ`, nonnegative but not necessarily integral,
such that for each `{u, v} ∈ E` either `f(u, v) = 0` or `f(v, u) = 0`,
`l({u, v}) ≤ max (f(u, v), f(v, u)) ≤ c({u, v})`, flow is conserved at every vertex other than
`s` and `t`, and the net flow into `t` is at least `R`?

This is UNDIRECTED FLOW WITH LOWER BOUNDS
(`WantedExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsWanted`) with the flow values
allowed to be arbitrary nonnegative reals instead of nonnegative integers. The instance, its
`WellFormed`, the graph `Graph`, the symmetric capacity `capacity` and the lower bound
`lowerBound` are reused unchanged; only the flow's codomain changes, from `ℕ` to `ℝ`
(nonnegativity is part of `IsFeasibleFlow`). The capacities, lower bounds and requirement are
still integers in binary.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP when non-integral flows are allowed.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted undirectedFlowWithLowerBoundsNonIntegral_mem_NP :
    nonIntegralDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to UNDIRECTED FLOW WITH LOWER BOUNDS when non-integral flows are allowed.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND37], comment; Itai (1978). -/
public theorem_wanted satDec_polyManyOneRed_undirectedFlowWithLowerBoundsNonIntegral :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonIntegralDec

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral
