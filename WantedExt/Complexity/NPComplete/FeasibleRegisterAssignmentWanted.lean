/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEASIBLE REGISTER ASSIGNMENT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 272, problem [PO2]
FEASIBLE REGISTER ASSIGNMENT;
R. Sethi, "Complete register allocation problems", SIAM Journal on Computing 4
(1975), 226-248, doi:10.1137/0204020.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment

open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

/-!
# FEASIBLE REGISTER ASSIGNMENT is NP-complete

INSTANCE: a directed acyclic graph `G = (V, A)`, a positive integer `K`, and a register
assignment `f : V → {R₁, R₂, ..., R_K}`. QUESTION: is there a computation for `G` using the
given register assignment, i.e., an ordering `v₁, v₂, ..., vₙ` of `V` and a sequence
`S₀, S₁, ..., Sₙ` of subsets of `V` that satisfies all the properties given in REGISTER
SUFFICIENCY and that in addition satisfies, for `1 ≤ j ≤ K` and `1 ≤ i ≤ n`, there is at most
one vertex `u ∈ Sᵢ` for which `f(u) = R_j`?

The digraph, its well-formedness and the properties of a computation are those of
`MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency` ([PO1]): an arc `(v, u)` says that
`u` is an operand of `v`; the ordering is a permutation `v` of `Fin n`; `S k` is `Sₖ`;
`|Sᵢ| ≤ K`, `S₀ = ∅`, `Sₙ` contains every vertex of in-degree `0`, and for each step
`vᵢ ∈ Sᵢ`, `Sᵢ - {vᵢ} ⊆ Sᵢ₋₁`, and `Sᵢ₋₁` contains every operand of `vᵢ`. The register
assignment is a list giving, for each vertex `u`, the index `f u < K` of its register
(`R_{f u + 1}`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **FEASIBLE REGISTER ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted feasibleRegisterAssignment_mem_NP :
    feasibleRegisterAssignmentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to FEASIBLE REGISTER ASSIGNMENT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO2]; Sethi (1975). -/
public theorem_wanted satDec_polyManyOneRed_feasibleRegisterAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feasibleRegisterAssignmentDec

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment
