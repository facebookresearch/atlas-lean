/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STEINER PROBLEM IN PHYLOGENY (maximum parsimony for binary sequences) is NP-complete

Source:
L. R. Foulds and R. L. Graham, "The Steiner problem in phylogeny is NP-complete", Advances in
Applied Mathematics 3(1) (1982), 43-49, doi:10.1016/S0196-8858(82)80004-3;
N. Misra, G. Blelloch, R. Ravi, and R. Schwartz, "Generalized Buneman pruning for inferring the
most parsimonious multi-state phylogeny", arXiv:0910.1830 (maximum parsimony is NP-hard
[Foulds and Graham] and, for discrete characters, equivalent to finding a minimum Steiner tree
displaying the input taxa).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

/-!
# STEINER PROBLEM IN PHYLOGENY (maximum parsimony for binary sequences) is NP-complete

INSTANCE: a set of species, each given by a binary sequence of length `m`, and an integer `K`.
QUESTION: is there a phylogenetic tree whose vertices are labeled by binary sequences of length
`m`, containing every species, whose total length (the sum over its edges of the Hamming
distance between the endpoint labels) is at most `K`?

This is the Steiner tree problem in the hypercube `Q_m` (`SimpleGraph.hypercubeGraph m`,
vertices `Fin m → Bool`, edges between sequences at Hamming distance `1`): a tree of total
Hamming length `L` becomes a subtree of `Q_m` with at most `L` edges by subdividing each edge
along a shortest path, and a subtree of `Q_m` is such a tree of total length its edge count. The
question is stated in that form: some subgraph of `Q_m` that is a tree contains every species
and has at most `K` edges. The species are listed explicitly, at least one of them.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **STEINER PROBLEM IN PHYLOGENY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted steinerProblemInPhylogeny_mem_NP :
    steinerProblemInPhylogenyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to STEINER PROBLEM IN PHYLOGENY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Foulds and Graham (1982). -/
public theorem_wanted satDec_polyManyOneRed_steinerProblemInPhylogeny :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerProblemInPhylogenyDec

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
