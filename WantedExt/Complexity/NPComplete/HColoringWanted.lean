/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# H-COLORING is NP-complete for every fixed non-bipartite H

Source:
P. Hell and J. Nešetřil, "On the complexity of H-coloring", Journal of Combinatorial Theory,
Series B 48 (1990), 92-110, doi:10.1016/0095-8956(90)90132-J.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HColoringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

/-!
# H-COLORING is NP-complete for every fixed non-bipartite H

For a fixed simple graph `H`: INSTANCE: a graph `G = (V, E)`. QUESTION: is there an
`H`-coloring of `G`, that is, a homomorphism `G → H` (a map `V(G) → V(H)` sending every edge of
`G` to an edge of `H`)? Hell and Nešetřil prove this NP-complete whenever `H` is not bipartite
(when `H` is bipartite it is solvable in polynomial time).

`H` is not part of the instance: it is the pattern `(m, hs)` (vertices `Fin m`, simple edge list
`hs`), a parameter of the decision problem `hColoringDec m hs`, and the theorem is stated for
every pattern satisfying `ValidPattern`: `hs` is a simple edge list and `H` is not bipartite
(Mathlib's `SimpleGraph.IsBipartite`, that is, not 2-colorable). The question and the
well-formedness condition are those of `WantedExt.Complexity.NPComplete.GraphHomomorphismWanted`
applied to the instance with that fixed target (`withPattern`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **H-COLORING belongs to NP for every fixed non-bipartite `H`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted hColoring_mem_NP (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    hColoringDec m hs ∈ Cslib.Complexity.NP

/-- **SAT reduces to H-COLORING for every fixed non-bipartite `H`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hell and Nešetřil (1990). -/
public theorem_wanted satDec_polyManyOneRed_hColoring (m : ℕ) (hs : List (ℕ × ℕ))
    (hH : ValidPattern m hs) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (hColoringDec m hs)

end MetaMathlibExt.Complexity.NPComplete.HColoring
