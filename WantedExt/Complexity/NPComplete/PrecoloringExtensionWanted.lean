/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PRECOLORING EXTENSION is NP-complete

Source:
M. Biro, M. Hujter, and Z. Tuza, "Precoloring extension. I. Interval graphs", Discrete
Mathematics 100 (1992), 267-279 (NP-completeness on interval graphs, hence on general graphs);
hardness also follows directly from Garey-Johnson CHROMATIC NUMBER (GT4) by taking the
precoloring to be empty.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecoloringExtensionDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension

/-!
# PRECOLORING EXTENSION is NP-complete

An undirected graph, a partial coloring (0 means uncolored, `k + 1` means color `k`), and a
bound `K`. The question is whether the partial coloring extends to a proper coloring with
colors `0, …, K - 1`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3-COLOR (`Cslib.Complexity.Karp.col3Dec`).
-/

/-- **PRECOLORING EXTENSION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted precoloringExtension_mem_NP :
    precoloringExtensionDec ∈ Cslib.Complexity.NP

/-- **3-COLOR reduces to PRECOLORING EXTENSION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. Biro, M. Hujter, and Z. Tuza, "Precoloring extension. I.
Interval graphs", Discrete Mathematics 100 (1992), 267-279 (NP- completeness on interval graphs,
hence on general graphs); hardness also follows directly from Garey-Johnson CHROMATIC NUMBER (GT4)
by taking the precoloring to be empty. -/
public theorem_wanted col3Dec_polyManyOneRed_precoloringExtension :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.col3Dec precoloringExtensionDec

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension
