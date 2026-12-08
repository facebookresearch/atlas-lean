/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOXICITY AT MOST 2 is NP-complete

Source:
J. Kratochvíl, "A special planar satisfiability problem and a consequence of its
NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252,
doi:10.1016/0166-218X(94)90143-0 (abstract: NP-completeness "of recognizing several classes of
intersection graphs of geometric objects in the plane, including grid intersection graphs and
graphs of boxicity two").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoxicityTwoDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoxicityTwo

/-!
# BOXICITY AT MOST 2 is NP-complete

INSTANCE: a graph `G = (V, E)`. QUESTION: is the boxicity of `G` at most `2`, i.e., is `G` the
intersection graph of a family of axis-parallel rectangles in the plane, one per vertex, two
distinct vertices being adjacent exactly when their rectangles intersect?

A closed axis-parallel rectangle `[x₁, x₂] × [y₁, y₂]` is the order interval
`Set.Icc (x₁, y₁) (x₂, y₂)` of `ℝ × ℝ` with its componentwise order; it is nonempty when
`(x₁, y₁) ≤ (x₂, y₂)`. This mirrors the interval representation of `IsIntervalGraph` in
`IntervalGraphCompletionWanted` (closed intervals `Set.Icc` of `ℝ`, adjacency iff the
intervals meet), one dimension up. Graphs of boxicity `0` (complete graphs) and `1` (interval
graphs) are included, as "at most 2" requires.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BOXICITY AT MOST 2 belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted boxicityTwo_mem_NP :
    boxicityTwoDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BOXICITY AT MOST 2.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kratochvíl (1994). -/
public theorem_wanted satDec_polyManyOneRed_boxicityTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boxicityTwoDec

end MetaMathlibExt.Complexity.NPComplete.BoxicityTwo
