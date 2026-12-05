/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# THRESHOLD EDITING is NP-complete

Source:
P. G. Drange, M. S. Dregi, D. Lokshtanov and B. D. Sullivan, "On the threshold of
intractability", Journal of Computer and System Sciences 124 (2022), 1-25,
doi:10.1016/j.jcss.2021.09.003 (conference version: ESA 2015, LNCS 9294, 411-423).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThresholdEditingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThresholdEditing

/-!
# THRESHOLD EDITING is NP-complete

INSTANCE: a graph `G = (V, E)` and a nonnegative integer `K`. QUESTION: can `G` be transformed
into a threshold graph by adding and deleting at most `K` edges?

The edited graph is a graph `H` on the same vertex set `V`; the edits are the edges in exactly
one of `G` and `H`, the symmetric difference of the edge sets, so the question is whether some
threshold graph `H` on `V` has `|E(G) ∆ E(H)| ≤ K`. "Threshold graph" is the Chvátal-Hammer
definition shared with `WantedExt.Complexity.NPComplete.ThresholdNumberWanted`
(`ThresholdNumber.IsThresholdGraph`: real weights `a` and a bound `b` such that a vertex set is a
clique exactly when its weight is at most `b`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **THRESHOLD EDITING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted thresholdEditing_mem_NP :
    thresholdEditingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to THRESHOLD EDITING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Drange, Dregi, Lokshtanov and Sullivan (2022). -/
public theorem_wanted satDec_polyManyOneRed_thresholdEditing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec thresholdEditingDec

end MetaMathlibExt.Complexity.NPComplete.ThresholdEditing
