/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MIN-FEATURES is NP-complete

Source:
S. Davies and S. Russell, "NP-completeness of searches for smallest possible feature sets",
in *Relevance: Papers from the 1994 AAAI Fall Symposium*, AAAI Technical Report FS-94-02
(1994), 37-39 (reduction from VERTEX COVER);
the problem is from H. Almuallim and T. G. Dietterich, "Learning Boolean concepts in the
presence of many irrelevant features", Artificial Intelligence 69 (1994), 279-305,
doi:10.1016/0004-3702(94)90084-1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinFeaturesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinFeatures

/-!
# MIN-FEATURES is NP-complete

INSTANCE: a set `X` of examples, each composed of a binary value of the target feature and a
vector of binary values of the input features, and a number `n`. QUESTION: is there a feature
set `S` such that `S` is a subset of the set of all input features, `S` has cardinality `n`, and
there exist no two examples in `X` that have identical values for all the features in `S` but
have different values for the target feature?

The input features are `0, …, f - 1`; an example is a pair of a Boolean vector of length `f`
(the input feature values) and a Boolean (the target value), and `X` is a list of examples.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from VERTEX COVER (`Cslib.Complexity.Karp.vertexCoverDec`).
-/

/-- **MIN-FEATURES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted minFeatures_mem_NP :
    minFeaturesDec ∈ Cslib.Complexity.NP

/-- **VERTEX COVER reduces to MIN-FEATURES.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Davies and Russell (1994). -/
public theorem_wanted vertexCoverDec_polyManyOneRed_minFeatures :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec minFeaturesDec

end MetaMathlibExt.Complexity.NPComplete.MinFeatures
