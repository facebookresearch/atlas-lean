/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.OneTapeMachine
public import CSLibExt.Computability.WLIdentification

@[expose] public section

set_option autoImplicit false

namespace Cslib.WLIdentificationEXPTIMEWanted

open CSLibExt.Computability.OneTapeMachine CSLibExt.Computability.WLIdentification

/--
**Is the Weisfeiler–Leman identification dimension EXPTIME-complete?** This wanted statement
asserts that the language `dimensionLanguage` of valid encodings of a nonempty finite simple graph
`G` with a positive binary dimension `k`, such that the Weisfeiler–Leman identification dimension
of `G` is at most `k`, is EXPTIME-complete (`EXPTIMEComplete`); no refereed source proves it
(refereed work shows NP-hardness; a 2026 preprint claims the result). Completeness would mean
that, for some natural constants `C` and `d`, some deterministic one-tape machine decides the
language within `2 ^ (C * (n + 1) ^ d)` steps on words of length `n`, and that every language
decided within such a bound, for its own constants, has a polynomial-time many-one reduction to
it.

A positive dimension identifies a graph when every finite simple graph, of any order, with the
same Weisfeiler–Leman histograms at every round is isomorphic to it. Dimension one refines
uniform vertex colors by the old color and the multiset of neighbour colors, while higher
dimensions initialize tuples by their equalities and adjacencies and refine them by whole
replacement vectors, keeping each round's old color. Inputs encode the order in unary
terminated by zero, then the full row-major adjacency bits, then the dimension in binary
most-significant bit first with initial bit one.

Source: `OAI.WLIdentification.main` in `ComparatorChallenges/WLIdentification.lean`
of openai/math, and the formalization scope in `lean/docs/133.md` there,
covering "The complexity of identifying a graph by Weisfeiler–Leman
refinement".
-/
public theorem_wanted wl_identification_exptime_complete : EXPTIMEComplete dimensionLanguage

end Cslib.WLIdentificationEXPTIMEWanted
