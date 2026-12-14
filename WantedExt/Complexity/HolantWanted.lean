/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Holant

@[expose] public section

namespace Cslib.Complexity.HolantWanted

open Cslib.Complexity.Holant

/-- **`ExactOne` signatures on both sides count perfect matchings.**
For a bipartite signature grid `Ω` for `EO | EO`, where `EO` is the set of the `ExactOne`
signatures, the Holant value of `Ω` is the number of perfect matchings of the graph of `Ω`: the
sets of edges on which every vertex has exactly one incidence. A bipartite grid for `EO | EO` is
in particular a grid for `EO`, to which the sources' statement applies.

Source: B. Young, “The Converse of the Real Orthogonal Holant Theorem”, TheoretiCS 5 (2026),
Article 15, https://doi.org/10.46298/theoretics.26.15, §2.1, pp. 5–6 (for the `ExactOne` signatures,
`Holant_Ω(F)` equals the number of perfect matchings in the multigraph underlying `Ω`); H. Guo
and P. Lu, “On the Complexity of Holant Problems”, Dagstuhl Follow-Ups 7 (2017), pp. 159–177,
§2, p. 161 (`Holant(EO)` is the problem of counting perfect matchings). -/
public theorem_wanted holant_exactOne_bipartite_eq_card_perfectMatchings
    {U W E : Type*} [Fintype U] [Fintype W] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid (U ⊕ W) E)
    (hΩ : Ω.IsBipartiteOver exactOneSignatures exactOneSignatures) :
    Ω.holant = (Nat.card {M : Set E // Ω.IsPerfectMatching M} : ℂ)

end Cslib.Complexity.HolantWanted
