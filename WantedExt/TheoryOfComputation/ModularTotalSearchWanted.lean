/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.ModularTotalSearch

/-!
# The modular classes `PPA_q` and the Buss–Johnson operator `&`: stated results

For an integer `q ≥ 2`, the variants LONELY_q and LEAF_q define the same class `PPA_q` as
BIPARTITE_q; `PPA_2 = PPA`; and for the classes `M₀`, `M₁` with complete problems `S₀`, `S₁`,
`M₀ ∪ M₁ ⊆ M₀ & M₁`. The notions are those of
`CSLibExt.Computability.Complexity.ModularTotalSearch`. The principle behind BIPARTITE_q, that a
finite bipartite graph with a vertex whose degree is not a multiple of `q` has another such vertex,
is proved as `SimpleGraph.IsBipartite.exists_ne_not_dvd_degree`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467;
Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729; Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions
between NP Search Problems", Annals of Pure and Applied Logic 163(9) (2012).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open Cslib.SearchProblemsWanted

/-- **LONELY_q defines the class PPA_q.** For every `q ≥ 2`, the class of total search problems
many-one reducible to LONELY_q (`lonelyMod q`, whose valid instances have dimension `n ≥ 1` and
`1 ≤ |V*| ≤ q - 1` designated vertices) is `PPA_q`, the class of total search problems many-one
reducible to BIPARTITE_q: `syntacticClass (lonelyMod q) = PPAMod q`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
public theorem_wanted syntacticClass_lonelyMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (lonelyMod q) = PPAMod q

/-- **LEAF_q defines the class PPA_q.** For every `q ≥ 2`, the class of total search problems
many-one reducible to LEAF_q is `PPA_q`, the class of total search problems many-one reducible to
BIPARTITE_q: `syntacticClass (leafMod q) = PPAMod q`.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467. -/
public theorem_wanted syntacticClass_leafMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (leafMod q) = PPAMod q

/-- **PPA_2 = PPA.** The class `PPA_2` of total search problems many-one reducible to
BIPARTITE_2 equals the class `PPA` of total search problems many-one reducible to LEAF:
`PPAMod 2 = PPA`.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE
(2019), arXiv:1912.03729. -/
public theorem_wanted PPAMod_two_eq_PPA : PPAMod 2 = PPA

/-- **M₀ ∪ M₁ ⊆ M₀ & M₁.** Let `S₀` and `S₁` be search relations that are complete problems of
the classes `M₀ = syntacticClass S₀` and `M₁ = syntacticClass S₁` they define: `S₀ ∈ M₀` and
`S₁ ∈ M₁`. Then `M₀ ∪ M₁ ⊆ M₀ & M₁`, where `M₀ & M₁ = andClass S₀ S₁` is the class of total
search problems many-one reducible to `S₀ & S₁`. The hypotheses `S₀ ∈ M₀` and `S₁ ∈ M₁` are the
setting of the source's statement.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity
of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467; Samuel
R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems",
Annals of Pure and Applied Logic 163(9) (2012). -/
public theorem_wanted syntacticClass_union_subset_andClass (S₀ S₁ : SearchRel)
    (_h₀ : S₀ ∈ syntacticClass S₀) (_h₁ : S₁ ∈ syntacticClass S₁) :
    syntacticClass S₀ ∪ syntacticClass S₁ ⊆ andClass S₀ S₁

end Cslib.Complexity.ModularTotalSearch
