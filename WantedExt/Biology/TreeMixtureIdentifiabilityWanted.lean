/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeMixtureIdentifiability

/-!
# Generic identifiability of large phylogenetic mixtures

The two results of Kagy and Sullivant on the identifiability of mixtures of `r` trees: a general
theorem for a Markov model with four properties, and its corollary for the nucleotide models. The
definitions are in `Domains.Biology.Phylogenetics.TreeMixtureIdentifiability`.

The source proves the model properties for the Jukes–Cantor model by computer algebra, and the
corollary from the theorem; neither is proved here.

## References

* B. Kagy and S. Sullivant, "Identifiability of Large Phylogenetic Mixtures for Many Phylogenetic
  Model Structures", Bulletin of Mathematical Biology 88 (2026), 211,
  <https://doi.org/10.1007/s11538-026-01782-5>, Theorem 2.6 and Corollary 2.7, the numbering of the
  published text (arXiv:2508.05832v1 numbers them Theorem 2.5 and Corollary 2.6).
-/

@[expose] public section

namespace WantedExt.Biology.TreeMixtureIdentifiabilityWanted

open Domains.Biology.Phylogenetics.TreeMixtureIdentifiability
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (RootedPhyloTree)

/-- **Generic identifiability of large phylogenetic mixtures** (Theorem 2.6). Let `μ` be a Markov
model on `κ > 2` states that is standard, has the rank property `RP(r, k)`, the extended rank
property `ERP(r, k)` and the No Shuffling Property, with `r ≤ κ^{k-1}` (written `r κ ≤ κ^k`) and
`n ≥ 2k + 1`. Then both the tree parameters and the continuous parameters of the mixture of `r`
trees are generically identifiable on every `r`-tuple `𝐓` of the class `𝒯(r, n, k)`.

The hypothesis `hinv`, that the transition matrices of the model are generically invertible, is
added here: the proof of Lemma 6.12 inverts the transition matrices of the root edge "generically,
since `μ` is standard", which Definition 6.5 gives only when the set of transition matrices of the
model is irreducible. The statement is weaker than the published one; the five nucleotide models
satisfy the hypothesis.

Source: Kagy and Sullivant (2026), Theorem 2.6 (numbering of the published text). -/
public theorem_wanted generic_identifiability_of_large_mixtures {κ : ℕ} (hκ : 2 < κ)
    (μ : MarkovModel κ) {r n k : ℕ} (hstd : IsStandard μ) (hinv : GenericallyInvertible μ)
    (hrp : RankProperty μ r k) (herp : ExtendedRankProperty μ r k) (hns : NoShuffling μ)
    (hr : r * κ ≤ κ ^ k) (hn : 2 * k + 1 ≤ n) (T : Fin r → RootedPhyloTree (Fin n))
    (hT : TripartitionClass r n k T) :
    TreeParamsIdentifiable μ T ∧ ContinuousParamsIdentifiable μ T

/-- **Generic identifiability of large mixtures of the nucleotide models** (Corollary 2.7). For the
Jukes–Cantor, Kimura 2-parameter, Kimura 3-parameter, strand symmetric and general Markov models on
four states, with `n ≥ 2k + 1` and `r ≤ 2^{k-1} - k + 1` (written `2 (r + k) ≤ 2^k + 2`), both the
tree parameters and the continuous parameters of the mixture of `r` trees are generically
identifiable on every `r`-tuple `𝐓` of the class `𝒯(r, n, k)`.

The published Corollary 2.7 (and version 1's Corollary 2.6) states `r ≤ 2^k - k`, but its
Lemmas 7.5 and 7.8 give the rank and extended rank properties only for `r ≤ 2^{k-1} - k + 1`; the
bound here is the one the source's proof reaches.

Source: Kagy and Sullivant (2026), Corollary 2.7 (numbering of the published text), which states it
for every equivariant model on four states; version 1 (arXiv:2508.05832v1), Corollary 2.6, states
it for exactly the five models above. -/
public theorem_wanted generic_identifiability_of_nucleotide_mixtures (μ : MarkovModel 4)
    (hμ : μ = jcModel ∨ μ = k2pModel ∨ μ = k3pModel ∨ μ = ssmModel ∨ μ = gmmModel 4)
    {r n k : ℕ} (hr : 2 * (r + k) ≤ 2 ^ k + 2) (hn : 2 * k + 1 ≤ n)
    (T : Fin r → RootedPhyloTree (Fin n)) (hT : TripartitionClass r n k T) :
    TreeParamsIdentifiable μ T ∧ ContinuousParamsIdentifiable μ T

end WantedExt.Biology.TreeMixtureIdentifiabilityWanted
