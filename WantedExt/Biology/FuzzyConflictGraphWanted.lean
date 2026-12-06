/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Inter-fragment distance and the fuzzy conflict graph

For `m` sequenced fragments over `n` heterozygous SNPs, the variant matrix entry
`X i j : Option Bool` is the observed allele (`some false` for `0`, `some true`
for `1`) or `none` (`-`) when fragment `i` does not cover SNP `j`. The site score
`x ⊗ y` is `0` for equal observed alleles, `1` for a mismatch, and `1/2` when at
least one side is uncovered (Mazrouee and Wang's ⊗, Eq. (1), scores two uncovered sites `0`;
that pair never enters `Δ`); the inter-fragment distance `Δ` averages it over the
SNPs covered by either fragment. Hence `Δ ∈ [0, 1]`, and two fragments sharing no
covered SNP are at the pivot distance `λ = 1/2`: such a pair carries no information
on shared haplotype, while `Δ < 1/2` favours the same haplotype and `Δ > 1/2`
opposite haplotypes.

The fuzzy conflict graph is the complete graph on the fragments with edge weights
`Δ`, refining the binary conflict graph (an edge for at least one mismatch).
Dividing the fragments into two maximally dissimilar groups is a weighted max-cut
on this graph; a uniformly random cut has expected weight half the total edge
weight, hence at least half the max-cut optimum.

Each fragment is assumed to cover at least one SNP, so the union coverage count is
positive; the fragments of the variant matrix are reads spanning SNPs.

Sources: S. Mazrouee and W. Wang, "FastHap: fast and accurate single individual
haplotype reconstruction using fuzzy conflict graphs", Bioinformatics 30(17)
(2014) i371–i378, https://doi.org/10.1093/bioinformatics/btu442, PMCID PMC4147895,
Sections 2.2–2.4, Eq. (1)–(3) and Definitions 1–3.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace WantedExt.Biology.FuzzyConflictGraphWanted

/-- The site score `x ⊗ y` of two sites, each an observed allele `0` or `1` or uncovered: `0` for
equal observed alleles, `1` for a mismatch, and `1/2` when at least one side is uncovered.
Mazrouee and Wang's ⊗ (Eq. (1)) scores two uncovered sites `0`; that pair never enters `Δ`.

Source: S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014),
Section 2.2, Eq. (1). -/
def otimes : Option Bool → Option Bool → ℚ
  | some a, some b => if a = b then 0 else 1
  | _, _ => 1 / 2

/-- The SNPs covered by fragment `i`: those with an observed allele. -/
def covered {m n : ℕ} (X : Fin m → Fin n → Option Bool) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j => X i j ≠ none)

/-- The inter-fragment distance `Δ`: the average site score over the SNPs covered
by either fragment, and `0` when neither fragment covers any SNP. (That `Δ` lies in `[0, 1]` is
stated, not proved here, by `fragDist_range_pivot_randomCut`; Mazrouee and Wang, Definition 1.)

Source: S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014),
Section 2.2, Definition 1. -/
def fragDist {m n : ℕ} (X : Fin m → Fin n → Option Bool) (i k : Fin m) : ℚ :=
  (∑ j ∈ covered X i ∪ covered X k, otimes (X i j) (X k j)) /
    ((covered X i ∪ covered X k).card : ℚ)

/-- The weight of the cut `c`, which assigns each fragment to one of two sides, in the fuzzy
conflict graph: the sum of `Δ` over the fragment pairs separated by `c`. The graph is complete,
so every unordered pair `i < k` is an edge.

Source: S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014),
Section 2.4, Eq. (3). -/
def cutWeight {m n : ℕ} (X : Fin m → Fin n → Option Bool) (c : Fin m → Bool) : ℚ :=
  ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => i < k),
    if c i = c k then 0 else fragDist X i k

/-- The total edge weight of the fuzzy conflict graph: the sum of `Δ` over all
unordered fragment pairs. -/
def totalWeight {m n : ℕ} (X : Fin m → Fin n → Option Bool) : ℚ :=
  ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => i < k), fragDist X i k

/-- **Range, pivot and random-cut bounds of the inter-fragment distance.** The
inter-fragment distance lies in `[0, 1]`; two fragments sharing no covered
SNP are at the pivot distance `λ = 1/2`; and on the fuzzy conflict graph (the
complete graph on the fragments with edge weights `Δ`), a uniformly random cut
has expected weight half the total edge weight, hence at least half the max-cut
optimum: the average over all `2 ^ m` cuts is `totalWeight / 2`, and every cut
weighs at most `totalWeight`.

Each fragment is assumed to cover at least one SNP, so every union coverage count
is positive.

Sources: S. Mazrouee and W. Wang, "FastHap: fast and accurate single individual
haplotype reconstruction using fuzzy conflict graphs", Bioinformatics 30(17)
(2014) i371–i378, https://doi.org/10.1093/bioinformatics/btu442, Sections 2.2–2.4,
Eq. (1)–(3) and Definitions 1–3. -/
public theorem_wanted fragDist_range_pivot_randomCut {m n : ℕ}
    (X : Fin m → Fin n → Option Bool)
    (hcov : ∀ i, ∃ j, (X i j).isSome) :
    (∀ i k, 0 ≤ fragDist X i k ∧ fragDist X i k ≤ 1)
    ∧ (∀ i k, Disjoint (covered X i) (covered X k) → fragDist X i k = 1 / 2)
    ∧ (2 * (∑ c : Fin m → Bool, cutWeight X c) = (2 ^ m : ℚ) * totalWeight X)
    ∧ (∀ c : Fin m → Bool, cutWeight X c ≤ totalWeight X)

end WantedExt.Biology.FuzzyConflictGraphWanted
