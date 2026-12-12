/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.GeneFamilyHistories
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Counting gene family histories in the DL and DLT models

Chauve, Ponty and Wallner count and sample the evolutionary histories of a gene family in a
species tree. The statements below are, for the histories of
`Domains.Biology.ComputationalBiology.GeneFamilyHistories`:

* `exists_equiv_historyTree`: the grammar is the class of the gene trees satisfying the
  constraints of the definition of a history;
* `historyCount_single_species`: for a single species the DL-histories of size `n + 1` are counted
  by the Catalan number `C_n`;
* `asymptotics_unranked_dl`: for every unranked species tree the number of DL-histories of size
  `n` is `γ ρ^{-n} n^{-3/2} (1 + O(1/n))` with `γ > 0` and `0 < ρ ≤ 1/4`;
* `caterpillar_gf` and `caterpillar_growth`: the generating function of the caterpillar `CT_k`
  satisfies `C_1 = B`, `C_k = B(C_{k-1} B + C_{k-1} + B)`, and the growth rate of its counts is
  `1 / λ_k` with `λ_k = (1 - X_k²) / 4`, `X_k` the minimal positive fixed point of the radicand
  `s_k`;
* `completeTree_growth`: the growth rate for the complete binary tree of height `h` is `1 / μ_h`,
  `μ_h = (1 - q_h) / 4`, with `μ_h` algebraic of degree `2^h`;
* `historyCount_speciationLoss_eq`: in the ranked DLT-model with a loss at every speciation the
  number of histories of size `n` is the same for all ranked species trees of size `k`.

The first part of the source's counting theorem (the number of histories and uniformly random
histories can be computed in time and space `O(Φ(n, k))` and `O(Φ(n, k) + h Υ(n, k))`) is not
stated: it concerns the running time of algorithms and there is no cost model for it here.

The source's definition of a history allows trees that the grammar excludes (a duplication with
a lost copy, an extant gene in an internal species); `IsHistoryTree` adds the conventions of the
model (loss only as the lost copy of a speciation at a binary species node, extant genes only in
the species leaves), under which the grammar of the source describes the histories.

## References

* C. Chauve, Y. Ponty and M. Wallner, *Counting and sampling gene family evolutionary histories in
  the duplication-loss and duplication-loss-transfer models*, Journal of Mathematical Biology 80
  (2020) 1353–1388, doi:10.1007/s00285-019-01465-x (arXiv:1905.04971): Section 2 (Definition 1)
  and Section 3 (Theorem 3.2 and the results on the asymptotics, the caterpillars, the complete
  trees and the Speciation-Loss model).
-/

@[expose] public section

namespace WantedExt.Biology.GeneFamilyHistoriesWanted

open Domains.Biology.ComputationalBiology.GeneFamilyHistories Filter Topology

/-- **The generating function of the histories** of a species tree: `∑_n (number of histories of
size n) zⁿ`. -/
noncomputable def historyGF (S : STree) (rcv : Path → Path → Prop) (sl : Bool) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (historyCount S rcv sl [] n : ℚ)

/-- **The generating function of binary trees** `B(z) = z + B(z)²`: `∑_{n ≥ 1} C_{n-1} zⁿ`. -/
noncomputable def binaryTreeGF : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (catalan (n - 1) : ℚ)

/-- **The grammar describes the histories** (Chauve–Ponty–Wallner, the grammar theorem): the
histories rooted in a species, the class of the grammar, are in bijection, preserving the size
(the number of extant genes), with the gene trees that satisfy the constraints of the definition
of a history.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 2 (Definition 1) and Section 3 (the grammar); published in Journal of Mathematical Biology
80 (2020) 1353–1388 (doi:10.1007/s00285-019-01465-x). -/
theorem_wanted exists_equiv_historyTree (S : STree) (rcv : Path → Path → Prop) (sl : Bool)
    (u : Path) :
    ∃ e : History S rcv sl u ≃ {T : GeneTree // IsHistoryTree S rcv sl u T},
      ∀ h : History S rcv sl u, (e h).1.size = h.size

/-- **A single species** (Chauve–Ponty–Wallner): the DL-histories of a species tree with one species
are the binary trees whose internal nodes are duplications, so there are `C_n` histories of size
`n + 1` (Catalan number) and none of size `0`.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 3 (the single-species case); published in Journal of Mathematical Biology 80 (2020)
1353–1388 (doi:10.1007/s00285-019-01465-x). -/
theorem_wanted historyCount_single_species :
    historyCount .leaf noReceivers false [] 0 = 0 ∧
      ∀ n : ℕ, historyCount .leaf noReceivers false [] (n + 1) = catalan n

/-- **Asymptotics for the DL-model** (Chauve–Ponty–Wallner). For every unranked species tree `S`
(a tree without unary nodes) the number of DL-histories of size `n` is
`γ_S ρ_S^{-n} n^{-3/2} (1 + O(1/n))`, with `γ_S > 0` and `ρ_S ∈ (0, 1/4]`.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 3 (the asymptotics of the DL-histories); published in Journal of Mathematical Biology 80
(2020) 1353–1388 (doi:10.1007/s00285-019-01465-x). -/
theorem_wanted asymptotics_unranked_dl (S : STree) (hS : S.IsBinaryTree) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |(historyCount S noReceivers false [] n : ℝ) /
          (γ * ρ⁻¹ ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) - 1| ≤ C / n

/-- **The generating function of the caterpillars** (Chauve–Ponty–Wallner). The generating function
of the DL-histories of the caterpillar `CT_1` (one species) is `B`, and that of `CT_{k+1}` is
`B(C_k B + C_k + B)`, where `C_k` is that of `CT_k` and the outer `B` is evaluated at the bracket
(composition of power series). The source prints `B(C_{k-1}² + C_{k-1} + B)`, a misprint: its
general equation `H_u = B(H_{uℓ} H_{ur} + H_{uℓ} + H_{ur})` with a leaf child `H = B` gives the
product `C_{k-1} B`.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 3 (the caterpillars); published in Journal of Mathematical Biology 80 (2020) 1353–1388
(doi:10.1007/s00285-019-01465-x). -/
theorem_wanted caterpillar_gf :
    historyGF (caterpillar 0) noReceivers false = binaryTreeGF ∧
      ∀ k : ℕ, historyGF (caterpillar (k + 1)) noReceivers false =
        binaryTreeGF.subst (historyGF (caterpillar k) noReceivers false * binaryTreeGF +
          historyGF (caterpillar k) noReceivers false + binaryTreeGF)

/-- **The growth rate of the caterpillars** (Chauve–Ponty–Wallner). For `k ≥ 2` the radicand
`s_k(X) = ((3X - 4) - s_{k-1}(X)²) / (X - 3)`, `s_1 = 0`, has a positive fixed point; if `X_k` is
the smallest, the dominant singularity of the generating function of the DL-histories of the
caterpillar `CT_k` is `λ_k = (1 - X_k²) / 4`: the `n`-th root of the number of histories of size `n`
tends to `1 / λ_k`.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 3 (the caterpillars); published in Journal of Mathematical Biology 80 (2020) 1353–1388
(doi:10.1007/s00285-019-01465-x). -/
theorem_wanted caterpillar_growth {k : ℕ} (hk : 2 ≤ k) :
    (∃ X : ℝ, 0 < X ∧ caterpillarRadicand k X = X) ∧
      Tendsto (fun n : ℕ => (historyCount (caterpillar (k - 1)) noReceivers false [] n : ℝ) ^
          (1 / (n : ℝ))) atTop
        (𝓝 (4 / (1 - (sInf {X : ℝ | 0 < X ∧ caterpillarRadicand k X = X}) ^ 2)))

/-- **The complete binary trees** (Chauve–Ponty–Wallner). For the complete binary species tree of
height `h` the `n`-th root of the number of DL-histories of size `n` tends to `1 / μ_h`, with
`μ_h = (1 - q_h) / 4`, `q_0 = 0`, `q_{h+1} = (3 - √(5 - q_h))²`, and `μ_h` is an algebraic number of
degree `2^h`.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 3 (the complete binary trees); published in Journal of Mathematical Biology 80 (2020)
1353–1388 (doi:10.1007/s00285-019-01465-x). -/
theorem_wanted completeTree_growth (h : ℕ) :
    Tendsto (fun n : ℕ => (historyCount (completeTree h) noReceivers false [] n : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 (4 / (1 - completeRecursion h))) ∧
      (minpoly ℚ ((1 - completeRecursion h) / 4)).natDegree = 2 ^ h

/-- **Speciation-Loss histories do not depend on the ranked tree** (Chauve–Ponty–Wallner). In the
ranked DLT-model in which every speciation at a binary node loses one copy, the number of histories
of size `n` is the same for all the ranked species trees of size `k`. The receivers of a transfer
are the other nodes of the time slice, the nodes at the same depth.

Source: C. Chauve, Y. Ponty and M. Wallner, "Counting and sampling gene family evolutionary
histories in the duplication-loss and duplication-loss-transfer models", arXiv:1905.04971,
Section 4 (the Speciation-Loss model); published in Journal of Mathematical Biology 80 (2020)
1353–1388 (doi:10.1007/s00285-019-01465-x). -/
theorem_wanted historyCount_speciationLoss_eq {S S' : STree} {k : ℕ} (hS : S.IsRanked k)
    (hS' : S'.IsRanked k) (n : ℕ) :
    historyCount S (rankedReceivers S) true [] n = historyCount S' (rankedReceivers S') true [] n

end WantedExt.Biology.GeneFamilyHistoriesWanted
