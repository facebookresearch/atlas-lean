/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.RankedGeneTreeCost

/-!
# Computing ranked tree probabilities in polynomial time

With `r` finite epochs elapsed the present-to-past index is at the species divergence
`s_{n-1-r}` of Stadler and Degnan. Thus the source's `g_i` is `minimumLineages S G r`.
In the next finite epoch `q = n - ℓ` prescribed events have already occurred. Our stretch
`q+j` is the source's `k_{i,m-j,z}` (the opposite numbering of the same stretches).
Above the root use uniform random joining, not a finite interval of infinite real length.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorems 1–3 (Eqs. 1–4), Corollaries 4–5, Eqs. 8–10, “An algorithm”,
Remark 6 and “Computing probabilities of unranked gene tree topologies”.
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open Cslib.Computability
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset

variable {n : ℕ}

/-- For $n\ge2$ leaves and $0\le r\le n-2$ finite epochs,
$B_r(\ell)>0$ if and only if $g_r\le\ell\le n$. Here $B_r$ is the ordered-prefix boundary
mass and $g_r$ the LCA cutoff for that history on the dated tree with strictly ordered ages. -/
theorem_wanted boundaryMass_pos_iff (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n)
    {r ℓ : ℕ} (hr : r ≤ n - 2) :
    0 < boundaryMass S G r ℓ ↔ ℓ ∈ Icc (minimumLineages S G r) n

/-- For $n\ge2$ leaves the ranked probability is
$P(G\mid S)=\sum_{\ell=g_{n-2}}^n B_{n-2}(\ell)/H_\ell$ (Theorem 1), where $B$ is the
mass of the prescribed prefix at the root boundary and $g$ its minimum-lineage cutoff.
The divisor $H_\ell=\ell!(\ell-1)!/2^{\ell-1}$ counts complete pair-merger histories of
$\ell$ surviving lineages, not unranked topologies. -/
theorem_wanted rankedProbability_root (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n) :
    rankedProbability S G = ∑ ℓ ∈ Icc (minimumLineages S G (n - 2)) n,
      boundaryMass S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ)

/-- For a finite epoch $0\le e<n-2$ with populations $P$ and
duration $t$, suppose $g_{e+1}\le\ell\le n$. Theorem 2 gives the conditioning identity
for the ordered boundary masses:

$$B_{e+1}(\ell)=\sum_{k=\max(\ell,g_e)}^n I_P(n-k,k-\ell,t) B_e(k).$$

The younger boundary has $k$ lineages, the incoming prefix has $n-k$ mergers, and the
interval integral $I_P$ prescribes the next $k-\ell$ mergers. -/
theorem_wanted boundaryMass_condition (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) {ℓ : ℕ} (hℓ : ℓ ∈ Icc (minimumLineages S G (e.val + 1)) n) :
    boundaryMass S G (e.val + 1) ℓ = ∑ k ∈ Icc (max ℓ (minimumLineages S G e.val)) n,
      intervalMass (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2 * boundaryMass S G e.val k

/-- In finite epoch $e<n-2$ let $P$ be its populations. If
$q+m<n$ and every block after $q+m$ prescribed mergers lies in a population of $P$, then
$r_j=\operatorname{totalRate}(P,G,q+j)$ strictly decreases for $0\le j\le m$: whenever
$j<k$ one has $r_k<r_j$. The last rate may be zero; when $m=0$ there is no pair to compare. -/
theorem_wanted totalRate_strictAnti (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) (q m : ℕ) (h : q + m < n) (hf : fits (epoch S e).1 G (q + m)) :
    StrictAnti fun j : Fin (m + 1) => totalRate (epoch S e).1 G (q + j.val)

/-- Let $e<n-2$ be a finite epoch with populations $P$ and
duration $t=a_{e+1}-a_e$. Assume $q+m<n$ and every lineage block after $q+m$ prescribed
mergers lies in some member of $P$. With $r_j=\operatorname{totalRate}(P,G,q+j)$, Theorem 3
identifies the ordered waiting-time integral, including final survival, with the spectral sum:

$$I_P(q,m,t)=\sum_{j=0}^m \frac{\exp(-r_jt)}{\prod_{0\le k\le m,\ k\ne j}(r_k-r_j)}.$$

The feasible rates are distinct; $m=0$ gives ordinary survival, with denominator one. -/
theorem_wanted intervalMass_eq_spectral (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) (q m : ℕ) (h : q + m < n) (hf : fits (epoch S e).1 G (q + m)) :
    intervalMass (epoch S e).1 G q m (epoch S e).2 = spectral (epoch S e).1 G q m (epoch S e).2

/-- For a dated tree and prescribed history on the same $n\ge2$
leaves, the sum of the final spectral-table entries divided by their root history counts equals
$P(G\mid S)$, independently defined by the ordered waiting-time integrals. -/
theorem_wanted tableProbability_correct (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n) :
    tableProbability S G = rankedProbability S G

/-- Corollaries 4–5 and the algorithm: a single program, on raw trees and ages, outputs all
boundary and transition tables and the ranked probability in at most `C n^5` unit steps.
The cost model counts real arithmetic, exponential, indexing, and comparisons; this is not
a bit-complexity estimate and does not assert that naive unfolding of `pathSum` is fast. -/
theorem_wanted ranked_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (n : ℕ), 2 ≤ n → ∀ (S : DatedTree n) (G : RankedHistory n), ∃ mem,
      RealExpRAM.run code (C * n ^ 5) 0 (Cost.input S G) = some mem ∧ Cost.Outputs S G mem

/-- For a dated tree on $n\ge2$ leaves and any family $U$ of clades,
the branchwise multispecies-coalescent probability of $U$ is
$\sum_{G:H(G)=U}P(G\mid S)$, summing ranked path probabilities over histories that forget to
exactly $U$ (Remark 6). An unrealized family has an empty sum. -/
theorem_wanted unranked_eq_sum (S : DatedTree n) (hn : 2 ≤ n) (U : Finset (Finset (Fin n))) :
    geneTreeProb (S.toSpeciesTree (by omega)) (· = U) = ∑ G ∈ rankings n U, rankedProbability S G

/-- For `n ≥ 2` and `H = topology G`, the pair-merger histories whose clade set is `H`
correspond bijectively to the linear extensions of its nonsingleton clades under inclusion.
The extension assigns to each internal clade its zero-based merger index: a clade ranked `j`
is a block after `j+1` mergers but not after `j`. This is the representation bridge needed
by the binary specialization of the hierarchy count, not a second hook-length formula. -/
theorem_wanted rankings_equiv_labeledHistories (G : RankedHistory n) (hn : 2 ≤ n) :
    ∃ e : ↥(rankings n (topology G)) ≃
        ↥(Coalescent.MultifurcatingHistories.labeledHistories (topology G)),
      ∀ h B, let j := ((e h).val B).val
             B.val ∈ blocksAfter h.val (j + 1) ∧ B.val ∉ blocksAfter h.val j

/-- Remark 6: for completely balanced binary topologies on `2^k` leaves, the number of
rankings eventually exceeds every fixed polynomial bound. Perfect balance is expressed by
every labeled leaf lying under exactly `k` internal clades. This is not a lower bound on
all possible algorithms for unranked probability. -/
theorem_wanted balanced_rankings_superpolynomial (A d : ℕ) : ∃ k₀, ∀ k ≥ k₀,
    ∀ G : RankedHistory (2 ^ k), (∀ a : Fin (2 ^ k),
      ((topology G).filter fun B => a ∈ B ∧ 1 < B.card).card = k) →
    A * (2 ^ k) ^ d < (rankings (2 ^ k) (topology G)).card

/-- Output-sensitive version of the polynomial-rankings consequence. Given one ordering as
a presentation of the unranked topology, a single program computes its unranked probability
in `O(R n^5)` operations, including enumeration, where `R` is the actual number of rankings.
No bound polynomial in `n` alone is asserted for unrestricted unranked trees. -/
theorem_wanted unranked_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (n : ℕ) (hn : 2 ≤ n) (S : DatedTree n) (G : RankedHistory n), ∃ mem,
      RealExpRAM.run code (C * (rankings n (topology G)).card * n ^ 5) 0 (Cost.input S G) =
        some mem ∧
      mem 0 = geneTreeProb (S.toSpeciesTree (by omega)) (· = topology G)

end Domains.Biology.PopulationGenetics.RankedGeneTree
