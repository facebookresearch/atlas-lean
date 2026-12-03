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

/-- `g` is attained, not merely a cutoff: precisely the counts from `g` to `n` have
positive partial-history probability. Strictly separated divergence ages matter here. -/
theorem_wanted boundaryMass_pos_iff (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n)
    {r ℓ : ℕ} (hr : r ≤ n - 2) :
    0 < boundaryMass S G r ℓ ↔ ℓ ∈ Icc (minimumLineages S G r) n

/-- Theorem 1: partition the joint jump-time integral by the lineage count at the root.
The divisor is the number of orders, not a probability or an unranked tree count. -/
theorem_wanted rankedProbability_root (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n) :
    rankedProbability S G = ∑ ℓ ∈ Icc (minimumLineages S G (n - 2)) n,
      boundaryMass S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ)

/-- Theorem 2: condition the prefix at the older boundary on the younger lineage count.
The unconditioned prefix on the left is defined by summing ordered jump-time integrals,
not by this DP recurrence. Infeasible younger counts are absent from the sum. -/
theorem_wanted boundaryMass_condition (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) {ℓ : ℕ} (hℓ : ℓ ∈ Icc (minimumLineages S G (e.val + 1)) n) :
    boundaryMass S G (e.val + 1) ℓ = ∑ k ∈ Icc (max ℓ (minimumLineages S G e.val)) n,
      intervalMass (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2 * boundaryMass S G e.val k

/-- One eligible merger reduces the hazard in exactly one population: along a feasible
segment the total rates strictly decrease backwards in time. In particular all poles in
Eq. 4 are distinct; the final rate may be zero. -/
theorem_wanted totalRate_strictAnti (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) (q m : ℕ) (h : q + m < n) (hf : fits (epoch S e).1 G (q + m)) :
    StrictAnti fun j : Fin (m + 1) => totalRate (epoch S e).1 G (q + j.val)

/-- Theorem 3: the ordered integral of unit prescribed-pair densities, *including* the
no-further-jump factor, equals the distinct-rate exponential sum. -/
theorem_wanted intervalMass_eq_spectral (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) (q m : ℕ) (h : q + m < n) (hf : fits (epoch S e).1 G (q + m)) :
    intervalMass (epoch S e).1 G q m (epoch S e).2 = spectral (epoch S e).1 G q m (epoch S e).2

/-- The finite forward table with the distinct-rate transitions returns the ranked law. -/
theorem_wanted tableProbability_correct (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n) :
    tableProbability S G = rankedProbability S G

/-- Corollaries 4–5 and the algorithm: a single program, on raw trees and ages, outputs all
boundary and transition tables and the ranked probability in at most `C n^5` unit steps.
The cost model counts real arithmetic, exponential, indexing, and comparisons; this is not
a bit-complexity estimate and does not assert that naive unfolding of `pathSum` is fast. -/
theorem_wanted ranked_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (n : ℕ), 2 ≤ n → ∀ (S : DatedTree n) (G : RankedHistory n), ∃ mem,
      RealExpRAM.run code (C * n ^ 5) 0 (Cost.input S G) = some mem ∧ Cost.Outputs S G mem

/-- Remark 6: forgetting ranks partitions the MSC outcome by its (non-planar) clade set.
The left side uses the existing branchwise probability law, not a sum defined on rankings. -/
theorem_wanted unranked_eq_sum (S : DatedTree n) (hn : 2 ≤ n) (U : Finset (Finset (Fin n))) :
    geneTreeProb (S.toSpeciesTree (by omega)) (· = U) = ∑ G ∈ rankings n U, rankedProbability S G

/-- Remark 6, the number of rankings of a labeled binary topology. Internal clades are
exactly the nonsingletons, including the root. The product form avoids truncated division. -/
theorem_wanted card_rankings_mul (G : RankedHistory n) (hn : 2 ≤ n) :
    (rankings n (topology G)).card *
      ∏ B ∈ (topology G).filter (fun B => 1 < B.card), (B.card - 1) = (n - 1).factorial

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
