/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.LPMatchings
public import Mathlib.Data.Rat.Defs

/-!
# Enumeration and rearrangement of L & P matchings

Statements for the finite matching model, from Martinez and Riehl (2018), introduction and §1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LPMatchingsWanted

open Domains.Biology.ComputationalBiology.LPMatchings
open Finset

/-- The complete noncrossing matchings on `2 * n` vertices are counted by the Catalan number
$\binom{2n}{n}/(n+1)$, including one empty matching at `n = 0`.
Source: Martinez and Riehl (2018), introduction. -/
public theorem_wanted noncrossingCount_eq_catalan (n : ℕ) :
    (noncrossingCount n : ℚ) = (Nat.choose (2 * n) n : ℚ) / ((n : ℚ) + 1)

/-- Every complete matching has exactly one complete noncrossing matching with the same LR
sequence. Source: Martinez and Riehl (2018), introduction, the definition of `nc(M)`. -/
public theorem_wanted existsUnique_ncRepresentative {n : ℕ} {M : Finset Arc}
    (hM : IsComplete n M) : ∃! N, IsNCRepresentative n M N

/-- A complete L & P matching is noncrossing, or has a maximal inflated hairpin with all
remaining arcs in its gaps. The remaining arcs do not cross, as all crossings lie across the
hairpin. Source: Martinez and Riehl (2018), §1, Definition 1 and Figure 3. -/
public theorem_wanted isNoncrossing_or_inflatedHairpin {n : ℕ} {M : Finset Arc}
    (hM : IsLP n M) :
    IsNoncrossing n M ∨ ∃ A B, IsInflatedHairpin M A B ∧ InHairpinGaps M A B

/-- The number of L & P matchings with `n ≥ 1` arcs is
$2\,4^{n-1} - \binom{2n}{n}(3n-1)/(2n+2)$. The hypothesis restricts the formula to the
positive sizes of the grammar. Source: Martinez and Riehl (2018), introduction. -/
public theorem_wanted lpCount_eq (n : ℕ) (_hn : 1 ≤ n) :
    (lpCount n : ℚ) =
      2 * 4 ^ (n - 1) - ((3 * (n : ℚ) - 1) / (2 * (n : ℚ) + 2)) * Nat.choose (2 * n) n

/-- In a complete L & P matching containing a maximal inflated hairpin `(A,B)`, list both sides
by increasing left endpoint as `a₁,…,aₖ` and `b₁,…,bₗ`. The owners of the increasing right
endpoints are `aₖ,…,a₁,bₗ,…,b₁`. Giving the same right endpoints instead to
`bₗ,…,b₁,aₖ,…,a₁` produces the complete noncrossing matching with the same LR sequence and
nests every pair of hairpin arcs there (identified by their unchanged left endpoints).
Source: Martinez and Riehl (2018), Lemma 1. -/
public theorem_wanted rearrange_inflated_hairpin {n : ℕ} {M A B : Finset Arc}
    (hM : IsLP n M) (hAB : IsInflatedHairpin M A B) :
    rightEndpointOwners (A ∪ B) =
      ((leftEndpoints A).sort).reverse ++ ((leftEndpoints B).sort).reverse ∧
    IsNCRepresentative n M (rearrangeHairpin M A B) ∧
    IsLadder ((rearrangeHairpin M A B).filter fun p => p.1 ∈ leftEndpoints (A ∪ B))

end WantedExt.Biology.ComputationalBiology.LPMatchingsWanted
