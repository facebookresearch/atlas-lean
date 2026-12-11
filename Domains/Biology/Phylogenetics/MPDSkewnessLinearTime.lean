/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CommunityDistance
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The third raw moment of phylogenetic mean pairwise distance

Expanding the cube of the sum of path lengths gives an ordered triple of unordered pairs.
The probability that such a triple survives uniform sampling without replacement depends
only on the cardinality of the union of its endpoints. This is the combinatorial expansion,
not a running-time bound for its evaluation.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.MPDMoments

open WantedExt.Biology.CommunityDistanceWanted
open scoped BigOperators

/-- For a finite set `R` of tips with decidable equality, the unordered pairs of distinct tips
are the elements of its symmetric square outside the diagonal.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, the set Δ(R),
https://doi.org/10.1186/1748-7188-9-15. -/
def tipPairs {V : Type*} [DecidableEq V] (R : Finset V) : Finset (Sym2 V) :=
  R.sym2.filter fun p => ¬p.IsDiag

/-- For a tree `T` on vertices `V` with real edge weights `w`, the path cost of an unordered
pair `p` is the sum of the weights along the unique path between its two endpoints. The
representative `p.out` selects their order; reversing the path does not change its weight.
A repeated endpoint has cost zero.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, cost(u,v),
https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def pairPathCost {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (w : Sym2 V → ℝ) (p : Sym2 V) : ℝ := cost T hT w p.out.1 p.out.2

/-- For a finite tip sample `R` with decidable equality and real unordered pair costs `d`,
its mean pairwise distance is the sum of the costs of its distinct pairs divided by
`R.card.choose 2`. For fewer than two tips the totalized quotient is zero.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, the display defining MPD,
https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def meanPairwiseDistance {V : Type*} [DecidableEq V] (d : Sym2 V → ℝ)
    (R : Finset V) : ℝ := (∑ p ∈ tipPairs R, d p) / R.card.choose 2

/-- For natural `m ≤ r ≤ s`, the inclusion probability of `m` specified tips in a uniform
`r`-subset of `s` tips is `choose (s-m) (r-m) / choose s r`. The value is zero if `m > r`,
as it is if `r > s` by the zero-denominator convention.

Sources: Tsirogiannis and Sandel (2014), equation (14), in binomial rather than falling
factorial form, https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def inclusionWeight (s r m : ℕ) : ℝ :=
  if m ≤ r then ((s - m).choose (r - m) : ℝ) / s.choose r else 0

private theorem expect_contains {V : Type*} [DecidableEq V] {S U : Finset V}
    (hU : U ⊆ S) (r : ℕ) :
    (𝔼 R ∈ S.powersetCard r, if U ⊆ R then (1 : ℝ) else 0) =
      inclusionWeight S.card r U.card := by
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_powersetCard]
  by_cases h : U.card ≤ r
  · rw [Finset.card_filter_powersetCard_subset U S r hU h, inclusionWeight, if_pos h]
  · have hempty : ((S.powersetCard r).filter fun R => U ⊆ R) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro R hR hsub
      exact h ((Finset.mem_powersetCard.mp hR).2 ▸ Finset.card_le_card hsub)
    simp [hempty, inclusionWeight, h]

private theorem endpoints_subset {V : Type*} [DecidableEq V] {p : Sym2 V} {R : Finset V} :
    p.toFinset ⊆ R ↔ p ∈ R.sym2 := by
  simp only [Finset.subset_iff, Sym2.mem_toFinset, Finset.mem_sym2_iff]

private theorem restrict_pairs {V : Type*} [DecidableEq V] {R S : Finset V} (h : R ⊆ S) :
    ((tipPairs S).filter fun p => p.toFinset ⊆ R) = tipPairs R := by
  ext p
  simp only [tipPairs, Finset.mem_filter, endpoints_subset]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨Finset.sym2_mono h a.1, a.2⟩, a.1⟩⟩

private theorem cube_pair_sum {V : Type*} [DecidableEq V] {S R : Finset V} (h : R ⊆ S)
    (d : Sym2 V → ℝ) :
    (∑ p ∈ tipPairs R, d p) ^ 3 =
      ∑ p ∈ tipPairs S, ∑ q ∈ tipPairs S, ∑ t ∈ tipPairs S,
        (if p.toFinset ∪ q.toFinset ∪ t.toFinset ⊆ R then (1 : ℝ) else 0) *
          (d p * d q * d t) := by
  rw [← restrict_pairs h, Finset.sum_filter, pow_succ, pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun t _ => ?_
  by_cases hp : p.toFinset ⊆ R <;> by_cases hq : q.toFinset ⊆ R <;>
    by_cases ht : t.toFinset ⊆ R <;> simp [Finset.union_subset_iff, hp, hq, ht]

/-- For a finite rooted tree `T` with real edge weights `w`, let `S` be its tips and `d`
the path cost. The average of the cube of MPD over the `r`-element subsets of `S` is the
sum over ordered triples `(p,q,t)` of unordered distinct-tip pairs of the product of their
costs times the inclusion probability of their combined endpoints, divided by `choose r 2` cubed.
For `2 ≤ r ≤ |S|` this is the third raw moment under uniform sampling without replacement.
The identity also holds for smaller or impossible samples, with the empty average and division
by zero both interpreted as zero. No sign assumption on the weights is needed for the identity.

Sources: Tsirogiannis and Sandel (2014), Lemma 2, equations (13)–(15),
https://doi.org/10.1186/1748-7188-9-15. -/
theorem expected_cube_meanPairwiseDistance {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) (w : Sym2 V → ℝ) (r : ℕ) :
    let S := tips T root
    let d := pairPathCost T hT w
    (𝔼 R ∈ S.powersetCard r, meanPairwiseDistance d R ^ 3) =
      (∑ p ∈ tipPairs S, ∑ q ∈ tipPairs S, ∑ t ∈ tipPairs S,
        inclusionWeight S.card r (p.toFinset ∪ q.toFinset ∪ t.toFinset).card *
          (d p * d q * d t)) / (r.choose 2 : ℝ) ^ 3 := by
  intro S d
  calc
    _ = (𝔼 R ∈ S.powersetCard r,
          ∑ p ∈ tipPairs S, ∑ q ∈ tipPairs S, ∑ t ∈ tipPairs S,
            (if p.toFinset ∪ q.toFinset ∪ t.toFinset ⊆ R then (1 : ℝ) else 0) *
              (d p * d q * d t)) / (r.choose 2 : ℝ) ^ 3 := by
      rw [Finset.expect_div]
      refine Finset.expect_congr rfl fun R hR => ?_
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hR
      rw [meanPairwiseDistance, div_pow, hcard, cube_pair_sum hsub d]
    _ = _ := by
      simp only [Finset.expect_sum_comm, ← Finset.expect_mul]
      congr 1
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
        Finset.sum_congr rfl fun t ht => ?_
      have hends : ∀ e ∈ tipPairs S, e.toFinset ⊆ S :=
        fun e he => endpoints_subset.mpr (Finset.mem_filter.mp he).1
      rw [expect_contains (Finset.union_subset (Finset.union_subset (hends p hp) (hends q hq))
        (hends t ht))]

end Domains.Biology.Phylogenetics.MPDMoments
