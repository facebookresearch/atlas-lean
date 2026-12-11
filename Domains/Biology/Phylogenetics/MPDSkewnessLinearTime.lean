/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CommunityDistance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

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
  · rw [Finset.card_filter_powersetCard_subset U S r hU h, inclusionWeight, ite_eq_left h]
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
    by_cases ht : t.toFinset ⊆ R <;> simp [Finset.union_subset_iff, hp, hq, ht, mul_comm,
      mul_left_comm]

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

/-- For a finite set `S` of tips with decidable equality, real unordered pair costs `d`, and
`2 ≤ r ≤ |S|`, the uniform mean of MPD over all `r`-element samples equals the MPD of `S`
itself. In particular it is independent of sample size.

Sources: Tsirogiannis and Sandel (2014), “Aggregating the costs of paths” and the inclusion
probability in equation (14); the binomial cancellation is derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem expected_meanPairwiseDistance {V : Type*} [DecidableEq V] (S : Finset V)
    (d : Sym2 V → ℝ) {r : ℕ} (hr : 2 ≤ r) (hs : r ≤ S.card) :
    (𝔼 R ∈ S.powersetCard r, meanPairwiseDistance d R) = meanPairwiseDistance d S := by
  have hratio : inclusionWeight S.card r 2 / (r.choose 2 : ℝ) = 1 / (S.card.choose 2 : ℝ) := by
    have ha : (S.card.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
    have hb : (r.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
    have hc : (S.card.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hr.trans hs)).ne'
    rw [inclusionWeight, ite_eq_left hr, div_div, div_eq_div_iff (mul_ne_zero ha hb) hc, one_mul,
      mul_comm]
    exact_mod_cast (Nat.choose_mul (n := S.card) hr).symm
  calc
    _ = (𝔼 R ∈ S.powersetCard r, ∑ p ∈ tipPairs S,
          (if p.toFinset ⊆ R then (1 : ℝ) else 0) * d p) / (r.choose 2 : ℝ) := by
      rw [Finset.expect_div]
      refine Finset.expect_congr rfl fun R hR => ?_
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hR
      rw [meanPairwiseDistance, hcard, ← restrict_pairs hsub, Finset.sum_filter]
      simp only [boole_mul]
    _ = (∑ p ∈ tipPairs S, inclusionWeight S.card r 2 * d p) / (r.choose 2 : ℝ) := by
      simp only [Finset.expect_sum_comm, ← Finset.expect_mul]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hmem, hnd⟩ := Finset.mem_filter.mp hp
      rw [expect_contains (endpoints_subset.mpr hmem), p.card_toFinset_of_not_isDiag hnd]
    _ = _ := by
      rw [← Finset.mul_sum, mul_div_right_comm, hratio, meanPairwiseDistance, one_div,
        div_eq_mul_inv, mul_comm]

/-- For a finite tip set `S` with decidable equality, real pair costs `d`, and sample size `r`,
let `X` be the MPD of a uniformly chosen `r`-subset of `S`. If its population variance `v` is
positive, its skewness is its third central moment divided by the cube of `√v`. Otherwise
(including an empty sample family or a constant MPD) the result is `none`.

Sources: Tsirogiannis and Sandel (2014), “Aggregating the costs of paths”; the standard
central-moment definition is used, with the zero-variance case distinguished explicitly,
https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def skewness {V : Type*} [DecidableEq V] (S : Finset V) (d : Sym2 V → ℝ)
    (r : ℕ) : Option ℝ :=
  let P := S.powersetCard r
  let μ := 𝔼 R ∈ P, meanPairwiseDistance d R
  let v := 𝔼 R ∈ P, (meanPairwiseDistance d R - μ) ^ 2
  if 0 < v then some ((𝔼 R ∈ P, (meanPairwiseDistance d R - μ) ^ 3) / (Real.sqrt v) ^ 3)
  else none

/-- For a finite tip set `S` with decidable equality, real pair costs `d`, and `r ≤ |S|`,
let `X` be the MPD of a uniform `r`-subset, `μ` its mean and `v` its variance. If `v > 0`,
its skewness equals `(E[X³] - 3μv - μ³) / (√v)³`; for zero variance no skewness is returned.
For `r < 2` MPD is totalized to zero and the latter case applies.

Sources: Tsirogiannis and Sandel (2014), “Aggregating the costs of paths”; the raw-moment
numerator is derived here by expanding the centered cube,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem skewness_eq_raw_moments {V : Type*} [DecidableEq V] (S : Finset V) (d : Sym2 V → ℝ)
    {r : ℕ} (hr : r ≤ S.card) :
    let P := S.powersetCard r
    let f := meanPairwiseDistance d
    let μ := 𝔼 R ∈ P, f R
    let v := 𝔼 R ∈ P, (f R - μ) ^ 2
    skewness S d r = if 0 < v then
      some (((𝔼 R ∈ P, f R ^ 3) - 3 * μ * v - μ ^ 3) / (Real.sqrt v) ^ 3) else none := by
  intro P f μ v
  have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr hr
  have hcube : (𝔼 R ∈ P, (f R - μ) ^ 3) = (𝔼 R ∈ P, f R ^ 3) - 3 * μ * v - μ ^ 3 := by
    calc
      _ = 𝔼 R ∈ P, (f R ^ 3 - 3 * μ * (f R - μ) ^ 2 - 3 * μ ^ 2 * f R + 2 * μ ^ 3) := by
        exact Finset.expect_congr rfl fun R _ => by ring
      _ = _ := by
        rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const hP]
        change _ - 3 * μ * v - 3 * μ ^ 2 * μ + 2 * μ ^ 3 = _
        ring
  change (if 0 < v then some ((𝔼 R ∈ P, (f R - μ) ^ 3) / (Real.sqrt v) ^ 3) else none) = _
  rw [hcube]

/-- For any finite tip set `S` with decidable equality, finite set `E` of cuts, sides `C e`,
and real weights `w e`, let `d u v` sum the weights of cuts separating `u` from `v`.
Then the sum of `d u v * d u x * d x v` over unordered triangles (one sixth of the ordered
sum) is **one third** of the sum over weighted cuts with `u` on the chosen side and `v` on the
opposite side of `d u x * d x v`. Repeated tips contribute zero. No compatibility or positivity
assumption on the weighted cuts is necessary; edge cuts of a weighted tree are the application.

Sources: Tsirogiannis and Sandel (2014), Lemma 2, class C, equation (17),
https://doi.org/10.1186/1748-7188-9-15. The normalization on the cut side is derived here. -/
theorem triangle_sum_eq_one_third_cut_sum {V I : Type*} [DecidableEq V] (S : Finset V)
    (E : Finset I) (C : I → Finset V) (w : I → ℝ) :
    let a := fun e u v => if u ∈ C e ∧ v ∉ C e then w e else 0
    let d := fun u v => ∑ e ∈ E, (a e u v + a e v u)
    let K := fun u v => ∑ x ∈ S, d u x * d x v
    (∑ u ∈ S, ∑ v ∈ S, d u v * K u v) / 6 =
      (∑ e ∈ E, w e * ∑ u ∈ S.filter (· ∈ C e), ∑ v ∈ S.filter (· ∉ C e), K u v) / 3 := by
  intro a d K
  have hd (u v : V) : d u v = d v u := Finset.sum_congr rfl fun e _ => add_comm _ _
  have hK (u v : V) : K u v = K v u := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hd u x, hd x v, mul_comm]
  have hflip (e : I) : (∑ u ∈ S, ∑ v ∈ S, a e v u * K u v) =
      ∑ u ∈ S, ∑ v ∈ S, a e u v * K u v := by
    calc
      _ = ∑ v ∈ S, ∑ u ∈ S, a e v u * K u v := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hK u v]
  have hcut (e : I) : (∑ u ∈ S, ∑ v ∈ S, a e u v * K u v) =
      w e * ∑ u ∈ S.filter (· ∈ C e), ∑ v ∈ S.filter (· ∉ C e), K u v := by
    simp only [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ C e
    · simp only [hu, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ C e <;> simp [a, hu, hv]
    · simp [a, hu]
  have htotal : (∑ u ∈ S, ∑ v ∈ S, d u v * K u v) =
      2 * ∑ e ∈ E, w e * ∑ u ∈ S.filter (· ∈ C e), ∑ v ∈ S.filter (· ∉ C e), K u v := by
    calc
      _ = ∑ u ∈ S, ∑ e ∈ E, ∑ v ∈ S, (a e u v + a e v u) * K u v := by
        simp only [d, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ e ∈ E, ∑ u ∈ S, ∑ v ∈ S, (a e u v + a e v u) * K u v := Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← hcut e, two_mul]
        simp only [add_mul, Finset.sum_add_distrib, hflip]
  rw [htotal]
  ring

end Domains.Biology.Phylogenetics.MPDMoments
