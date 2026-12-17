/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CommunityDistance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Linear-time skewness of phylogenetic mean pairwise distance

Each ordered triple of unordered pairs involves at most six tips. Its contribution therefore
appears in a sample with a probability determined only by its endpoint count. A bottom-up
pass computes the raw moments for sample sizes zero through six; triangular inversion recovers
the endpoint contributions for any desired sample size without enumerating its subsets.
The class-C triangle identity and class-F path identity specify the corrected multiplicities.

`TreeMoments.rawMoment_eq` and `TreeMoments.computedSkewness_eq` prove the recurrence correct
on a traversal. `TreeMoments.exists_exact_traversal` relates it to the original weighted graph
and bounds scalar work linearly in its number of edges. The cost model is unit-cost field
arithmetic, not bit complexity or the running time of converting graph representations.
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

private theorem distinct_product_sum {V : Type*} [DecidableEq V] (A : Finset V) (f g : V → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A.erase x, f x * g y) =
      (∑ x ∈ A, f x) * (∑ y ∈ A, g y) - ∑ x ∈ A, f x * g x := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.mul_sum, ← Finset.sum_erase_add A g hx]
  ring

/-- For finite tips `S` with decidable equality and real-weighted cuts with sides `C e`, let `d`
be their cut distance and `K(u,v)=∑ₓ d(u,x)d(x,v)`. For a middle pair `u,v` put `A=S∖{u,v}`
and `L=∑ₓ∈A d(u,x)`, `R=∑ₓ∈A d(v,x)`. The unoriented three-edge path contribution on four
*distinct* tips is one half the sum over ordered middle pairs of
`d(L+d)(R+d) - d³ - d²(L+R)`, minus the weighted cut sum of `K`. Here `d` in each summand
means `d(u,v)`. The `d²(L+R)` subtraction removes a repeated adjacent pair (class B); the
cut subtraction removes three triangles by the corrected one-third normalization. Diagonal
middle pairs have cost zero. The weights need not be positive and cuts need not be compatible.

Sources: Tsirogiannis and Sandel (2014), Lemma 2, classes B, C and F, equation (17),
https://doi.org/10.1186/1748-7188-9-15. The repeated-pair subtraction and normalization of
the triangle contribution are derived here. -/
theorem path_sum_eq_corrected_cut_expression {V I : Type*} [DecidableEq V] (S : Finset V)
    (E : Finset I) (C : I → Finset V) (w : I → ℝ) :
    let a := fun e u v => if u ∈ C e ∧ v ∉ C e then w e else 0
    let d := fun u v => ∑ e ∈ E, (a e u v + a e v u)
    let K := fun u v => ∑ x ∈ S, d u x * d x v
    let A := fun u v => (S.erase u).erase v
    let L := fun u v => ∑ x ∈ A u v, d u x
    let R := fun u v => ∑ x ∈ A u v, d v x
    (∑ u ∈ S, ∑ v ∈ S, d u v * ∑ x ∈ A u v, ∑ y ∈ (A u v).erase x, d u x * d v y) / 2 =
      (∑ u ∈ S, ∑ v ∈ S, (d u v * (L u v + d u v) * (R u v + d u v) - (d u v)^3 -
        (d u v)^2 * (L u v + R u v))) / 2 -
      ∑ e ∈ E, w e * ∑ u ∈ S.filter (· ∈ C e), ∑ v ∈ S.filter (· ∉ C e), K u v := by
  intro a d K A L R
  have hs (u v : V) : d u v = d v u := Finset.sum_congr rfl fun e _ => add_comm _ _
  have hz (u : V) : d u u = 0 := by simp [d,a]
  have hK (u v : V) : (∑ x ∈ A u v, d u x * d v x) = K u v := by
    change (∑ x ∈ (S.erase u).erase v, d u x * d v x) = _
    rw [Finset.sum_erase (S.erase u) (f := fun x => d u x * d v x) (a := v) (by simp [hz]),
      Finset.sum_erase S (f := fun x => d u x * d v x) (a := u) (by simp [hz])]
    exact Finset.sum_congr rfl fun x _ => congrArg (d u x * ·) (hs v x)
  let M := fun u v => d u v * (L u v+d u v) * (R u v+d u v) - (d u v)^3 -
    (d u v)^2 * (L u v+R u v)
  have hp (u v : V) : d u v * (∑ x ∈ A u v, ∑ y ∈ (A u v).erase x, d u x * d v y) =
      M u v - d u v * K u v := by
    rw [distinct_product_sum, hK]
    change d u v * (L u v * R u v - K u v) = _
    dsimp only [M]
    ring
  have hC := triangle_sum_eq_one_third_cut_sum S E C w
  let Z := ∑ e ∈ E, w e * ∑ u ∈ S.filter (· ∈ C e), ∑ v ∈ S.filter (· ∉ C e), K u v
  change (∑ u ∈ S, ∑ v ∈ S, d u v * K u v) / 6 = Z / 3 at hC
  change _ = (∑ u ∈ S, ∑ v ∈ S, M u v) / 2 - Z
  simp only [hp,Finset.sum_sub_distrib]
  linear_combination -3 * hC

namespace TreeMoments

/-! ## A fixed-width bottom-up table -/

/-- A traversal of a finite rooted tree with tip labels `V` and branch lengths `W`: `tip` emits
one tip, `skip` emits no sampled label, `stem` adds a weighted edge above a subtree, and `join`
brings two sets of branches
together at a common vertex without adding an edge. Iterated joins allow arbitrary node degree.
Labels need not be distinct to construct a traversal; sampling then distinguishes occurrences.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, bottom-up scans of a rooted weighted tree;
the traversal representation is introduced here, https://doi.org/10.1186/1748-7188-9-15. -/
inductive Traversal (V W : Type*) where
  /-- An unlabelled site offers only the empty sample.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, sampling only tips,
  https://doi.org/10.1186/1748-7188-9-15. -/
  | skip
  /-- A sampleable site carries a single tip label.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, the tip set,
  https://doi.org/10.1186/1748-7188-9-15. -/
  | tip (v : V)
  /-- Attach the child traversal through one branch of the given weight.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, rooted subtrees,
  https://doi.org/10.1186/1748-7188-9-15. -/
  | stem (w : W) (child : Traversal V W)
  /-- Combine two collections of branches incident to the same vertex without changing lengths.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, combining child branches,
  https://doi.org/10.1186/1748-7188-9-15. -/
  | join (left right : Traversal V W)

/-- Four entries over a coefficient type `W`, in order: mass, first, second and third raw sum.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; this four-entry representation is derived
here, https://doi.org/10.1186/1748-7188-9-15. -/
abbrev M4 (W : Type*) := W × W × W × W

/-- One observation `x` over a commutative ring has moment vector `(1,x,x²,x³)`.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; raw-moment encoding derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def atom {W : Type*} [OfNat W 1] [Pow W ℕ] (x : W) : M4 W := (1, x, x ^ (2:ℕ), x ^ (3:ℕ))

/-- Over a commutative ring the `j`th slot of the convolution of two four-entry moment
vectors is the sum of `choose j i * aᵢ * bⱼ₋ᵢ` for `i = 0,…,j`, for `j = 0,…,3`.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; convolution derived here from the binomial
formula, https://doi.org/10.1186/1748-7188-9-15. -/
def mix {W : Type*} [Add W] [Mul W] [OfNat W 2] [OfNat W 3] (a b : M4 W) : M4 W :=
  let (a₀, a₁, a₂, a₃) := a
  let (b₀, b₁, b₂, b₃) := b
  (a₀*b₀, a₁*b₀ + a₀*b₁, a₂*b₀ + 2*a₁*b₁ + a₀*b₂,
    a₃*b₀ + 3*a₂*b₁ + 3*a₁*b₂ + a₀*b₃)

private theorem mix_atom {W : Type*} [CommRing W] (x y : W) :
    mix (atom x) (atom y) = atom (x+y) := by
  ext <;> simp [atom, mix] <;> ring

private def mixLeft {W : Type*} [CommRing W] (b : M4 W) : M4 W →+ M4 W where
  toFun a := mix a b
  map_zero' := by ext <;> simp [mix]
  map_add' a c := by ext <;> simp [mix] <;> ring

private def mixRight {W : Type*} [CommRing W] (a : M4 W) : M4 W →+ M4 W where
  toFun b := mix a b
  map_zero' := by ext <;> simp [mix]
  map_add' b c := by ext <;> simp [mix] <;> ring

private theorem sum_mix {W A B : Type*} [CommRing W] (s : Finset A) (t : Finset B)
    (f : A → M4 W) (g : B → M4 W) :
    (∑ a ∈ s, ∑ b ∈ t, mix (f a) (g b)) = mix (∑ a ∈ s, f a) (∑ b ∈ t, g b) := by
  change (∑ a ∈ s, ∑ b ∈ t, mixRight (f a) (g b)) = _
  simp only [← map_sum]
  exact (map_sum (mixLeft (∑ b ∈ t, g b)) f s).symm

/-- The tip set of a traversal is the singleton label at a tip, is unchanged along a stem,
and is the union of the two sets at a join. A skipped site contributes the empty set. Labels
have decidable equality.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, S(e),
https://doi.org/10.1186/1748-7188-9-15. -/
def tipSet {V W : Type*} [DecidableEq V] : Traversal V W → Finset V
  | .skip => ∅
  | .tip v => {v}
  | .stem _ l => tipSet l
  | .join l r => tipSet l ∪ tipSet r

/-- A traversal with decidable tip-label equality is separated when every join has disjoint
child tip sets and both children are separated. A tip or skipped site is separated; a stem
preserves separation.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, disjoint child subtrees;
the recursion on traversal syntax is derived here, https://doi.org/10.1186/1748-7188-9-15. -/
def Separated {V W : Type*} [DecidableEq V] : Traversal V W → Prop
  | .skip | .tip _ => True
  | .stem _ l => Separated l
  | .join l r => Disjoint (tipSet l) (tipSet r) ∧ Separated l ∧ Separated r

/-- In a commutative ring, an edge of weight `w` with `i` selected tips below it contributes
`w * i * (k-i)` when the complete sample size is `k`. Subtraction is in the ring rather than
truncated in the naturals; only rows `i ≤ k` enter a completed `k`-sample.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, path counts through an edge; the fixed-size
sample formula is derived here, https://doi.org/10.1186/1748-7188-9-15. -/
def edgeTerm {W : Type*} [NatCast W] [Mul W] [Sub W] (w : W) (k i : ℕ) : W :=
  w * (i : W) * ((k : W) - (i : W))

private def cutTotal {V W : Type*} [DecidableEq V] [CommRing W] (k : ℕ) :
    Traversal V W → Finset V → W
  | .skip, _ | .tip _, _ => 0
  | .stem w l, A => cutTotal k l A + edgeTerm w k (A ∩ tipSet l).card
  | .join l r, A => cutTotal k l A + cutTotal k r A

private theorem total_congr {V W : Type*} [DecidableEq V] [CommRing W] (k : ℕ)
    (t : Traversal V W) {A B : Finset V} (h : ∀ x ∈ tipSet t, x ∈ A ↔ x ∈ B) :
    cutTotal k t A = cutTotal k t B := by
  induction t with
  | skip | tip => rfl
  | stem w l ih =>
    have he : A ∩ tipSet l = B ∩ tipSet l := by
      ext x
      by_cases hx : x ∈ tipSet l
      · simp [hx, h x hx]
      · simp [hx]
    simp only [cutTotal, ih h, he]
  | join l r ihl ihr =>
    exact congrArg₂ (· + ·) (ihl fun x hx => h x (Finset.mem_union_left _ hx))
      (ihr fun x hx => h x (Finset.mem_union_right _ hx))

private def reference {V W : Type*} [DecidableEq V] [CommRing W]
    (t : Traversal V W) (k i : ℕ) : M4 W :=
  ∑ A ∈ (tipSet t).powersetCard i, atom (cutTotal k t A)

private theorem ref_stem {V W : Type*} [DecidableEq V] [CommRing W] (w : W)
    (t : Traversal V W) (k i : ℕ) :
    reference (.stem w t) k i = mix (reference t k i) (atom (edgeTerm w k i)) := by
  calc
    _ = ∑ A ∈ (tipSet t).powersetCard i, mix (atom (cutTotal k t A)) (atom (edgeTerm w k i)) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hA
      rw [mix_atom]
      change atom (cutTotal k t A + edgeTerm w k (A ∩ tipSet t).card) = _
      rw [Finset.inter_eq_left.mpr hs, hc]
    _ = _ := (map_sum (mixLeft (atom (edgeTerm w k i))) (fun A => atom (cutTotal k t A)) _).symm

private theorem ref_join {V W : Type*} [DecidableEq V] [CommRing W] (l r : Traversal V W)
    (hd : Disjoint (tipSet l) (tipSet r)) (k i : ℕ) :
    reference (.join l r) k i = ∑ j ∈ Finset.range (i+1),
      mix (reference l k j) (reference r k (i-j)) := by
  classical
  let L := tipSet l
  let R := tipSet r
  have hsplit {A : Finset V} (h : A ⊆ L ∪ R) : A ∩ L ∪ A ∩ R = A := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr h]
  have hjl {A B : Finset V} (ha : A ⊆ L) (hb : B ⊆ R) : (A ∪ B) ∩ L = A := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha,
      Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hb), Finset.union_empty]
  have hjr {A B : Finset V} (ha : A ⊆ L) (hb : B ⊆ R) : (A ∪ B) ∩ R = B := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb,
      Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left ha), Finset.empty_union]
  have hmaps : ∀ A ∈ (L ∪ R).powersetCard i, (A ∩ L).card ∈ Finset.range (i+1) := by
    intro A hA
    have hh := (Finset.mem_powersetCard.mp hA).2
    have hle : (A ∩ L).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    exact Finset.mem_range.mpr (by omega)
  change (∑ A ∈ (L ∪ R).powersetCard i, atom (cutTotal k (.join l r) A)) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji := Finset.mem_range.mp hj
  calc
    _ = ∑ p ∈ L.powersetCard j ×ˢ R.powersetCard (i-j),
        mix (atom (cutTotal k l p.1)) (atom (cutTotal k r p.2)) := by
      apply Finset.sum_bij' (fun A _ => (A ∩ L, A ∩ R)) (fun p _ => p.1 ∪ p.2)
      · intro A hA
        obtain ⟨h,hj'⟩ := Finset.mem_filter.mp hA
        obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
        have hu := hsplit hs
        have he := Finset.card_union_of_disjoint (hd.mono
          (show A ∩ L ⊆ L from Finset.inter_subset_right)
          (show A ∩ R ⊆ R from Finset.inter_subset_right))
        change (A ∩ L ∪ A ∩ R).card = _ at he
        rw [hu,hc] at he
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hj'⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by
            change (A ∩ R).card = i-j
            omega⟩⟩
      · rintro ⟨A,B⟩ hp
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
        obtain ⟨has,hac⟩ := Finset.mem_powersetCard.mp ha
        obtain ⟨hbs,hbc⟩ := Finset.mem_powersetCard.mp hb
        have hd' := Finset.card_union_of_disjoint (hd.mono has hbs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset_union has hbs, by omega⟩, by simpa only [hjl has hbs] using hac⟩
      · exact fun A hA => hsplit (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
      · rintro ⟨A,B⟩ hp
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
        have has := (Finset.mem_powersetCard.mp ha).1
        have hbs := (Finset.mem_powersetCard.mp hb).1
        exact Prod.ext (hjl has hbs) (hjr has hbs)
      · intro A _
        rw [mix_atom]
        congr 1
        exact congrArg₂ (· + ·) (total_congr k l fun x hx => by simp [L, hx])
          (total_congr k r fun x hx => by simp [R, hx])
    _ = _ := by
      rw [Finset.sum_product]
      exact sum_mix (L.powersetCard j) (R.powersetCard (i-j)) (fun A => atom (cutTotal k l A))
        (fun B => atom (cutTotal k r B))

/-- The bounded table over `W` has a materialized four-moment vector for each count `0,…,6`.

Sources: Tsirogiannis and Sandel (2014), equation (15), at most six endpoints;
the table layout is derived here, https://doi.org/10.1186/1748-7188-9-15. -/
abbrev Table (W : Type*) := Vector (M4 W) 7

/-- The `j`th row of a seven-row table over a commutative ring is zero outside `0,…,6`.

Sources: Tsirogiannis and Sandel (2014), equation (15); bounded-table lookup derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def row {W : Type*} [CommRing W] (a : Table W) (j : ℕ) : M4 W :=
  if h : j < 7 then a[j] else 0

/-- For weights in a commutative ring and a fixed target `k`, each row `0 ≤ i ≤ 6` starts
at a tip with an atom at zero when `i = 0,1`, and is zero otherwise. A stem shifts that row
by `w i (k-i)`. A join sums the convolutions of rows `j,i-j` for `0 ≤ j ≤ i`. Both child
tables are materialized before combination. Labels are not inspected.

Sources: Tsirogiannis and Sandel (2014), Lemmas 1–2; this bounded recurrence is derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def table {V W : Type*} [CommRing W] (k : ℕ) : Traversal V W → Table W
  | .skip => Vector.ofFn fun i => if i.val = 0 then atom 0 else 0
  | .tip _ => Vector.ofFn fun i => if i.val ≤ 1 then atom 0 else 0
  | .stem w l =>
    let a := table k l
    Vector.ofFn fun i => mix a[i.val] (atom (edgeTerm w k i.val))
  | .join l r =>
    let a := table k l
    let b := table k r
    Vector.ofFn fun i => ∑ j ∈ Finset.range (i.val+1), mix (row a j) (row b (i.val-j))

private theorem table_correct {V W : Type*} [DecidableEq V] [CommRing W] (k : ℕ)
    (t : Traversal V W) (ht : Separated t) (i : ℕ) (hi : i < 7) :
    row (table k t) i = reference t k i := by
  induction t generalizing i with
  | skip =>
    by_cases h : i = 0
    · subst i
      simp [table, row, reference, tipSet, cutTotal]
    · have he : (∅ : Finset V).powersetCard i = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp; omega)
      simp [table, row, hi, reference, tipSet, he, h]
  | tip v =>
    simp only [row, hi, ↓reduceDIte, table, Vector.getElem_ofFn]
    by_cases h0 : i = 0
    · subst i
      simp [reference, tipSet, cutTotal]
    · by_cases h1 : i = 1
      · subst i
        simp [reference, tipSet, cutTotal, Finset.powersetCard_one]
      · have hn : 1 < i := by omega
        have he : ({v} : Finset V).powersetCard i = ∅ := Finset.powersetCard_eq_empty.mpr (by simpa)
        simp [reference, tipSet, he, Nat.not_le.mpr hn]
  | stem w l ih =>
    rw [ref_stem]
    simpa only [row, hi, ↓reduceDIte, table, Vector.getElem_ofFn] using
      congrArg (fun a => mix a (atom (edgeTerm w k i))) (ih ht i hi)
  | join l r ihl ihr =>
    obtain ⟨hd,hl,hr⟩ := ht
    rw [ref_join l r hd]
    simp only [row, hi, ↓reduceDIte, table, Vector.getElem_ofFn]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact congrArg₂ mix (ihl hl j (by omega)) (ihr hr (i-j) (by omega))

/-- For a finite side `C` with decidable label equality, an unordered pair crosses the cut
when exactly one endpoint lies in `C`. Diagonal pairs never cross.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, crossing paths,
https://doi.org/10.1186/1748-7188-9-15. -/
def crosses {V : Type*} [DecidableEq V] (C : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => xor (decide (u ∈ C)) (decide (v ∈ C)), fun _ _ => Bool.xor_comm _ _⟩

private theorem crosses_iff {V : Type*} [DecidableEq V] {C : Finset V} {p : Sym2 V} :
    crosses C p ↔ ∃ u ∈ C, ∃ v, v ∉ C ∧ p = s(u,v) := by
  induction p using Sym2.ind with
  | h a b =>
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [crosses, ha, hb] <;> grind

/-- For a traversal with decidable tip-label equality and weights in a commutative ring,
the cost of an unordered pair is the sum of the lengths of the stems which have exactly one
endpoint below them. A tip contributes zero and costs add at a join.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, the unique-path distance
written as the sum over separating edge cuts, https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def traversalCost {V W : Type*} [DecidableEq V] [CommRing W] :
    Traversal V W → Sym2 V → W
  | .skip, _ | .tip _, _ => 0
  | .stem w l, p => traversalCost l p + if crosses (tipSet l) p then w else 0
  | .join l r, p => traversalCost l p + traversalCost r p

private theorem cut_sum {V W : Type*} [DecidableEq V] [CommRing W] (A C : Finset V) (w : W) :
    (∑ p ∈ tipPairs A, if crosses C p then w else 0) = edgeTerm w A.card (A ∩ C).card := by
  let f : V × V → Sym2 V := fun (u,v) => s(u,v)
  let P := (A ∩ C) ×ˢ (A \ C)
  have he : ((tipPairs A).filter fun p => crosses C p) = P.image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpair, hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨u,hu,v,hv,rfl⟩ := crosses_iff.mp hx
      obtain ⟨hua,hva⟩ := Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp hpair).1
      exact Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hua,hu⟩, Finset.mem_sdiff.mpr ⟨hva,hv⟩⟩, rfl⟩
    · intro hp
      obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      obtain ⟨hua,huc⟩ := Finset.mem_inter.mp hu
      obtain ⟨hva,hvc⟩ := Finset.mem_sdiff.mp hv
      have hne : u ≠ v := fun h => hvc (h ▸ huc)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hua,hva⟩,
        fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩, crosses_iff.mpr ⟨u,huc,v,hvc,rfl⟩⟩
  have hinj : Set.InjOn f P := by
    rintro ⟨u,v⟩ huv ⟨a,b⟩ hab heq
    rcases Sym2.eq_iff.mp heq with ⟨h1,h2⟩ | ⟨h1,_⟩
    · exact Prod.ext h1 h2
    · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2
        (h1 ▸ (Finset.mem_inter.mp (Finset.mem_product.mp huv).1).2))
  have hcard : ((A \ C).card : W) = (A.card : W) - (A ∩ C).card := by
    rw [Finset.card_sdiff, Finset.inter_comm C A,
      Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul,
    Finset.card_image_of_injOn hinj, Finset.card_product, Nat.cast_mul, hcard, edgeTerm]
  ring

private theorem cutTotal_eq {V W : Type*} [DecidableEq V] [CommRing W] (t : Traversal V W)
    (A : Finset V) : (∑ p ∈ tipPairs A, traversalCost t p) = cutTotal A.card t A := by
  classical
  induction t with
  | skip | tip => simp [traversalCost, cutTotal]
  | stem w l ih => simp only [traversalCost, Finset.sum_add_distrib, ih, cut_sum, cutTotal]
  | join l r ihl ihr => simp only [traversalCost, Finset.sum_add_distrib, ihl, ihr, cutTotal]

/-- For a traversal with weights in a commutative ring and `k ≤ 6`, return the count and
unnormalized first three moments of the total path cost over `k`-tip samples. The bottom-up
algorithm materializes seven rows at each tip, stem or join. At a stem it shifts each `i`-row
by `w i (k-i)`; at a join it convolves rows with sizes summing to `i`. Labels are not inspected.
The interpretation as subsets of the labels requires a separated traversal.

Sources: Tsirogiannis and Sandel (2014), Lemmas 1–2, weighted edge cuts and up to six endpoints;
the bounded-sample convolution is derived here, https://doi.org/10.1186/1748-7188-9-15. -/
def smallSampleMoments {V W : Type*} [CommRing W] (t : Traversal V W) (k : Fin 7) :
    W × W × W × W := (table k.val t)[k.val]

/-- For a separated tree traversal with decidable tip-label equality, weights in a commutative
ring and `k ≤ 6`, the four computed entries equal the sum of `(1,X,X²,X³)` over every `k`-subset
of its tip labels, where `X` is the sum of its unordered distinct-tip path costs. An impossible
sample size contributes zero in all four entries.

Sources: Tsirogiannis and Sandel (2014), Lemmas 1–2; the cut-count recurrence and its
identification with the finite subset average before normalization are derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem smallSampleMoments_eq {V W : Type*} [DecidableEq V] [CommRing W] (t : Traversal V W)
    (ht : Separated t) (k : Fin 7) :
    smallSampleMoments t k = ∑ A ∈ (tipSet t).powersetCard k.val,
      let x := ∑ p ∈ tipPairs A, traversalCost t p
      ((1 : W), x, x^2, x^3) := by
  have h := table_correct k.val t ht k.val k.isLt
  rw [row, dite_eq_left k.isLt] at h
  refine h.trans (Finset.sum_congr rfl fun A hA => ?_)
  rw [cutTotal_eq, (Finset.mem_powersetCard.mp hA).2]
  rfl

/-! ## From bounded samples to arbitrary sample sizes -/

/-- The number of tip occurrences of a finite traversal is zero at a skipped site, one at a
tip, unchanged at a stem, and additive across joins. No equality test on labels is used.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, the bottom-up computation of s(e),
https://doi.org/10.1186/1748-7188-9-15. -/
def tipCount {V W : Type*} : Traversal V W → ℕ
  | .skip => 0
  | .tip _ => 1
  | .stem _ l => tipCount l
  | .join l r => tipCount l + tipCount r

private theorem tipCount_eq {V W : Type*} [DecidableEq V] (t : Traversal V W)
    (ht : Separated t) : tipCount t = (tipSet t).card := by
  induction t with
  | skip | tip => simp [tipCount, tipSet]
  | stem w l ih => exact ih ht
  | join l r ihl ihr =>
    obtain ⟨hd,hl,hr⟩ := ht
    simp only [tipCount, tipSet, Finset.card_union_of_disjoint hd, ihl hl, ihr hr]

/-- For a coefficient type `W` with addition and zero, select component `j ∈ {0,1,2,3}` of
an ordered moment vector as an additive homomorphism.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; the four-component encoding is derived
here, https://doi.org/10.1186/1748-7188-9-15. -/
def component {W : Type*} [AddZeroClass W] (j : Fin 4) : M4 W →+ W :=
  match j.val with
  | 0 => AddMonoidHom.fst _ _
  | 1 => (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  | 2 => (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))
  | _ => (AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))

private theorem component_atom {W : Type*} [CommRing W] (j : Fin 4) (x : W) :
    component j (atom x) = x ^ j.val := by fin_cases j <;> simp [component, atom]

/-- Given a population size `s` and a function `H` of the sample size with values in a ring,
the contribution with support exactly `m` is recovered by subtracting from `H m` the previously
recovered `i`-contributions times `choose (s-i) (m-i)`, for `i < m`. In the tree algorithm
this triangular inversion is used only for `m ≤ 6`.

Sources: Tsirogiannis and Sandel (2014), equations (13)–(15); the inversion of subset counts
is derived here, https://doi.org/10.1186/1748-7188-9-15. -/
def exactSupport {W : Type*} [Ring W] (s : ℕ) (H : ℕ → W) (m : ℕ) : W :=
  H m - ∑ i : Fin m, ((s-i.val).choose (m-i.val) : W) * exactSupport s H i.val
termination_by m

/-- On a traversal with weights in a field, compute the raw MPD moment of order `j ≤ 3` at
sample size `r`. Over the reals, for distinct labels and `2 ≤ r ≤ s`, this is the uniform
moment. The algorithm
tabulates the sums for sample sizes `0,…,6`, recovers each exact support, and weights support
`m` by `choose r m / choose s m`, then divides by `choose r 2` to the `j`th power. Every
binomial in the calculation chooses at most six elements; division by zero is totalized.

Sources: Tsirogiannis and Sandel (2014), equations (13)–(15); bounded-sample evaluation and
triangular inversion are derived here, https://doi.org/10.1186/1748-7188-9-15. -/
def rawMoment {V W : Type*} [Field W] (t : Traversal V W) (r : ℕ) (j : Fin 4) : W :=
  let s := tipCount t
  let H : Table W := Vector.ofFn (smallSampleMoments t)
  (∑ m ∈ Finset.range 7, ((r.choose m : W) / s.choose m) *
    exactSupport s (fun k => component j (row H k)) m) / (r.choose 2 : W) ^ j.val

private def tuples {V : Type*} [DecidableEq V] (S : Finset V) (j : ℕ) :=
  Fintype.piFinset fun _ : Fin j => tipPairs S

private def endpoints {V : Type*} [DecidableEq V] {j : ℕ} (p : Fin j → Sym2 V) : Finset V :=
  Finset.univ.biUnion fun i => (p i).toFinset

private theorem tuple_bounds {V : Type*} [DecidableEq V] {S : Finset V} {j : Fin 4}
    {p : Fin j.val → Sym2 V} (hp : p ∈ tuples S j.val) :
    endpoints p ⊆ S ∧ (endpoints p).card < 7 := by
  have h (i) := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  refine ⟨Finset.biUnion_subset.mpr (fun i _ => endpoints_subset.mpr (h i).1), ?_⟩
  have he : (endpoints p).card ≤ ∑ i : Fin j.val, (p i).toFinset.card := Finset.card_biUnion_le
  simp only [fun i => (p i).card_toFinset_of_not_isDiag (h i).2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at he
  have hj := j.isLt
  omega

private theorem sum_pow_tuples {V : Type*} [DecidableEq V] {S A : Finset V} (hA : A ⊆ S)
    (d : Sym2 V → ℝ) (j : Fin 4) :
    (∑ p ∈ tipPairs A, d p) ^ j.val = ∑ p ∈ tuples S j.val with endpoints p ⊆ A, ∏ i, d (p i) := by
  rw [Finset.sum_pow']
  apply Finset.sum_congr _ fun _ _ => rfl
  ext p
  simp only [tuples, Finset.mem_filter, Fintype.mem_piFinset, endpoints, Finset.biUnion_subset,
    Finset.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => endpoints_subset.mpr (Finset.mem_filter.mp (h i)).1⟩
    obtain ⟨hm,hnd⟩ := Finset.mem_filter.mp (h i)
    exact Finset.mem_filter.mpr ⟨Finset.sym2_mono hA hm,hnd⟩
  · rintro ⟨h,hsub⟩ i
    exact Finset.mem_filter.mpr ⟨endpoints_subset.mp (hsub i), (Finset.mem_filter.mp (h i)).2⟩

private def groupSum {V : Type*} [DecidableEq V] (S : Finset V) (d : Sym2 V → ℝ)
    (j : Fin 4) (m : ℕ) : ℝ :=
  ∑ p ∈ tuples S j.val with (endpoints p).card = m, ∏ i, d (p i)

private theorem sample_totals {V : Type*} [DecidableEq V] (S : Finset V) (d : Sym2 V → ℝ)
    (j : Fin 4) (k : ℕ) :
    (∑ A ∈ S.powersetCard k, (∑ p ∈ tipPairs A, d p) ^ j.val) =
      ∑ m ∈ Finset.range 7, (if m ≤ k then ((S.card-m).choose (k-m) : ℝ) else 0) *
        groupSum S d j m := by
  let f := fun m => if m ≤ k then ((S.card-m).choose (k-m) : ℝ) else 0
  have hcount (U : Finset V) (hU : U ⊆ S) :
      (((S.powersetCard k).filter (U ⊆ ·)).card : ℝ) = f U.card := by
    by_cases hc : U.card ≤ k
    · simp [f, hc, Finset.card_filter_powersetCard_subset U S k hU hc]
    · have hem : ((S.powersetCard k).filter (U ⊆ ·)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro A hA hsub
        exact hc ((Finset.mem_powersetCard.mp hA).2 ▸ Finset.card_le_card hsub)
      simp [f,hc,hem]
  calc
    _ = ∑ A ∈ S.powersetCard k, ∑ p ∈ tuples S j.val,
          if endpoints p ⊆ A then ∏ i, d (p i) else 0 := by
      apply Finset.sum_congr rfl fun A hA => ?_
      rw [sum_pow_tuples (Finset.mem_powersetCard.mp hA).1, Finset.sum_filter]
    _ = ∑ p ∈ tuples S j.val, f (endpoints p).card * ∏ i, d (p i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount _ (tuple_bounds hp).1]
    _ = _ := by
      have hmap : ∀ p ∈ tuples S j.val, (endpoints p).card ∈ Finset.range 7 :=
        fun _ hp => Finset.mem_range.mpr (tuple_bounds hp).2
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [groupSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]

private theorem weight_ratio (s r m : ℕ) (hrs : r ≤ s) :
    inclusionWeight s r m = (r.choose m : ℝ) / s.choose m := by
  by_cases hm : m ≤ r
  · have h1 : (s.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrs).ne'
    have h2 : (s.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hm.trans hrs)).ne'
    rw [inclusionWeight, ite_eq_left hm, div_eq_div_iff h1 h2, mul_comm]
    exact_mod_cast (by simpa only [Nat.mul_comm (s.choose r)] using
      (Nat.choose_mul (n := s) hm).symm)
  · simp [inclusionWeight,hm,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]

private theorem recover_group {V : Type*} [DecidableEq V] (S : Finset V) (d : Sym2 V → ℝ)
    (j : Fin 4) (H : ℕ → ℝ)
    (hH : ∀ k < 7, H k = ∑ A ∈ S.powersetCard k, (∑ p ∈ tipPairs A, d p) ^ j.val)
    (m : ℕ) (hm : m < 7) : exactSupport S.card H m = groupSum S d j m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsum : H m = ∑ i ∈ Finset.range (m+1),
        ((S.card-i).choose (m-i) : ℝ) * groupSum S d j i := by
      rw [hH m hm, sample_totals]
      symm
      calc
        _ = ∑ i ∈ Finset.range (m+1), (if i ≤ m then ((S.card-i).choose (m-i) : ℝ) else 0) *
            groupSum S d j i := Finset.sum_congr rfl fun i hi => by
              rw [ite_eq_left (by have := Finset.mem_range.mp hi; omega)]
        _ = _ := Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => by
          simp [show ¬ i ≤ m by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi]
    rw [exactSupport, hsum, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hrec : (∑ i : Fin m, ((S.card-i.val).choose (m-i.val) : ℝ) * exactSupport S.card H i.val) =
        ∑ i ∈ Finset.range m, ((S.card-i).choose (m-i) : ℝ) * groupSum S d j i := by
      simp only [fun i : Fin m => ih i.val i.isLt (by omega)]
      exact Fin.sum_univ_eq_sum_range (fun i => ((S.card-i).choose (m-i) : ℝ) * groupSum S d j i) m
    rw [hrec]
    ring

/-- For a separated traversal with decidable tip-label equality and real branch lengths, any
sample size `r ≤ s` and order `j ≤ 3`, the computed raw moment is the exact average of MPD
to that power over all `r`-subsets of its tips. Uniform sampling is without replacement; at
`r < 2` the MPD uses the zero-quotient convention. No sign restriction on lengths is needed.

Sources: Tsirogiannis and Sandel (2014), Lemma 2, equations (13)–(16); recovery of the
endpoint-support classes from the bounded tables is derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem rawMoment_eq {V : Type*} [DecidableEq V] (t : Traversal V ℝ) (ht : Separated t)
    (r : ℕ) (hr : r ≤ tipCount t) (j : Fin 4) :
    rawMoment t r j = 𝔼 A ∈ (tipSet t).powersetCard r, meanPairwiseDistance (traversalCost t) A ^
      j.val := by
  let S := tipSet t
  let d := traversalCost t
  let H := fun k => component j (row (Vector.ofFn (smallSampleMoments t)) k)
  have hS : tipCount t = S.card := tipCount_eq t ht
  have hrs : r ≤ S.card := hS ▸ hr
  have hH (k : ℕ) (hk : k < 7) : H k = ∑ A ∈ S.powersetCard k, (∑ p ∈ tipPairs A, d p) ^ j.val := by
    simp only [H, row, hk, ↓reduceDIte, Vector.getElem_ofFn, smallSampleMoments_eq t ht, map_sum]
    exact Finset.sum_congr rfl fun A _ => component_atom j _
  change (∑ m ∈ Finset.range 7, ((r.choose m : ℝ) / (tipCount t).choose m) *
    exactSupport (tipCount t) H m) / (r.choose 2 : ℝ) ^ j.val = _
  rw [hS]
  have hnorm : (𝔼 A ∈ S.powersetCard r, meanPairwiseDistance d A ^ j.val) =
      ((∑ A ∈ S.powersetCard r, (∑ p ∈ tipPairs A, d p) ^ j.val) / S.card.choose r) /
        (r.choose 2 : ℝ) ^ j.val := by
    calc
      _ = (𝔼 A ∈ S.powersetCard r, (∑ p ∈ tipPairs A, d p) ^ j.val) /
          (r.choose 2 : ℝ) ^ j.val := by
        rw [Finset.expect_div]
        refine Finset.expect_congr rfl fun A hA => ?_
        rw [meanPairwiseDistance, div_pow, (Finset.mem_powersetCard.mp hA).2]
      _ = _ := by rw [Finset.expect_eq_sum_div_card, Finset.card_powersetCard]
  change _ = 𝔼 A ∈ S.powersetCard r, meanPairwiseDistance d A ^ j.val
  rw [hnorm, sample_totals]
  congr 1
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [recover_group S d j H hH m (Finset.mem_range.mp hm), ← weight_ratio _ _ _ hrs]
  by_cases h : m ≤ r
  · simp only [inclusionWeight, h, ite_true, div_eq_mul_inv]
    ring
  · simp [inclusionWeight,h]

/-- For a real-weighted traversal and sample size `r`, compute `μ`, `M₂`, and `M₃` with the
bounded moment recurrence. If `v = M₂ - μ²` is positive the returned skewness is
`(M₃ - 3μv - μ³)/(√v)³`; if not, it is undefined (`none`). The uniform-sampling interpretation
requires distinct tip labels and `r ≤ s`.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; corrected moment assembly derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
private noncomputable def skewnessValue {V : Type*} (t : Traversal V ℝ) (r : ℕ) : Option ℝ :=
  let μ := rawMoment t r 1
  let v := rawMoment t r 2 - μ^2
  if 0 < v then some ((rawMoment t r 3 - 3*μ*v - μ^3) / (Real.sqrt v)^3) else none

private theorem variance_identity {I : Type*} (P : Finset I) (hn : P.Nonempty) (f : I → ℝ) :
    let μ := 𝔼 x ∈ P, f x
    (𝔼 x ∈ P, (f x - μ)^2) = (𝔼 x ∈ P, f x ^ 2) - μ^2 := by
  intro μ
  calc
    _ = 𝔼 x ∈ P, (f x ^ 2 - 2*μ*f x + μ^2) := Finset.expect_congr rfl fun x _ => by ring
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
        Finset.expect_const hn]
      change _ - 2*μ*μ + μ^2 = _
      ring

/-- For distinct tip labels on a real-weighted traversal and `r ≤ s`, the second computed raw
moment minus the square of the first is the uniform population variance of MPD on `r`-subsets.
The convention for `r < 2` is MPD zero.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; the finite-population variance identity
is derived here, https://doi.org/10.1186/1748-7188-9-15. -/
theorem computedVariance_eq {V : Type*} [DecidableEq V] (t : Traversal V ℝ) (ht : Separated t)
    (r : ℕ) (hr : r ≤ tipCount t) :
    let P := (tipSet t).powersetCard r
    let f := meanPairwiseDistance (traversalCost t)
    rawMoment t r 2 - (rawMoment t r 1)^2 = 𝔼 A ∈ P, (f A - (𝔼 B ∈ P, f B))^2 := by
  intro P f
  have hs : P.Nonempty := Finset.powersetCard_nonempty.mpr ((tipCount_eq t ht) ▸ hr)
  rw [rawMoment_eq t ht r hr,rawMoment_eq t ht r hr,variance_identity P hs f]
  simp only [Fin.val_one,pow_one]
  rfl

/-- On every separated real-weighted traversal with decidable tip-label equality, for `r` no
larger than the number of tips, the computed skewness equals the standardized third central
moment of the uniform distribution on `r`-tip subsets. Both sides return `none` for zero
variance, including a full-population sample. MPD is totalized to zero for `r < 2`.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; correctness of the bounded tree recurrence
and the treatment of zero variance are derived here, https://doi.org/10.1186/1748-7188-9-15. -/
private theorem skewnessValue_eq {V : Type*} [DecidableEq V] (t : Traversal V ℝ) (ht : Separated t)
    (r : ℕ) (hr : r ≤ tipCount t) :
    skewnessValue t r = skewness (tipSet t) (traversalCost t) r := by
  have hrs : r ≤ (tipSet t).card := (tipCount_eq t ht) ▸ hr
  rw [skewnessValue, rawMoment_eq t ht r hr, rawMoment_eq t ht r hr, rawMoment_eq t ht r hr,
    skewness_eq_raw_moments _ _ hrs]
  dsimp only [Fin.val_one, Fin.isValue]
  simp only [pow_one, variance_identity _ (Finset.powersetCard_nonempty.mpr hrs)]
  rfl

/-! ## Arithmetic work of the materialized recurrence -/

/-- For a finite traversal, count one node for each tip, skipped site, stem and join.

Sources: Tsirogiannis and Sandel (2014), Lemma 1, constant scans of the input tree; the
constructor count is specific to this representation, https://doi.org/10.1186/1748-7188-9-15. -/
def nodeCount {V W : Type*} : Traversal V W → ℕ
  | .skip | .tip _ => 1
  | .stem _ t => nodeCount t + 1
  | .join l r => nodeCount l + nodeCount r + 1

/-- Apply one binary scalar instruction to two computed arguments. Return its value together
with both argument costs plus one. Reading a previously materialized register uses cost zero.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; unit-cost interpreter defined here,
https://doi.org/10.1186/1748-7188-9-15. -/
def binaryStep {A B C : Type*} (op : A → B → C) (a : A × ℕ) (b : B × ℕ) : C × ℕ :=
  (op a.1 b.1, a.2 + b.2 + 1)

/-- In a monoid, evaluate the power of a register by multiplying into an accumulator initially
one, once per unit of the natural exponent; return the accumulator and the multiplication count.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; power instruction schedule defined here,
https://doi.org/10.1186/1748-7188-9-15. -/
def powerSteps {W : Type*} [Monoid W] (x : W) : ℕ → W × ℕ
  | 0 => (1, 0)
  | n + 1 => binaryStep (· * ·) (powerSteps x n) (x, 0)

private theorem powerSteps_spec {W : Type*} [Monoid W] (x : W) (n : ℕ) :
    powerSteps x n = (x ^ n, n) := by
  induction n with
  | zero => simp [powerSteps]
  | succ n ih => simp [powerSteps, binaryStep, ih, pow_succ]

/-- Form the four moments of a single ring element, running the two power instructions and
returning the combined count. The input and the constant one are registers.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; instrumented moment atom derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def atomProfile {W : Type*} [CommRing W] (x : W) : M4 W × ℕ :=
  let a := powerSteps x 2
  let b := powerSteps x 3
  ((1, x, a.1, b.1), a.2 + b.2)

private theorem atomProfile_spec {W : Type*} [CommRing W] (x : W) :
    atomProfile x = (atom x, 5) := by simp [atomProfile, powerSteps_spec, atom]

/-- Evaluate the four convolution expressions on ring-valued registers with measured addition
and multiplication. Return all four results and the sum of their actual scalar instruction counts.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; instrumented convolution derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def mixProfile {W : Type*} [CommRing W] (a b : M4 W) : M4 W × ℕ :=
  letI : Add (W × ℕ) := ⟨binaryStep (· + ·)⟩
  letI : Mul (W × ℕ) := ⟨binaryStep (· * ·)⟩
  letI : OfNat (W × ℕ) 2 := ⟨(2, 0)⟩
  letI : OfNat (W × ℕ) 3 := ⟨(3, 0)⟩
  let regs := fun v : M4 W => ((v.1, 0), (v.2.1, 0), (v.2.2.1, 0), (v.2.2.2, 0))
  let c := mix (regs a) (regs b)
  ((c.1.1, c.2.1.1, c.2.2.1.1, c.2.2.2.1), c.1.2 + c.2.1.2 + c.2.2.1.2 + c.2.2.2.2)

private theorem mixProfile_spec {W : Type*} [CommRing W] (a b : M4 W) :
    mixProfile a b = (mix a b, 19) := rfl

/-- Compute one stem row for a ring, weight `w`, target `k`, selected count `i` and a materialized
child row. Compute the edge shift, its atom and the convolution exactly once each.

Sources: Tsirogiannis and Sandel (2014), Lemmas 1–2; measured row recurrence derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def stemProfile {W : Type*} [CommRing W] (w : W) (k i : ℕ) (a : M4 W) : M4 W × ℕ :=
  let d := binaryStep (· * ·) (binaryStep (· * ·) (w, 0) ((i : W), 0))
    (binaryStep (· - ·) ((k : W), 0) ((i : W), 0))
  let p := atomProfile d.1
  let q := mixProfile a p.1
  (q.1, d.2 + p.2 + q.2)

private theorem stemProfile_spec {W : Type*} [CommRing W] (w : W) (k i : ℕ) (a : M4 W) :
    stemProfile w k i a = (mix a (atom (edgeTerm w k i)), 27) := by
  simp [stemProfile, binaryStep, edgeTerm, atomProfile_spec, mixProfile_spec]

/-- Materialize each of seven measured rows once, then read the value and work projections from
that vector. The work is the sum of the seven row counts; register reads have zero scalar cost.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; finite tabulation derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def materializeSeven {A : Type*} (f : Fin 7 → A × ℕ) : Vector A 7 × ℕ :=
  let entries := Vector.ofFn f
  (entries.map Prod.fst, ∑ i : Fin 7, entries[i.val].2)

private theorem materializeSeven_spec {A : Type*} (f : Fin 7 → A × ℕ) :
    materializeSeven f = (Vector.ofFn fun i => (f i).1, ∑ i : Fin 7, (f i).2) := by
  apply Prod.ext
  · ext i hi
    simp [materializeSeven]
  · simp [materializeSeven]

private theorem fst_sum {A W : Type*} [AddCommMonoid W] (s : Finset A) (f : A → W × ℕ) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := map_sum (AddMonoidHom.fst W ℕ) f s

private theorem snd_sum {A W : Type*} [AddCommMonoid W] (s : Finset A) (f : A → W × ℕ) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := map_sum (AddMonoidHom.snd W ℕ) f s

/-- Run the seven-row dynamic program over a commutative ring. Return both its table and the
number of executed unit scalar instructions. Each join accumulator adds four components per
summand. Each stem or join reads its child tables once; each emitted row is materialized.
There is no charge for indexing, bookkeeping or casts.

Sources: Tsirogiannis and Sandel (2014), Lemmas 1–2; measured execution derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def tableProfile {V W : Type*} [CommRing W] (k : ℕ) : Traversal V W → Table W × ℕ
  | .skip => materializeSeven fun i => if i.val = 0 then atomProfile 0 else (0, 0)
  | .tip _ => materializeSeven fun i => if i.val ≤ 1 then atomProfile 0 else (0, 0)
  | .stem w l =>
    let a := tableProfile k l
    let z := materializeSeven fun i => stemProfile w k i.val a.1[i.val]
    (z.1, a.2 + z.2)
  | .join l r =>
    let a := tableProfile k l
    let b := tableProfile k r
    let z := materializeSeven fun i => ∑ j ∈ Finset.range (i.val + 1),
      let q := mixProfile (row a.1 j) (row b.1 (i.val - j))
      (q.1, q.2 + 4)
    (z.1, a.2 + b.2 + z.2)

/-- With arbitrary ring weights, for any target `k` and traversal of `N` constructors, the
measured pass returns the uninstrumented table and executes between `N` and `644 N` scalar
instructions. This lower bound describes this algorithm, not all algorithms for the statistic.

Sources: Tsirogiannis and Sandel (2014), Lemmas 1–2; two-sided cost proof derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem tableProfile_spec {V W : Type*} [CommRing W] (t : Traversal V W) (k : ℕ) :
    (tableProfile k t).1 = table k t ∧ nodeCount t ≤ (tableProfile k t).2 ∧
      (tableProfile k t).2 ≤ 644 * nodeCount t := by
  have hj : (∑ i : Fin 7, ∑ _ ∈ Finset.range (i.val + 1), (19 + 4 : ℕ)) = 644 := by decide
  induction t with
  | skip =>
    simp only [tableProfile, table, nodeCount, materializeSeven_spec, atomProfile_spec,
      apply_ite Prod.fst, apply_ite Prod.snd]
    exact ⟨trivial, by decide, by decide⟩
  | tip =>
    simp only [tableProfile, table, nodeCount, materializeSeven_spec, atomProfile_spec,
      apply_ite Prod.fst, apply_ite Prod.snd]
    exact ⟨trivial, by decide, by decide⟩
  | stem w l ih =>
    obtain ⟨he, hl, hu⟩ := ih
    simp only [tableProfile, table, nodeCount, materializeSeven_spec, stemProfile_spec, he,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ⟨trivial, by omega, by omega⟩
  | join l r il ir =>
    obtain ⟨he, hl, hu⟩ := il
    obtain ⟨hf, hr, hv⟩ := ir
    simp only [tableProfile, table, nodeCount, materializeSeven_spec, mixProfile_spec, fst_sum,
      snd_sum, he, hf, hj]
    exact ⟨trivial, by omega, by omega⟩

/-- The scalar-work bound for support inversion at index `m`: one subtraction, plus for
each `i<m` the recursively charged inversion, one multiply and one addition. Only `m≤6`
is used. Binomial coefficients have second index at most six and use bounded integer work
via `Nat.fast_choose`; integer index arithmetic is not included in the field-work count.

Sources: Tsirogiannis and Sandel (2014), equation (15); cost of triangular inversion derived
here, https://doi.org/10.1186/1748-7188-9-15. -/
def inversionWork : ℕ → ℕ
  | 0 => 1
  | m+1 => 2 * inversionWork m + 2

private theorem inversionWork_eq (m : ℕ) : inversionWork m =
    1 + ∑ i : Fin m, (inversionWork i.val + 2) := by
  induction m with
  | zero => simp [inversionWork]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,inversionWork]
    omega

/-- Sum measured ring or monoid values over a finite set, starting from zero. Each term is
computed once and its count includes one scalar accumulator addition.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; measured summation defined here,
https://doi.org/10.1186/1748-7188-9-15. -/
def sumSteps {A W : Type*} [AddCommMonoid W] (s : Finset A) (f : A → W × ℕ) : W × ℕ :=
  ∑ i ∈ s, let v := f i; (v.1, v.2 + 1)

private theorem sumSteps_spec {A W : Type*} [AddCommMonoid W] (s : Finset A) (f : A → W × ℕ) :
    sumSteps s f = (∑ i ∈ s, (f i).1, ∑ i ∈ s, ((f i).2 + 1)) :=
  Prod.ext (fst_sum _ _) (snd_sum _ _)

/-- Evaluate support inversion over a ring, reading `H` as materialized registers. For each
`i < m`, recursively compute its exact-support contribution, multiply by the binomial coefficient
and add to the accumulator; finally subtract the sum from `H m`. Return value and scalar work.

Sources: Tsirogiannis and Sandel (2014), equations (13)–(15); measured inversion derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def exactSupportProfile {W : Type*} [Ring W] (s : ℕ) (H : ℕ → W) (m : ℕ) : W × ℕ :=
  let z := sumSteps Finset.univ fun i : Fin m =>
    binaryStep (· * ·) (((s - i.val).choose (m - i.val) : W), 0) (exactSupportProfile s H i.val)
  binaryStep (· - ·) (H m, 0) z
termination_by m

/-- For any ring, population size `s`, materialized observations `H`, and support size `m`,
the instrumented inversion returns `exactSupport s H m` in exactly `inversionWork m`
scalar operations, not counting bounded integer binomial arithmetic.

Sources: Tsirogiannis and Sandel (2014), equation (15); measured inversion proof derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem exactSupportProfile_spec {W : Type*} [Ring W] (s : ℕ) (H : ℕ → W) (m : ℕ) :
    exactSupportProfile s H m = (exactSupport s H m, inversionWork m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [exactSupportProfile, exactSupport, inversionWork_eq m, sumSteps_spec]
    simp only [fun i : Fin m => ih i.val i.isLt, binaryStep, zero_add, Nat.add_assoc]
    exact Prod.ext rfl (Nat.add_comm _ _)

/-- Evaluate one raw moment of order `j ≤ 3` at sample size `r` on a finite field-weighted
traversal. Materialize the seven measured table runs, then use their stored rows in measured
support inversion, reweighting and normalization. Return the value and the actual count;
there is no second evaluation of a child or table to compute the count.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; measured raw-moment algorithm derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
def rawMomentProfile {V W : Type*} [Field W] (t : Traversal V W) (r : ℕ) (j : Fin 4) : W × ℕ :=
  let s := tipCount t
  let h := materializeSeven fun k => let q := tableProfile k.val t; (q.1[k.val], q.2)
  let z := sumSteps (Finset.range 7) fun m =>
    let weight := binaryStep (· / ·) ((r.choose m : W), 0) ((s.choose m : W), 0)
    binaryStep (· * ·) weight (exactSupportProfile s (fun k => component j (row h.1 k)) m)
  let q := binaryStep (· / ·) z (powerSteps (r.choose 2 : W) j.val)
  (q.1, h.2 + q.2)

/-- Over any field, for every finite traversal, size `r` and order `j ≤ 3`, the measured raw
moment equals `rawMoment`. Its returned cost is exactly the sum of its seven measured table
costs plus `388 + j + 1` scalar operations for support inversion, reweighting and normalization.

Sources: Tsirogiannis and Sandel (2014), Lemma 2; exact cost proof derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem rawMomentProfile_spec {V W : Type*} [Field W] (t : Traversal V W) (r : ℕ) (j : Fin 4) :
    rawMomentProfile t r j = (rawMoment t r j,
      (∑ k : Fin 7, (tableProfile k.val t).2) + 388 + j.val + 1) := by
  have hrows : materializeSeven (fun k : Fin 7 =>
        let q := tableProfile k.val t; (q.1[k.val], q.2)) =
      (Vector.ofFn (smallSampleMoments t), ∑ k : Fin 7, (tableProfile k.val t).2) := by
    rw [materializeSeven_spec]
    congr 1
    apply congrArg Vector.ofFn
    funext k
    simp only [(tableProfile_spec t k.val).1, smallSampleMoments]
  have hc : (∑ m ∈ Finset.range 7, (inversionWork m + 3)) = 388 := by decide
  simp only [rawMomentProfile, hrows, sumSteps_spec, exactSupportProfile_spec, powerSteps_spec,
    binaryStep, rawMoment, zero_add]
  congr 1
  have hsum : (∑ m ∈ Finset.range 7, (1 + inversionWork m + 1 + 1)) = 388 := by
    simpa only [Nat.add_comm 1 (inversionWork _), Nat.add_assoc] using hc
  omega

private theorem moment_work_bounds {V W : Type*} [Field W] (t : Traversal V W) (r : ℕ) (j : Fin 4) :
    7 * nodeCount t ≤ (rawMomentProfile t r j).2 ∧
    (rawMomentProfile t r j).2 ≤ 4508 * nodeCount t + 392 := by
  have hl : (∑ _ : Fin 7, nodeCount t) ≤ ∑ k : Fin 7, (tableProfile k.val t).2 :=
    Finset.sum_le_sum fun k _ => (tableProfile_spec t k.val).2.1
  have hu : (∑ k : Fin 7, (tableProfile k.val t).2) ≤ ∑ _ : Fin 7, 644 * nodeCount t :=
    Finset.sum_le_sum fun k _ => (tableProfile_spec t k.val).2.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hl hu
  rw [rawMomentProfile_spec]
  have h := j.isLt
  constructor <;> dsimp only <;> omega

/-- Given measured first and second real raw moments and a delayed measured third moment,
compute variance, test positivity, and only on the positive branch evaluate the third moment,
the standardized numerator, its square-root denominator and the quotient. The value is `none`
for nonpositive variance. Counts include one for the test and one for a square root when taken.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; branch-sensitive assembly derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def finishProfile (μ m₂ : ℝ × ℕ) (third : Unit → ℝ × ℕ) : Option ℝ × ℕ :=
  let v := binaryStep (· - ·) m₂ (powerSteps μ.1 2)
  let positive := binaryStep (fun a b : ℝ => decide (a < b)) (0, 0) (v.1, 0)
  let priorWork := μ.2 + v.2 + positive.2
  if positive.1 then
    let m₃ := third ()
    let q := binaryStep (· * ·) (binaryStep (· * ·) (3, 0) (μ.1, 0)) (v.1, 0)
    let num := binaryStep (· - ·) (binaryStep (· - ·) m₃ q) (powerSteps μ.1 3)
    let root : ℝ × ℕ := (Real.sqrt v.1, 1)
    let answer := binaryStep (· / ·) num (powerSteps root.1 3)
    (some answer.1, priorWork + root.2 + answer.2)
  else (none, priorWork)

private theorem finishProfile_eq (a b : ℝ × ℕ) (c : Unit → ℝ × ℕ) :
    finishProfile a b c =
      let v := b.1 - a.1 ^ 2
      if 0 < v then
        (some (((c ()).1 - 3 * a.1 * v - a.1 ^ 3) / (Real.sqrt v)^3), a.2 + b.2 + (c ()).2 + 16)
      else (none, a.2 + b.2 + 4) := by
  simp only [finishProfile, binaryStep, powerSteps_spec, zero_add, decide_eq_true_eq]
  split <;> exact Prod.ext (by rfl) (by dsimp only; omega)

/-- Run the measured skewness algorithm on a finite real-weighted traversal for natural sample
size `r`. Return both skewness and executed scalar instructions; the third raw moment is not
computed if variance is nonpositive. The sampling interpretation requires separated labels and
`r ≤ s`. Costs concern this traversal algorithm, not an input-independent lower bound.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; the paired evaluator is derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def computedSkewnessProfile {V : Type*} (t : Traversal V ℝ) (r : ℕ) : Option ℝ × ℕ :=
  finishProfile (rawMomentProfile t r 1) (rawMomentProfile t r 2) (fun _ => rawMomentProfile t r 3)

/-- For a real-weighted traversal and natural sample size, the computed skewness is the value
returned by the measured end-to-end evaluation. It is undefined at zero variance.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; measured evaluator derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
noncomputable def computedSkewness {V : Type*} (t : Traversal V ℝ) (r : ℕ) : Option ℝ :=
  (computedSkewnessProfile t r).1

private theorem profile_value_bounds {V : Type*} (t : Traversal V ℝ) (r : ℕ) :
    (computedSkewnessProfile t r).1 = skewnessValue t r ∧
    14 * nodeCount t ≤ (computedSkewnessProfile t r).2 ∧
    (computedSkewnessProfile t r).2 ≤ 13524 * nodeCount t + 1200 := by
  obtain ⟨l₁,u₁⟩ := moment_work_bounds t r (1 : Fin 4)
  obtain ⟨l₂,u₂⟩ := moment_work_bounds t r (2 : Fin 4)
  obtain ⟨_,u₃⟩ := moment_work_bounds t r (3 : Fin 4)
  have hv (j : Fin 4) : (rawMomentProfile t r j).1 = rawMoment t r j := by
    rw [rawMomentProfile_spec]
  simp only [computedSkewnessProfile, finishProfile_eq, hv, skewnessValue]
  split <;> refine ⟨rfl, ?_, ?_⟩ <;> dsimp only <;> omega

/-- For every separated real-weighted traversal with decidable tip-label equality and `r ≤ s`,
the *same run* returns the exact finite-population skewness and an executed scalar count between
`14 N` and `13524 N + 1200`, with `N` its number of constructors. The lower bound holds even
when the zero-variance branch skips the third moment. This is Θ(N) for this explicit evaluator
in the stated scalar model, not a lower bound on other representations or algorithms.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; exact value and two-sided measured cost
derived here, https://doi.org/10.1186/1748-7188-9-15. -/
theorem computedSkewnessProfile_spec {V : Type*} [DecidableEq V] (t : Traversal V ℝ)
    (ht : Separated t) (r : ℕ) (hr : r ≤ tipCount t) :
    let run := computedSkewnessProfile t r
    run.1 = skewness (tipSet t) (traversalCost t) r ∧
      14 * nodeCount t ≤ run.2 ∧ run.2 ≤ 13524 * nodeCount t + 1200 :=
  ⟨(profile_value_bounds t r).1.trans (skewnessValue_eq t ht r hr), (profile_value_bounds t r).2⟩

/-- For every separated real-weighted traversal with decidable tip-label equality and `r ≤ s`,
the computed value equals the standardized third central moment, returning `none` at zero variance.

Sources: Tsirogiannis and Sandel (2014), Theorem 3; value projection of the measured algorithm,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem computedSkewness_eq {V : Type*} [DecidableEq V] (t : Traversal V ℝ) (ht : Separated t)
    (r : ℕ) (hr : r ≤ tipCount t) :
    computedSkewness t r = skewness (tipSet t) (traversalCost t) r :=
  (computedSkewnessProfile_spec t ht r hr).1

/-! ## Representing every finite graph tree by a linear-size traversal -/

private def graft {V W : Type*} [DecidableEq V] (p x : V) (w : W) : Traversal V W → Traversal V W
  | .skip => .skip
  | .tip a => if a = p then .join (.tip p) (.stem w (.tip x)) else .tip a
  | .stem a t => .stem a (graft p x w t)
  | .join l r => .join (graft p x w l) (graft p x w r)

private def collapse {V : Type*} [DecidableEq V] (p x u : V) := if u = x then p else u

private theorem graft_mem {V W : Type*} [DecidableEq V] (p x : V) (w : W) (t : Traversal V W)
    (hx : x ∉ tipSet t) (u : V) : u ∈ tipSet (graft p x w t) ↔ collapse p x u ∈ tipSet t := by
  induction t with
  | skip => simp [graft,tipSet]
  | tip a =>
    have hxa : x ≠ a := by simpa [tipSet] using hx
    by_cases h : a = p <;> by_cases h' : u = x <;> simp_all [graft,tipSet,collapse]
    grind
  | stem a t ih => exact ih hx
  | join l r il ir =>
    change x ∉ tipSet l ∪ tipSet r at hx
    simp only [Finset.mem_union, not_or] at hx
    simp only [graft, tipSet, Finset.mem_union, il hx.1, ir hx.2]

private theorem graft_valid {V W : Type*} [DecidableEq V] (p x : V) (w : W) (t : Traversal V W)
    (ht : Separated t) (hx : x ∉ tipSet t) : Separated (graft p x w t) ∧
    nodeCount (graft p x w t) = nodeCount t + if p ∈ tipSet t then 3 else 0 := by
  induction t with
  | skip => simp [graft,Separated,nodeCount,tipSet]
  | tip a =>
    by_cases ha : a = p
    · subst a
      have hn : p ≠ x := Ne.symm (by simpa [tipSet] using hx)
      simp [graft,Separated,nodeCount,tipSet,hn]
    · simp [graft,Separated,nodeCount,tipSet,ha,Ne.symm ha]
  | stem a l ih =>
    obtain ⟨h1,h2⟩ := ih ht hx
    refine ⟨h1,?_⟩
    by_cases h : p ∈ tipSet l <;> simp [graft,nodeCount,tipSet,h] at h2 ⊢ <;> omega
  | join l r ihl ihr =>
    obtain ⟨hd,hl,hr⟩ := ht
    change x ∉ tipSet l ∪ tipSet r at hx
    simp only [Finset.mem_union,not_or] at hx
    obtain ⟨sl,nl⟩ := ihl hl hx.1
    obtain ⟨sr,nr⟩ := ihr hr hx.2
    have hdis : Disjoint (tipSet (graft p x w l)) (tipSet (graft p x w r)) := by
      apply Finset.disjoint_left.mpr
      exact fun z hz hz' => Finset.disjoint_left.mp hd ((graft_mem p x w l hx.1 z).mp hz)
        ((graft_mem p x w r hx.2 z).mp hz')
    refine ⟨⟨hdis,sl,sr⟩,?_⟩
    simp only [graft,nodeCount,nl,nr,tipSet,Finset.mem_union]
    by_cases hpl : p ∈ tipSet l
    · have hpr := Finset.disjoint_left.mp hd hpl
      simp [hpl,hpr]; omega
    · by_cases hpr : p ∈ tipSet r <;> simp [hpl,hpr]
      omega

private theorem graft_cost {V W : Type*} [DecidableEq V] [CommRing W] (p x : V) (w : W)
    (t : Traversal V W) (ht : Separated t) (hx : x ∉ tipSet t) (u v : V) :
    traversalCost (graft p x w t) s(u,v) =
      traversalCost t s(collapse p x u,collapse p x v) +
        if p ∈ tipSet t then (if crosses {x} s(u,v) then w else 0) else 0 := by
  induction t with
  | skip => simp [graft,traversalCost,tipSet]
  | tip a =>
    by_cases h : a = p
    · subst a
      simp [graft,traversalCost,tipSet]
      rfl
    · simp [graft,traversalCost,tipSet,h,Ne.symm h]
  | stem a l ih =>
    have he : crosses (tipSet (graft p x w l)) s(u,v) =
        crosses (tipSet l) s(collapse p x u,collapse p x v) := by
      simp only [crosses,Sym2.lift_mk,graft_mem p x w l hx]
    simp only [graft,traversalCost,tipSet,ih ht hx,he]
    exact add_right_comm _ _ _
  | join l r il ir =>
    obtain ⟨hd,hl,hr⟩ := ht
    change x ∉ tipSet l ∪ tipSet r at hx
    simp only [Finset.mem_union,not_or] at hx
    simp only [graft,traversalCost,tipSet,Finset.mem_union,il hl hx.1,ir hr hx.2]
    by_cases hpl : p ∈ tipSet l
    · have hpr := Finset.disjoint_left.mp hd hpl
      simp [hpl,hpr]; ring
    · by_cases hpr : p ∈ tipSet r <;> simp [hpl,hpr,add_assoc]

private def retain {V W : Type*} [DecidableEq V] (S : Finset V) : Traversal V W → Traversal V W
  | .skip => .skip
  | .tip v => if v ∈ S then .tip v else .skip
  | .stem w l => .stem w (retain S l)
  | .join l r => .join (retain S l) (retain S r)

private theorem retain_tips {V W : Type*} [DecidableEq V] (S : Finset V) (t : Traversal V W) :
    tipSet (retain S t) = tipSet t ∩ S := by
  induction t with
  | skip => simp [retain,tipSet]
  | tip v => by_cases hv : v ∈ S <;> simp [retain,tipSet,hv]
  | stem _ l ih => exact ih
  | join l r il ir => simp [retain,tipSet,il,ir,Finset.union_inter_distrib_right]

private theorem retain_valid {V W : Type*} [DecidableEq V] (S : Finset V) (t : Traversal V W)
    (ht : Separated t) : Separated (retain S t) ∧ nodeCount (retain S t) = nodeCount t := by
  induction t with
  | skip => exact ⟨trivial,rfl⟩
  | tip v => by_cases hv : v ∈ S <;> simp [retain,Separated,nodeCount,hv]
  | stem w l ih => exact ⟨(ih ht).1, congrArg (·+1) (ih ht).2⟩
  | join l r il ir =>
    obtain ⟨hd,hl,hr⟩ := ht
    refine ⟨⟨?_,(il hl).1,(ir hr).1⟩,by simp [retain,nodeCount,(il hl).2,(ir hr).2]⟩
    rw [retain_tips,retain_tips]
    exact hd.mono Finset.inter_subset_left Finset.inter_subset_left

private theorem retain_cost {V W : Type*} [DecidableEq V] [CommRing W] (S : Finset V)
    (t : Traversal V W) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    traversalCost (retain S t) s(u,v) = traversalCost t s(u,v) := by
  induction t with
  | skip => rfl
  | tip a => by_cases h : a ∈ S <;> simp [retain,traversalCost,h]
  | stem w l ih => simp [retain,traversalCost,ih,crosses,retain_tips,hu,hv]
  | join l r il ir => exact congrArg₂ (·+·) il ir

private theorem cost_of_path {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (w : Sym2 V → ℝ)
    {u v : V} (q : G.Walk u v) (hq : q.IsPath) : cost G hG w u v = (q.edges.map w).sum := by
  classical
  by_cases h : u = v
  · subst v
    have he := (hG.existsUnique_path u u).unique hq SimpleGraph.Walk.IsPath.nil
    subst q
    simp [cost]
  · rw [cost, ite_eq_right h,
      (hG.existsUnique_path u v).unique (hG.existsUnique_path u v).exists.choose_spec hq]

private theorem peeled_costs {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (w : Sym2 V → ℝ)
    {x p : V} (hxp : G.Adj x p) (hG' : (G.induce {x}ᶜ).IsTree) :
    let w' := w ∘ Sym2.map (Subtype.val : ({x}ᶜ : Set V) → V)
    (∀ u v : ({x}ᶜ : Set V), cost _ hG' w' u v = cost G hG w u.val v.val) ∧
      ∀ v : ({x}ᶜ : Set V), cost G hG w x v.val =
        w s(x,p) + cost _ hG' w' ⟨p,by simpa using hxp.ne.symm⟩ v := by
  intro w'
  let f : G.induce {x}ᶜ →g G := ⟨Subtype.val,fun h => h⟩
  have inj : Function.Injective f := Subtype.val_injective
  constructor
  · intro u v
    obtain ⟨q,hq⟩ := (hG'.existsUnique_path u v).exists
    have hm : (q.map f).IsPath := (SimpleGraph.Walk.isPath_map_iff_of_injective inj).mpr hq
    change cost _ hG' w' u v = cost G hG w (f u) (f v)
    rw [cost_of_path hG' w' q hq, cost_of_path hG w (q.map f) hm, SimpleGraph.Walk.edges_map,
      List.map_map]
    rfl
  · intro v
    let p' : ({x}ᶜ : Set V) := ⟨p,by simpa using hxp.ne.symm⟩
    obtain ⟨q,hq⟩ := (hG'.existsUnique_path p' v).exists
    have hm : (q.map f).IsPath := (SimpleGraph.Walk.isPath_map_iff_of_injective inj).mpr hq
    have hx : x ∉ (q.map f).support := by
      rw [SimpleGraph.Walk.support_map]
      intro h
      obtain ⟨a,_,ha⟩ := List.mem_map.mp h
      exact a.property ha
    have hp : (SimpleGraph.Walk.cons hxp (q.map f)).IsPath := hm.cons hx
    change cost G hG w x (f v) = w s(x,p) + cost _ hG' w' p' v
    rw [cost_of_path hG w _ hp, cost_of_path hG' w' q hq, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_map, List.map_cons, List.map_map,List.sum_cons]
    rfl

universe u v

private theorem realize_aux {L : Type v} [DecidableEq L] (n : ℕ) :
    ∀ (V : Type u) [Fintype V], Fintype.card V = n → ∀ (G : SimpleGraph V) (hG : G.IsTree)
      (w : Sym2 V → ℝ) (f : V ↪ L), ∃ t : Traversal L ℝ, Separated t ∧ nodeCount t + 2 = 3*n ∧
        (∀ z, z ∈ tipSet t ↔ ∃ a, f a = z) ∧
        ∀ a b, traversalCost t s(f a,f b) = cost G hG w a b := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hn G hG w f
    rcases subsingleton_or_nontrivial V with hs | hs
    · let := hs
      let y := hG.connected.nonempty.some
      let : Unique V := uniqueOfSubsingleton y
      have hn1 : n = 1 := by simpa only [Fintype.card_unique] using hn.symm
      refine ⟨.tip (f y),trivial,by simp [nodeCount,hn1],?_,?_⟩
      · intro z
        simp only [tipSet,Finset.mem_singleton]
        constructor
        · exact fun h => ⟨y,h.symm⟩
        · rintro ⟨a,rfl⟩; rw [Subsingleton.elim a y]
      · intro a b
        rw [Subsingleton.elim b a,
          cost_of_path hG w SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil]
        rfl
    · let := hs
      obtain ⟨x,hx⟩ := hG.exists_vert_degree_one_of_nontrivial
      have hnbr : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by
        rw [G.card_neighborFinset_eq_degree,hx]; decide)
      obtain ⟨p,hp⟩ := hnbr
      have ha := (G.mem_neighborFinset x p).mp hp
      let U := ({x}ᶜ : Set V)
      let G' := G.induce U
      have ht' : G'.IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hx,
        hG.isAcyclic.induce U⟩
      let g : U ↪ L := (Function.Embedding.subtype _).trans f
      let w' := w ∘ Sym2.map (Subtype.val : U → V)
      have hc : Fintype.card U + 1 = n := by
        rw [← hn, ← Fintype.card_option]
        exact Fintype.card_congr (Equiv.optionSubtypeNe x)
      obtain ⟨t,hsep,hlen,hset,hcost⟩ := ih (Fintype.card U) (by omega) U rfl G' ht' w' g
      let p' : U := ⟨p,by simpa [U] using ha.ne.symm⟩
      have hnew : f x ∉ tipSet t := by
        intro hh
        obtain ⟨a,he⟩ := (hset _).mp hh
        have ha' : a.val ∉ ({x} : Set V) := a.property
        exact ha' (Set.mem_singleton_iff.mpr (f.injective he))
      have hpar : f p ∈ tipSet t := (hset _).mpr ⟨p',rfl⟩
      obtain ⟨hv,hl⟩ := graft_valid (f p) (f x) (w s(x,p)) t hsep hnew
      rw [ite_eq_left hpar] at hl
      obtain ⟨hold,hfresh⟩ := peeled_costs hG w ha ht'
      let tr := graft (f p) (f x) (w s(x,p)) t
      refine ⟨tr,hv,by change nodeCount (graft _ _ _ t) + 2 = _; omega,?_,?_⟩
      · intro z
        rw [graft_mem _ _ _ _ hnew, hset]
        by_cases hz : z = f x
        · subst z
          exact ⟨fun _ => ⟨x,rfl⟩,fun _ => ⟨p',by simp [collapse,g,p']⟩⟩
        · simp only [collapse, hz, ite_false]
          exact ⟨fun ⟨a,ha'⟩ => ⟨a.val,ha'⟩,fun ⟨a,ha'⟩ =>
            ⟨⟨a,fun h => hz (ha'.symm.trans (congrArg f h))⟩,ha'⟩⟩
      · have hpair (a b : V) (hb : b ≠ x) : traversalCost tr s(f a,f b) = cost G hG w a b := by
          let b' : U := ⟨b,hb⟩
          rw [graft_cost _ _ _ _ hsep hnew, ite_eq_left hpar]
          by_cases haa : a = x
          · subst a
            suffices traversalCost t s(f p,f b) + w s(x,p) = cost G hG w x b by
              simpa [collapse, f.injective.ne hb, crosses] using this
            rw [show traversalCost t s(f p,f b) = cost G' ht' w' p' b' from hcost p' b',
              hfresh b', add_comm]
          · let a' : U := ⟨a,haa⟩
            have hc' : traversalCost t s(f a,f b) = cost G hG w a b :=
              (hcost a' b').trans (hold a' b')
            simpa [collapse,f.injective.ne haa,f.injective.ne hb,crosses] using hc'
        intro a b
        by_cases hb : b = x
        · subst b
          by_cases ha' : a = x
          · subst a
            rw [graft_cost _ _ _ _ hsep hnew, ite_eq_left hpar,
              cost_of_path hG w SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil]
            simp [collapse,crosses,show traversalCost t s(f p,f p) = cost G' ht' w' p' p' from
              hcost p' p',cost]
          · rw [Sym2.eq_swap, hpair x a ha', CommunityDistance.cost_comm G hG w]
        · exact hpair a b hb

private theorem skew_congr {V : Type*} [DecidableEq V] (S : Finset V) (r : ℕ)
    (d d' : Sym2 V → ℝ) (h : ∀ A ⊆ S, meanPairwiseDistance d A = meanPairwiseDistance d' A) :
    skewness S d r = skewness S d' r := by
  let P := S.powersetCard r
  have he (g : ℝ → ℝ) : (𝔼 A ∈ P, g (meanPairwiseDistance d A)) =
      𝔼 A ∈ P, g (meanPairwiseDistance d' A) :=
    Finset.expect_congr rfl fun A ha => congrArg g (h A (Finset.mem_powersetCard.mp ha).1)
  have hm : (𝔼 A ∈ P, meanPairwiseDistance d A) = 𝔼 A ∈ P, meanPairwiseDistance d' A := he id
  let μ := 𝔼 A ∈ P, meanPairwiseDistance d' A
  unfold skewness
  dsimp only
  rw [hm, he (fun x => (x-μ)^2), he (fun x => (x-μ)^3)]

/-- Every finite rooted simple tree with real edge weights has a separated tip traversal with
exactly `3|E| + 1` constructors. For each admissible sample size, the measured skewness
run returns the mathematical value and incurs between `42|E| + 14` and `40572|E| + 14724`
scalar operations on that explicit traversal (not including graph serialization).
Its pair cost agrees on distinct tips with the sum of weights
along the unique graph path. For every size `r` at most the tip count, its four computed raw
moments are the uniform averages of powers `0,…,3` of the original graph's MPD, and its
computed skewness is the original graph's standardized third central moment or `none` at
zero variance. The same traversal works for all sizes and all moments. The construction also
covers a singleton graph and permits zero or negative weights.

Sources: Tsirogiannis and Sandel (2014), definitions and Theorem 3; the input representation
and the bridge to unique simple-graph paths are derived here,
https://doi.org/10.1186/1748-7188-9-15. -/
theorem exists_exact_traversal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.IsTree) (root : V) (w : Sym2 V → ℝ) :
    let S := tips G root
    let d := pairPathCost G hG w
    ∃ t : Traversal V ℝ, Separated t ∧ tipSet t = S ∧ nodeCount t = 3*G.edgeSet.ncard+1 ∧
      (∀ p ∈ tipPairs S, traversalCost t p = d p) ∧ ∀ r ≤ S.card,
        (∀ j : Fin 4, (rawMomentProfile t r j).1 =
          𝔼 A ∈ S.powersetCard r, meanPairwiseDistance d A ^ j.val) ∧
        let run := computedSkewnessProfile t r
        run.1 = skewness S d r ∧ 42 * G.edgeSet.ncard + 14 ≤ run.2 ∧
          run.2 ≤ 40572 * G.edgeSet.ncard + 14724 := by
  intro S d
  obtain ⟨q,hq,hn,hset,hw⟩ := realize_aux (Fintype.card V) V rfl G hG w (Function.Embedding.refl V)
  let t := retain S q
  have hU : tipSet q = Finset.univ := Finset.eq_univ_of_forall fun x => (hset x).mpr ⟨x,rfl⟩
  have hS : tipSet t = S := by simp [t,retain_tips,hU]
  obtain ⟨ht,hsize⟩ := retain_valid S q hq
  have he := hG.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at he
  have hcost (p : Sym2 V) (hp : p ∈ tipPairs S) : traversalCost t p = d p := by
    have hs := Finset.mem_sym2_iff.mp (Finset.mem_filter.mp hp).1
    have hx := hs _ (Sym2.out_fst_mem p)
    have hy := hs _ (Sym2.out_snd_mem p)
    have hout : s(p.out.1,p.out.2) = p := p.out_eq
    calc
      _ = traversalCost t s(p.out.1,p.out.2) := congrArg (traversalCost t) hout.symm
      _ = traversalCost q s(p.out.1,p.out.2) := retain_cost S q hx hy
      _ = _ := hw p.out.1 p.out.2
  have hmp (A : Finset V) (ha : A ⊆ S) : meanPairwiseDistance (traversalCost t) A =
      meanPairwiseDistance d A := by
    unfold meanPairwiseDistance
    congr 1
    exact Finset.sum_congr rfl fun p hp => hcost p <| Finset.mem_filter.mpr
      ⟨Finset.sym2_mono ha (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have hnodes : nodeCount t = 3*G.edgeSet.ncard+1 := by change nodeCount (retain S q) = _; omega
  refine ⟨t, ht, hS, hnodes, hcost, ?_⟩
  intro r hr
  have hh : r ≤ tipCount t := by rw [tipCount_eq t ht,hS]; exact hr
  constructor
  · intro j
    rw [rawMomentProfile_spec, rawMoment_eq t ht r hh, hS]
    exact Finset.expect_congr rfl fun A ha =>
      congrArg (· ^ j.val) (hmp A (Finset.mem_powersetCard.mp ha).1)
  · obtain ⟨hv, hl, hu⟩ := computedSkewnessProfile_spec t ht r hh
    rw [hS] at hv
    exact ⟨hv.trans (skew_congr S r _ _ hmp), by omega, by omega⟩

end TreeMoments

end Domains.Biology.Phylogenetics.MPDMoments
