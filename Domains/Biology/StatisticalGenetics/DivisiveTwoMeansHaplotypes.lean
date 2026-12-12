/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KMeans
public import MathlibExt.InformationTheory.HammingCubeEuclidean
public import CSLibExt.Databases.ThresholdAlgorithm
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Divisive two-means selection of conditioning haplotypes

Panel indices, not binary words, are partitioned: identical haplotypes remain distinct. Splits
use Euclidean centroids on node-selected sites. Each donor is scored over the full window,
but only against target copies whose secondary cluster contains that donor.
A nonempty seed on each side and keeping the previous label at a distance tie make every split
proper, even on identical words. Ten rounds need not attain a global or local minimum.

Supplementary Algorithm 1 uses the other child of the last split for top-up. Its inclusive
quantile cutoff can overfill at a tie. To implement the stated fixed size, take just the needed
number at that cutoff. Leaf sizes are strictly less than the threshold; the balanced-level
work count is a cost model, not a claim that the actual splits are balanced.
-/

@[expose] public section

namespace DivisiveHaplotypes

open Finset HammingCube Cslib.MachineLearning.KMeans
open Cslib.Databases (exists_isTopKAmong)

/-- Given a panel of binary words indexed by `I` on finitely many sites, a finite node `s`,
left members `a ⊆ s` and centers `u,v`, sum the squared Euclidean residuals on `a` about `u`
and on `s ∖ a` about `v`. As a formula this is also defined without `a ⊆ s`.
Sources:
O'Connell et al., Online Methods, “Divisive K-Means clustering to partition the data”,
https://doi.org/10.1038/ng.3583. -/
noncomputable def twoMeansCost {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (s a : Finset I)
    (u v : EuclideanSpace ℝ J) : ℝ :=
  (∑ i ∈ a, ‖vertex (H i) - u‖ ^ 2) + ∑ i ∈ s \ a, ‖vertex (H i) - v‖ ^ 2

/-- For any binary panel on finitely many sites, finite sets `s,a` and arbitrary centers
`u,v`, the two residual sums equal those about the two arithmetic centroids plus the size
of each class times the squared displacement of its center. An empty class contributes zero.
Sources:
Derived here using the centroid identity for the objective in O'Connell et al.,
Online Methods, https://doi.org/10.1038/ng.3583. -/
theorem twoMeansCost_eq_variance_add {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (s a : Finset I)
    (u v : EuclideanSpace ℝ J) :
    let X := fun i => vertex (H i)
    let b := s \ a
    twoMeansCost H s a u v = twoMeansCost H s a (centroid X a) (centroid X b) +
      a.card * ‖centroid X a - u‖ ^ 2 + b.card * ‖centroid X b - v‖ ^ 2 := by
  dsimp only
  unfold twoMeansCost
  linarith only [sum_sq_eq (fun i => vertex (H i)) a u,
    sum_sq_eq (fun i => vertex (H i)) (s \ a) v]

private theorem exists_nearer {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : I → E) {a : Finset I} (ha : a.Nonempty) {v : E} (hv : centroid X a ≠ v) :
    ∃ i ∈ a, ‖X i - centroid X a‖ < ‖X i - v‖ := by
  by_contra! h
  have hl := sum_le_sum (s := a) fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2
  have hp : 0 < (a.card : ℝ) * ‖centroid X a - v‖ ^ 2 :=
    mul_pos (Nat.cast_pos.mpr ha.card_pos) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))
  linarith only [hl, hp, sum_sq_eq X a v]

private abbrev Proper {I : Type*} [DecidableEq I] (s : Finset I) :=
  {a : Finset I // a ⊆ s ∧ a.Nonempty ∧ (s \ a).Nonempty}

private noncomputable def round {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (s : Finset I) (a : Proper s) : Proper s := by
  classical
  let X := fun i => vertex (H i)
  let u := centroid X a.val
  let v := centroid X (s \ a.val)
  let left := s.filter fun i => if i ∈ a.val then ‖X i - u‖ ≤ ‖X i - v‖ else ‖X i - u‖ < ‖X i - v‖
  refine ⟨left, filter_subset _ _, ?_, ?_⟩
  · by_cases e : u = v
    · obtain ⟨i, hi⟩ := a.property.2.1
      exact ⟨i, mem_filter.mpr ⟨a.property.1 hi, by simp [hi, e]⟩⟩
    · obtain ⟨i, hi, hlt⟩ := exists_nearer X a.property.2.1 e
      exact ⟨i, mem_filter.mpr ⟨a.property.1 hi, by simpa [hi] using hlt.le⟩⟩
  · by_cases e : v = u
    · obtain ⟨i, hi⟩ := a.property.2.2
      obtain ⟨his, hia⟩ := mem_sdiff.mp hi
      exact ⟨i, mem_sdiff.mpr ⟨his, by simp [left, hia, e]⟩⟩
    · obtain ⟨i, hi, hlt⟩ := exists_nearer X a.property.2.2 e
      obtain ⟨his, hia⟩ := mem_sdiff.mp hi
      exact ⟨i, mem_sdiff.mpr ⟨his, by simpa [left, his, hia] using hlt.asymm⟩⟩

private noncomputable def rounds {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (s : Finset I) : ℕ → Proper s → Proper s
  | 0, a => a
  | t + 1, a =>
    let b := round H s a
    if b.val = a.val then a else rounds H s t b

/-- On a finite cluster `s` of at least two indexed binary words, start from a singleton
versus the remaining words. Recompute both arithmetic means and assign to the closer mean
in Euclidean distance, retaining the old label on ties. Stop at unchanged labels or ten
rounds. Return the left child, a nonempty subset with nonempty complement in `s`.
Sources:
O'Connell et al., Online Methods and Supplementary Algorithm 1,
https://doi.org/10.1038/ng.3583; singleton initialization and tie convention specified here. -/
@[no_expose] noncomputable def splitLeft {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (s : Finset I) (hs : 2 ≤ s.card) :
    {a : Finset I // a ⊆ s ∧ a.Nonempty ∧ (s \ a).Nonempty} := by
  classical
  have hn : s.Nonempty := card_pos.mp (by omega)
  let i := hn.choose
  have hi : i ∈ s := hn.choose_spec
  exact rounds H s 10 ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty _,
    sdiff_nonempty_of_card_lt_card (by simpa only [card_singleton] using
      (show 1 < s.card by omega) : ({i} : Finset I).card < s.card)⟩

/-- Both children of a ten-round divisive split of a finite node with at least two binary
words have strictly smaller cardinality than the node: its cardinality is a termination measure.
Sources:
Derived here for O'Connell et al., Supplementary Algorithm 1,
https://doi.org/10.1038/ng.3583. -/
theorem splitLeft_card_lt {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (s : Finset I) (hs : 2 ≤ s.card) :
    let a := (splitLeft H s hs).val
    a.card < s.card ∧ (s \ a).card < s.card := by
  let a := splitLeft H s hs
  have hsum := card_sdiff_add_card_eq_card a.property.1
  have hp := a.property.2.1.card_pos
  have hq := a.property.2.2.card_pos
  change a.val.card < s.card ∧ (s \ a.val).card < s.card
  omega

/-- For a finite primary leaf `a`, its sibling `b` and a target `M`, add up to `M − |a|`
sibling indices closest in Euclidean distance to the arithmetic mean of the leaf's binary
vectors. At a cutoff tie take only as many as needed; if `|a| ≥ M` add none.
Sources:
O'Connell et al., Supplementary Note, Algorithm 1 (`terminate`),
https://doi.org/10.1038/ng.3583; ties resolved to implement the Online Methods' exact quota. -/
noncomputable def topUp {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) (a b : Finset I) (M : ℕ) : Finset I :=
  let score i := OrderDual.toDual ‖vertex (H i) - centroid (fun j => vertex (H j)) a‖
  a ∪ (exists_isTopKAmong score (M - a.card) b).choose

/-- If the finite leaf and sibling are disjoint, the leaf has at most `M` members and their
combined size is at least `M`, the topped-up set contains the leaf and has exactly `M` members.
Sources:
Derived here for the fixed-size convention in O'Connell et al., Online Methods and
Supplementary Algorithm 1, https://doi.org/10.1038/ng.3583. -/
theorem topUp_spec {I J : Type*} [DecidableEq I] [Fintype J]
    (H : I → J → Bool) {a b : Finset I} {M : ℕ} (hd : Disjoint a b)
    (ha : a.card ≤ M) (hab : M ≤ a.card + b.card) :
    a ⊆ topUp H a b M ∧ (topUp H a b M).card = M := by
  unfold topUp
  let score i := OrderDual.toDual ‖vertex (H i) - centroid (fun j => vertex (H j)) a‖
  obtain ⟨hsub, hc, -⟩ := (exists_isTopKAmong score (M - a.card) b).choose_spec
  exact ⟨subset_union_left, by rw [card_union_of_disjoint (hd.mono_right hsub), hc]; omega⟩

/-- A primary/secondary lookup table on a finite root `s` with target size `M`. Each index
in `s` lies in its primary leaf, which is contained in `s`, has size strictly below `M`,
and is contained in its size-`M` secondary set. All indices of a leaf have the same row.
Rows outside `s` have no meaning.
Sources:
O'Connell et al., Online Methods, “Divisive K-Means clustering to partition the data”,
https://doi.org/10.1038/ng.3583. -/
structure ClusterTable (I : Type*) (s : Finset I) (M : ℕ) where
  /-- For each index, its primary leaf and its topped-up secondary set; only rows on `s` are used.
Sources:
O'Connell et al., Supplementary Algorithm 1, https://doi.org/10.1038/ng.3583. -/
  row : I → Finset I × Finset I
  /-- For every `i ∈ s`, its primary leaf contains `i`, lies inside `s`, has less than `M`
members and is contained in the secondary set of exactly `M` members.
Sources:
O'Connell et al., Online Methods, https://doi.org/10.1038/ng.3583. -/
  valid : ∀ i ∈ s, i ∈ (row i).1 ∧ (row i).1 ⊆ s ∧ (row i).1.card < M ∧
    (row i).1 ⊆ (row i).2 ∧ (row i).2.card = M
  /-- Every `j` in the primary leaf of `i ∈ s` has precisely the same primary and secondary sets.
Sources:
O'Connell et al., Supplementary Algorithm 1, https://doi.org/10.1038/ng.3583. -/
  same : ∀ i ∈ s, ∀ j ∈ (row i).1, row j = row i

private def join {I : Type*} [DecidableEq I] {s a : Finset I} {M : ℕ} (ha : a ⊆ s)
    (l : ClusterTable I a M)
    (r : ClusterTable I (s \ a) M) : ClusterTable I s M where
  row i := if i ∈ a then l.row i else r.row i
  valid i hi := by
    by_cases h : i ∈ a
    · have v := l.valid i h
      simp only [ite_eq_left h]
      exact ⟨v.1, v.2.1.trans ha, v.2.2⟩
    · have v := r.valid i (mem_sdiff.mpr ⟨hi, h⟩)
      simp only [ite_eq_right h]
      exact ⟨v.1, v.2.1.trans sdiff_subset, v.2.2⟩
  same i hi j hj := by
    by_cases h : i ∈ a
    · simp only [ite_eq_left h] at hj ⊢
      rw [ite_eq_left ((l.valid i h).2.1 hj)]
      exact l.same i h j hj
    · have hb := mem_sdiff.mpr ⟨hi, h⟩
      simp only [ite_eq_right h] at hj ⊢
      rw [ite_eq_right (mem_sdiff.mp ((r.valid i hb).2.1 hj)).2]
      exact r.same i hb j hj

/-- In a window of length `L` indexed from zero, an offset `o < 8` retains exactly the sites
whose index is congruent to `o` modulo eight. The offset is an input, not a probability law.
Sources:
O'Connell et al., Online Methods, “Divisive K-Means clustering to partition the data”,
https://doi.org/10.1038/ng.3583. -/
def everyEighthSites {L : ℕ} (o : Fin 8) : Finset (Fin L) :=
  univ.filter fun j => j.val % 8 = o.val

private noncomputable def build {I J : Type*} [DecidableEq I]
    (H : I → J → Bool) (sites : Finset I → Finset J) (M : ℕ) (hM : 2 ≤ M)
    (s b : Finset I) (parentSites : Finset J) (hd : Disjoint s b)
    (hsize : M ≤ s.card + b.card) : ClusterTable I s M :=
  if small : s.card < M then
    let X := fun i (j : parentSites) => H i j.val
    { row := fun _ => (s, topUp X s b M)
      valid := fun _ hi => ⟨hi, Subset.rfl, small, topUp_spec X hd small.le hsize⟩
      same := fun _ _ _ _ => rfl }
  else
    let keep := sites s
    let X := fun i (j : keep) => H i j.val
    let a := splitLeft X s (by omega : 2 ≤ s.card)
    have sizes := card_sdiff_add_card_eq_card a.property.1
    have smaller := splitLeft_card_lt X s (by omega : 2 ≤ s.card)
    have h₁ : a.val.card < s.card := smaller.1
    have h₂ : (s \ a.val).card < s.card := smaller.2
    join a.property.1 (build H sites M hM a.val (s \ a.val) keep disjoint_sdiff (by omega))
      (build H sites M hM (s \ a.val) a.val keep sdiff_disjoint (by omega))
termination_by s.card

/-- For indexed binary words, a threshold `2 ≤ M` and a finite root of size at least `M`,
split each node `s` on the finite coordinates `sites s` using at most ten Lloyd rounds. Stop
on children of size strictly below `M`. Top up each leaf from its sibling using the last
split's coordinates. The table gives each index a unique primary leaf and a possibly
overlapping secondary set of size `M`. The choice `sites s = univ` uses all window sites.
Sources:
O'Connell et al., Online Methods and Supplementary Algorithm 1,
https://doi.org/10.1038/ng.3583; ties resolved as in `splitLeft` and `topUp`. -/
@[no_expose] noncomputable def divisiveTable {I J : Type*} [DecidableEq I]
    (H : I → J → Bool) (sites : Finset I → Finset J) (s : Finset I) (M : ℕ) (hM : 2 ≤ M)
    (hs : M ≤ s.card) : ClusterTable I s M :=
  build H sites M hM s ∅ ∅ (by simp) (by simpa using hs)

/-- For a cluster table on a finite panel, the primary leaves of any two panel members are
equal or disjoint. The secondary sets need not be disjoint.
Sources:
Derived here for O'Connell et al., Online Methods and Supplementary Algorithm 1,
https://doi.org/10.1038/ng.3583. -/
theorem ClusterTable.primary_eq_or_disjoint {I : Type*} {s : Finset I} {M : ℕ}
    (T : ClusterTable I s M)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    (T.row i).1 = (T.row j).1 ∨ Disjoint (T.row i).1 (T.row j).1 := by
  classical
  by_cases h : ∃ x, x ∈ (T.row i).1 ∧ x ∈ (T.row j).1
  · obtain ⟨x, hx, hy⟩ := h
    exact Or.inl (congrArg Prod.fst ((T.same i hi x hx).symm.trans (T.same j hj x hy)))
  · exact Or.inr (disjoint_left.mpr (by
      intro x hx hy
      exact h ⟨x, hx, hy⟩))

/-- For `n` diploid individuals, a table on the entire panel, target `i` and set `ibd` of
individuals estimated IBD2 with `i` in this window, take the union of the target's two
secondary sets, excluding both copies of the target and of every individual in `ibd`.
Sources:
O'Connell et al., Online Methods, “A sub-quadratic method for haplotype distance
calculations”, https://doi.org/10.1038/ng.3583. -/
def candidates {n M : ℕ} (T : ClusterTable (Fin n × Bool) univ M) (i : Fin n)
    (ibd : Finset (Fin n)) : Finset (Fin n × Bool) :=
  ((T.row (i, false)).2 ∪ (T.row (i, true)).2).filter fun j => j.1 ≠ i ∧ j.1 ∉ ibd

/-- For any whole diploid-panel table with secondary size `M`, any target and any excluded
IBD2 set, at most `2(M−1)` distinct candidates remain, also when the two rows overlap.
Sources:
O'Connell et al., Online Methods, “A sub-quadratic method for haplotype distance
calculations”, https://doi.org/10.1038/ng.3583; bound derived here. -/
theorem candidates_card_le {n M : ℕ} (T : ClusterTable (Fin n × Bool) univ M) (i : Fin n)
    (ibd : Finset (Fin n)) : (candidates T i ibd).card ≤ 2 * (M - 1) := by
  let a := (T.row (i, false)).2
  let b := (T.row (i, true)).2
  have va := T.valid (i, false) (mem_univ _)
  have vb := T.valid (i, true) (mem_univ _)
  have hsub : candidates T i ibd ⊆ a.erase (i, false) ∪ b.erase (i, true) := by
    intro j hj
    obtain ⟨hu, hn, -⟩ := mem_filter.mp hj
    rcases mem_union.mp hu with ha | hb
    · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hn (congrArg Prod.fst h), ha⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hn (congrArg Prod.fst h), hb⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_erase_of_mem (va.2.2.2.1 va.1), card_erase_of_mem (vb.2.2.2.1 vb.1),
    va.2.2.2.2, vb.2.2.2.2] at hc
  omega

/-- For a full binary window, a whole diploid-panel table, target individual `i` and donor
index `j`, take the minimum full-window Hamming distance over copies of `i` whose secondary set
contains `j`. A missing comparison contributes infinity; the result is infinity when neither
secondary set contains `j`. Equal words at different panel indices remain distinct.
Sources:
O'Connell et al., Online Methods, “A sub-quadratic method for haplotype distance calculations”
and “Divisive K-Means clustering to partition the data”, https://doi.org/10.1038/ng.3583. -/
def sharedClusterDistance {J : Type*} [Fintype J] {n M : ℕ} (H : Fin n × Bool → J → Bool)
    (T : ClusterTable (Fin n × Bool) univ M) (i : Fin n) (j : Fin n × Bool) : WithTop ℕ :=
  let d (b : Bool) : WithTop ℕ :=
    if j ∈ (T.row (i, b)).2 then ↑(hammingDist (H j) (H (i, b))) else ⊤
  min (d false) (d true)

/-- Given a finite binary window, a diploid panel table, a target, regional IBD2 exclusions
and quota `K`, choose up to `K` eligible donors ranked by `sharedClusterDistance`. Compare a
donor only with target copies in whose secondary set it occurs, using every site of the window.
Choose all eligible donors if fewer than `K` exist; ties at the cutoff are arbitrary.
Sources:
O'Connell et al., Online Methods, “Divisive K-Means clustering to partition the data”,
https://doi.org/10.1038/ng.3583. -/
noncomputable def conditioningSet {J : Type*} [Fintype J] {n M : ℕ}
    (H : Fin n × Bool → J → Bool)
    (T : ClusterTable (Fin n × Bool) univ M) (i : Fin n) (ibd : Finset (Fin n)) (K : ℕ) :=
  (exists_isTopKAmong (fun j => OrderDual.toDual (sharedClusterDistance H T i j)) K
    (candidates T i ibd)).choose

/-- For any finite diploid binary window, whole-panel table, target, IBD2 exclusions and quota,
the selected set consists of eligible donors and has size `min K |eligible|`. Every selected
donor's least full-window distance to a target copy sharing its cluster is at most every
omitted eligible donor's least such distance, allowing ties.
Sources:
Derived here for O'Connell et al., Online Methods, https://doi.org/10.1038/ng.3583. -/
theorem conditioningSet_spec {J : Type*} [Fintype J] {n M : ℕ}
    (H : Fin n × Bool → J → Bool)
    (T : ClusterTable (Fin n × Bool) univ M) (i : Fin n) (ibd : Finset (Fin n)) (K : ℕ) :
    let S := conditioningSet H T i ibd K
    let E := candidates T i ibd
    S ⊆ E ∧ S.card = min K E.card ∧ ∀ x ∈ S, ∀ y ∈ E, y ∉ S →
      sharedClusterDistance H T i x ≤ sharedClusterDistance H T i y :=
  (exists_isTopKAmong (fun j => OrderDual.toDual (sharedClusterDistance H T i j)) K
    (candidates T i ibd)).choose_spec

/-- In the balanced cost model, for `D` splitting levels, `2^d` clusters at level `d`,
and per-cluster cost `4NL/2^d` (real arithmetic), total work is `4NLD`. Here `D` counts
levels actually charged, not a rounding convention for the strict stopping threshold.
Sources:
O'Connell et al., Online Methods, displayed complexity calculation,
https://doi.org/10.1038/ng.3583; finite-level identity derived here. -/
theorem balancedLevelWork (N L D : ℕ) :
    (∑ d ∈ range D, (2 : ℝ) ^ d * (4 * N * L / (2 : ℝ) ^ d)) = 4 * N * L * D := by
  simp [mul_div_cancel₀, mul_comm, mul_left_comm]

/-- **Divisive two-means selection of conditioning haplotypes.** For a panel of `n`
diploid individuals' binary words at finitely many sites, a cluster size `2 ≤ M ≤ 2n`,
per-node site sets `sites s`, target `i`, regional IBD2 exclusions and quota `K`, split on
those sites for at most ten Euclidean Lloyd rounds. For ordered sites, `everyEighthSites` with
a node-specific offset gives the thinned variant. Top up from the sibling using the last split's
sites. Exclude the target and IBD2 individuals, then retain up to `K` donors ranked on the full
window, using only the target copies whose secondary cluster contains that donor. Identical
sequences at different indices are not identified.
Sources:
O'Connell et al., *Haplotype estimation for biobank-scale data sets*, Online Methods and
Supplementary Algorithm 1, https://doi.org/10.1038/ng.3583. -/
noncomputable def divisiveConditioningHaplotypes {J : Type*} [Fintype J] {n : ℕ}
    (H : Fin n × Bool → J → Bool) (sites : Finset (Fin n × Bool) → Finset J)
    (M : ℕ) (hM : 2 ≤ M) (hs : M ≤ n * 2) (i : Fin n) (ibd : Finset (Fin n)) (K : ℕ) :
    Finset (Fin n × Bool) :=
  conditioningSet H (divisiveTable H sites univ M hM (by simpa using hs)) i ibd K

/-- In the integer halving model, for `0 < M ≤ N` and any depth `d`, the cluster size
`⌊N/2^d⌋` is strictly below `M` exactly when `d > ⌊log₂(⌊N/M⌋)⌋`. Thus a level at size
exactly `M` still splits.
Sources:
Derived here for the strict stopping rule and balanced approximation of O'Connell et al.,
Online Methods, https://doi.org/10.1038/ng.3583. -/
theorem balanced_stop_iff {N M : ℕ} (hM : 0 < M) (hs : M ≤ N) (d : ℕ) :
    N / 2 ^ d < M ↔ Nat.log 2 (N / M) < d := by
  rw [Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.div_pos hs hM).ne',
    Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ d), Nat.div_lt_iff_lt_mul hM, Nat.mul_comm]

/-- For `N ≥ 2`, fixed window length `L` and threshold `M`, charging `4NL/2^d` per cluster
at each of `2^d` clusters through level `⌊log₂(⌊N/M⌋)⌋` costs at most `8LN⌊log₂ N⌋`.
The bound is for the balanced cost model, per Lloyd iteration, not for an arbitrary tree.
Natural division and logarithm are total, including `M = 0` (not an algorithmic threshold).
Sources:
Derived here from O'Connell et al., Online Methods, balanced complexity estimate,
https://doi.org/10.1038/ng.3583. -/
theorem balancedWork_le (N L M : ℕ) (hN : 2 ≤ N) :
    (∑ d ∈ range (Nat.log 2 (N / M) + 1), (2 : ℝ) ^ d * (4 * N * L / (2 : ℝ) ^ d)) ≤
      8 * L * N * (Nat.log 2 N : ℝ) := by
  rw [balancedLevelWork]
  have hp := Nat.log_pos (by decide : 1 < 2) hN
  have hm := Nat.log_mono_right (b := 2) (Nat.div_le_self N M)
  have hc : ((Nat.log 2 (N / M) + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 N : ℝ) := by
    exact_mod_cast (show Nat.log 2 (N / M) + 1 ≤ 2 * Nat.log 2 N by omega)
  calc
    _ ≤ (4 * N * L : ℝ) * (2 * (Nat.log 2 N : ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end DivisiveHaplotypes
