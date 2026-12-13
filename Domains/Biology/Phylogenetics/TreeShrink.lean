/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TreeMetric
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-! # The reasonable removing space of the k-shrink problem

TreeShrink (Mai and Mirarab) flags outlier long branches of a phylogenetic tree by the leaves whose
removal shrinks its diameter the most. For a finite set $A$ of leaves of a tree, with the leaf
distances $\delta$ (`IsTreeMetric`), the diameter $\mathrm{diam}(A)$ is the largest distance
between two leaves of $A$ ($0$ for fewer than two leaves), a diameter pair is a pair of two
distinct leaves at that distance, and the diameter set $D(A)$ is the set of the leaves in a
diameter pair. Removing a leaf of $D(A)$ is a reasonable removal, and the reasonable $i$-removing
space $S_i(A)$ (`removingSpace`) is the set of the sets of $i$ leaves that some chain of reasonable
removals removes. The $k$-shrink problem asks for an optimal $k$-removing set: $k$ leaves whose
removal leaves the least diameter.

## Main results

- `diamSet_erase_subset`: for at least three leaves and $a \in D(A)$,
  $D(A) \setminus \{a\} \subseteq D(A \setminus \{a\})$.
- `mem_removingSpace_of_isOptimalRemoval`: if $A$ is singly paired (every subset of at least two
  leaves has one diameter pair) and $k < |A|$, every optimal $k$-removing set lies in $S_k(A)$.
- `card_removingSpace`: if $A$ is singly paired and $k < |A|$, then $|S_k(A)| = k + 1$, and
  $S_0(A), \dots, S_k(A)$ have $(k + 1)(k + 2)/2$ sets in all.
- `exists_mem_removingSpace_of_diam`: for a diameter pair $(a, b)$ of $A$ and $1 \le k < |A|$,
  some optimal $k$-removing set lies in $S_k(A)$ and contains $a$ or $b$.

## Notes

The source works with an unrooted tree $t$ with branch lengths (nonnegative here) and its
restrictions $t|_A$ to sets $A$ of leaves. The distances between the leaves of $t|_A$ are those of
$t$, so the restricted trees enter here through their sets of leaves $A$ and the distances $\delta$
of $t$.
A diameter pair is two distinct leaves here, as in the source's "We refer to a pair of leaves in
$t$ with the highest pairwise distance as a diameter pair and call the two leaves on-diameter"; its
set of diameter pairs, the pairs $(a, b)$ with $\delta(a, b) \ge \delta(x, y)$ for all leaves
$x, y$, also admits a leaf paired with itself, the one diameter pair of a single leaf. The diameter
of fewer than two leaves is $0$, and "singly paired" asks for one diameter pair in every subset of
at least two leaves.

The source states Proposition 1 and Theorems 2 and 3 with no bound on the number $n$ of leaves or
on $k$, and Theorem 1 for every $k > 0$. In either reading of a diameter pair, Theorem 2 needs
$k < n$, as $S_n(A)$ has at most one set, and Theorem 3 needs $k \ge 1$, as the only set of
$S_0(A) = \{\emptyset\}$ contains neither $a$ nor $b$. With two distinct leaves in a diameter pair,
Proposition 1 also needs $n \ge 3$, as $D(\{a, b\} \setminus \{a\})$ is empty, and Theorems 1 and 3
need $k < n$, as $S_n(A)$ is empty; with a leaf paired with itself, they hold there too.

Not stated here: Proposition 2 and Corollary 2 of the source, the running time of its algorithm,
$O(k^2 h + n)$ for a tree of height $h$ with $n$ leaves, and its three statistical tests (per-gene,
all-gene and per-species) for outlier species.

## References

- U. Mai and S. Mirarab, "TreeShrink: fast and accurate detection of outlier long branches in
  collections of phylogenetic trees", BMC Genomics 19 (Suppl 5) (2018), 272,
  https://doi.org/10.1186/s12864-018-4620-2: Methods ("Notations and definitions", "A polynomial
  time solution to the k-shrink problem" and "Generalization to all trees"), and the proofs of its
  Additional file 1, Appendix A.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeShrink

open Finset MathlibExt.Biology.Phylogenetics.Buneman

variable {L : Type*}

-- The diameter of the leaf set `A`: the largest distance between two of its leaves, and `0` when
-- `A` is empty.
noncomputable def diam (δ : L → L → ℝ) (A : Finset L) : ℝ :=
  (insert 0 ((A ×ˢ A).image fun p => δ p.1 p.2)).max' (insert_nonempty _ _)

variable [DecidableEq L] in
-- The diameter pairs of `A`: the unordered pairs of distinct leaves of `A` at distance `diam δ A`.
noncomputable def diamPairs (δ : L → L → ℝ) (A : Finset L) : Finset (Sym2 L) :=
  ((A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ δ p.1 p.2 = diam δ A).image fun p => s(p.1, p.2)

variable [DecidableEq L] in
-- The diameter set of `A`: the leaves of `A` that belong to a diameter pair.
noncomputable def diamSet (δ : L → L → ℝ) (A : Finset L) : Finset L :=
  A.filter fun a => ∃ x ∈ A, x ≠ a ∧ δ a x = diam δ A

variable [DecidableEq L] in
/-- **Reasonable removing spaces of a set of leaves.** Let $L$ be a set of leaves with distances
$\delta$, $A$ a finite set of leaves and $i \ge 0$. The diameter $\mathrm{diam}(A)$ is the largest
of $0$ and the distances $\delta(a, b)$ over $a, b \in A$, and the diameter set $D(A)$ is the set of
the leaves $a \in A$ with $\delta(a, x) = \mathrm{diam}(A)$ for some leaf $x \in A$ other than $a$.
The reasonable $i$-removing space $S_i(A)$ is the set of the sets $\{x_1, \dots, x_i\}$ of leaves of
$A$ such that $x_j \in D(A \setminus \{x_1, \dots, x_{j-1}\})$ for $j = 1, \dots, i$:
$S_0(A) = \{\emptyset\}$, and $S_{i+1}(A)$ is the set of the sets $\{x\} \cup Q$ with $x \in D(A)$
and $Q \in S_i(A \setminus \{x\})$.

Source: introduced here, for the $k$-removing space $S_k(t)$ of U. Mai and S. Mirarab, BMC Genomics
19 (Suppl 5) (2018), 272, Methods, "Notations and definitions", which is defined there for an
unrooted tree $t$ with branch lengths, as the set of the sets of $k$ leaves with an ordering that
gives a chain of reasonable removals, and with diameter pairs that may pair a leaf with itself; here
a diameter pair is two distinct leaves. -/
noncomputable def removingSpace (δ : L → L → ℝ) : ℕ → Finset L → Finset (Finset L)
  | 0, _ => {∅}
  | i + 1, A => (diamSet δ A).biUnion fun x => (removingSpace δ i (A.erase x)).image (insert x)

variable [DecidableEq L] in
-- `A` is singly paired: every set of at least two of its leaves has exactly one diameter pair.
def IsSinglyPaired (δ : L → L → ℝ) (A : Finset L) : Prop :=
  ∀ B ⊆ A, 2 ≤ #B → #(diamPairs δ B) = 1

variable [DecidableEq L] in
-- `R` is an optimal `k`-removing set of `A`: a set of `k` leaves of `A` whose removal leaves the
-- least diameter among all sets of `k` leaves of `A`.
def IsOptimalRemoval (δ : L → L → ℝ) (A : Finset L) (k : ℕ) (R : Finset L) : Prop :=
  R ⊆ A ∧ #R = k ∧ ∀ R' ⊆ A, #R' = k → diam δ (A \ R) ≤ diam δ (A \ R')

/-! ### Tree metrics -/

private theorem dist_self {δ : L → L → ℝ} (hδ : IsTreeMetric δ) (a : L) : δ a a = 0 := by
  obtain ⟨V, _, G, hG, w, ι, -, hd⟩ := hδ
  simpa using hd a a SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil

private theorem dist_comm {δ : L → L → ℝ} (hδ : IsTreeMetric δ) (a b : L) : δ a b = δ b a := by
  obtain ⟨V, _, G, hG, w, ι, -, hd⟩ := hδ
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path (ι a) (ι b)
  rw [hd a b p hp, hd b a p.reverse hp.reverse, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    List.sum_reverse]

private theorem dist_nonneg {δ : L → L → ℝ} (hδ : IsTreeMetric δ) (a b : L) : 0 ≤ δ a b := by
  obtain ⟨V, _, G, hG, w, ι, hw, hd⟩ := hδ
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path (ι a) (ι b)
  rw [hd a b p hp]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact (hw e (p.edges_subset_edgeSet he)).le

/-! ### The diameter -/

private theorem le_diam (δ : L → L → ℝ) {A : Finset L} {a b : L} (ha : a ∈ A) (hb : b ∈ A) :
    δ a b ≤ diam δ A :=
  le_max' _ (δ a b) (mem_insert_of_mem (mem_image.2 ⟨(a, b), mk_mem_product ha hb, rfl⟩))

private theorem diam_nonneg (δ : L → L → ℝ) (A : Finset L) : 0 ≤ diam δ A :=
  le_max' _ _ (mem_insert_self _ _)

private theorem diam_le (δ : L → L → ℝ) {A : Finset L} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ A, ∀ b ∈ A, δ a b ≤ c) : diam δ A ≤ c := by
  refine max'_le _ _ _ fun y hy => ?_
  rcases mem_insert.1 hy with rfl | hy
  · exact hc
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact h _ (mem_product.1 hp).1 _ (mem_product.1 hp).2

private theorem diam_mono (δ : L → L → ℝ) {A B : Finset L} (h : A ⊆ B) : diam δ A ≤ diam δ B :=
  diam_le δ (diam_nonneg δ B) fun _ ha _ hb => le_diam δ (h ha) (h hb)

variable [DecidableEq L]

omit [DecidableEq L] in
-- A set of at least two leaves has a diameter pair.
private theorem exists_diam {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L} (hA : 2 ≤ #A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ δ a b = diam δ A := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hA
  have hm := max'_mem (insert 0 ((A ×ˢ A).image fun p => δ p.1 p.2)) (insert_nonempty _ _)
  rcases mem_insert.1 hm with h0 | hm
  · refine ⟨a, ha, b, hb, hab, le_antisymm (le_diam δ ha hb) ?_⟩
    rw [diam, h0]
    exact dist_nonneg hδ a b
  · obtain ⟨⟨c, d⟩, hcd, he⟩ := mem_image.1 hm
    obtain ⟨hc, hd⟩ := mem_product.1 hcd
    by_cases hcd' : c = d
    · subst hcd'
      refine ⟨a, ha, b, hb, hab, le_antisymm (le_diam δ ha hb) ?_⟩
      rw [diam, ← he]
      simp only
      rw [dist_self hδ]
      exact dist_nonneg hδ a b
    · exact ⟨c, hc, d, hd, hcd', he⟩

private theorem mem_diamSet {δ : L → L → ℝ} {A : Finset L} {a : L} :
    a ∈ diamSet δ A ↔ a ∈ A ∧ ∃ x ∈ A, x ≠ a ∧ δ a x = diam δ A := by
  simp [diamSet]

private theorem mem_diamPairs {δ : L → L → ℝ} {A : Finset L} {a b : L} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (h : δ a b = diam δ A) : s(a, b) ∈ diamPairs δ A :=
  mem_image.2 ⟨(a, b), mem_filter.2 ⟨mk_mem_product ha hb, hab, h⟩, rfl⟩

/-! ### Persistence of the diameter leaves -/

-- Removing a leaf `a` of the diameter set keeps every other leaf `b` of the diameter set in the
-- diameter set (Lemma S1 of the source, through the four-point condition).
private theorem mem_diamSet_erase {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L} {a b : L}
    (hA : 3 ≤ #A) (ha : a ∈ diamSet δ A) (hb : b ∈ diamSet δ A) (hba : b ≠ a) :
    b ∈ diamSet δ (A.erase a) := by
  obtain ⟨haA, -⟩ := mem_diamSet.1 ha
  obtain ⟨hbA, y, hyA, hyb, hy⟩ := mem_diamSet.1 hb
  have hbA' : b ∈ A.erase a := mem_erase.2 ⟨hba, hbA⟩
  have hsub : A.erase a ⊆ A := erase_subset a A
  by_cases hya : y = a
  · rw [hya] at hy
    have h2 : 2 ≤ #(A.erase a) := by rw [card_erase_of_mem haA]; omega
    obtain ⟨c, hc, d, hd, hcd, hcdd⟩ := exists_diam hδ h2
    have hab : δ a b = diam δ A := by rw [dist_comm hδ]; exact hy
    by_cases hbc : b = c
    · subst hbc
      exact mem_diamSet.2 ⟨hbA', d, hd, hcd.symm, hcdd⟩
    by_cases hbd : b = d
    · subst hbd
      exact mem_diamSet.2 ⟨hbA', c, hc, hcd, by rw [dist_comm hδ]; exact hcdd⟩
    have hfp := hδ.fourPointCondition a b c d
    have hyc : δ a c ≤ diam δ A := le_diam δ haA (hsub hc)
    have hyd : δ a d ≤ diam δ A := le_diam δ haA (hsub hd)
    rcases le_max_iff.1 hfp with h | h
    · have hle : δ b d ≤ diam δ (A.erase a) := le_diam δ hbA' hd
      exact mem_diamSet.2 ⟨hbA', d, hd, Ne.symm hbd, le_antisymm hle (by linarith)⟩
    · have hle : δ b c ≤ diam δ (A.erase a) := le_diam δ hbA' hc
      exact mem_diamSet.2 ⟨hbA', c, hc, Ne.symm hbc, le_antisymm hle (by linarith)⟩
  · have hyA' : y ∈ A.erase a := mem_erase.2 ⟨hya, hyA⟩
    refine mem_diamSet.2 ⟨hbA', y, hyA', hyb, le_antisymm (le_diam δ hbA' hyA') ?_⟩
    rw [hy]
    exact diam_mono δ hsub

/-! ### Singly paired sets -/

private theorem IsSinglyPaired.mono {δ : L → L → ℝ} {A B : Finset L} (h : IsSinglyPaired δ A)
    (hBA : B ⊆ A) : IsSinglyPaired δ B :=
  fun C hC h2 => h C (hC.trans hBA) h2

-- Two diameter pairs of a singly paired set are the same unordered pair.
private theorem IsSinglyPaired.eq {δ : L → L → ℝ} {A : Finset L} (h : IsSinglyPaired δ A)
    {a b c d : L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (habd : δ a b = diam δ A) (hc : c ∈ A)
    (hd : d ∈ A) (hcd : c ≠ d) (hcdd : δ c d = diam δ A) : s(c, d) = s(a, b) := by
  have h2 : 2 ≤ #A := one_lt_card.2 ⟨a, ha, b, hb, hab⟩
  obtain ⟨z, hz⟩ := card_eq_one.1 (h A subset_rfl h2)
  have h1 := mem_diamPairs ha hb hab habd
  have h2 := mem_diamPairs hc hd hcd hcdd
  rw [hz, mem_singleton] at h1 h2
  rw [h1, h2]

-- The diameter set of a singly paired set of at least two leaves is its diameter pair.
private theorem IsSinglyPaired.exists_diamSet {δ : L → L → ℝ} (hδ : IsTreeMetric δ)
    {A : Finset L} (h : IsSinglyPaired δ A) (hA : 2 ≤ #A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ δ a b = diam δ A ∧ diamSet δ A = {a, b} := by
  obtain ⟨a, ha, b, hb, hab, habd⟩ := exists_diam hδ hA
  refine ⟨a, ha, b, hb, hab, habd, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxA, y, hyA, hyx, hxy⟩ := mem_diamSet.1 hx
    have := h.eq ha hb hab habd hxA hyA (Ne.symm hyx) hxy
    rcases Sym2.eq_iff.1 this with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · intro hx
    rcases mem_insert.1 hx with hx | hx
    · rw [hx]
      exact mem_diamSet.2 ⟨ha, b, hb, Ne.symm hab, habd⟩
    · rw [mem_singleton.1 hx]
      exact mem_diamSet.2 ⟨hb, a, ha, hab, by rw [dist_comm hδ]; exact habd⟩

-- In a singly paired set of at least three leaves, removing a leaf of the diameter pair lowers the
-- diameter.
private theorem IsSinglyPaired.diam_erase_lt {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L}
    (h : IsSinglyPaired δ A) (hA : 3 ≤ #A) {a b : L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (habd : δ a b = diam δ A) : diam δ (A.erase a) < diam δ A := by
  refine lt_of_le_of_ne (diam_mono δ (erase_subset a A)) fun heq => ?_
  have h2 : 2 ≤ #(A.erase a) := by rw [card_erase_of_mem ha]; omega
  obtain ⟨c, hc, d, hd, hcd, hcdd⟩ := exists_diam hδ h2
  have := h.eq ha hb hab habd (mem_of_mem_erase hc) (mem_of_mem_erase hd) hcd (hcdd.trans heq)
  rcases Sym2.eq_iff.1 this with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact (notMem_erase c A) hc
  · exact (notMem_erase d A) hd

/-! ### Removing spaces -/

private theorem mem_removingSpace_succ {δ : L → L → ℝ} {i : ℕ} {A R : Finset L} :
    R ∈ removingSpace δ (i + 1) A ↔
      ∃ x ∈ diamSet δ A, ∃ Q ∈ removingSpace δ i (A.erase x), insert x Q = R := by
  simp [removingSpace]

private theorem subset_of_mem_removingSpace {δ : L → L → ℝ} :
    ∀ {i : ℕ} {A R : Finset L}, R ∈ removingSpace δ i A → R ⊆ A ∧ #R = i
  | 0, A, R, h => by
    rw [removingSpace, mem_singleton] at h
    subst h
    simp
  | i + 1, A, R, h => by
    obtain ⟨x, hx, Q, hQ, rfl⟩ := mem_removingSpace_succ.1 h
    obtain ⟨hQA, hQc⟩ := subset_of_mem_removingSpace hQ
    have hxA := (mem_diamSet.1 hx).1
    have hxQ : x ∉ Q := fun h => (notMem_erase x A) (hQA h)
    refine ⟨insert_subset hxA (hQA.trans (erase_subset x A)), ?_⟩
    rw [card_insert_of_notMem hxQ, hQc]

-- A nonempty removing space of positive index leaves at least one leaf.
private theorem lt_card_of_mem_removingSpace {δ : L → L → ℝ} :
    ∀ {i : ℕ} {A R : Finset L}, R ∈ removingSpace δ (i + 1) A → i + 1 < #A
  | 0, A, R, h => by
    obtain ⟨x, hx, -, -, -⟩ := mem_removingSpace_succ.1 h
    obtain ⟨hxA, y, hyA, hyx, -⟩ := mem_diamSet.1 hx
    exact one_lt_card.2 ⟨x, hxA, y, hyA, Ne.symm hyx⟩
  | i + 1, A, R, h => by
    obtain ⟨x, hx, Q, hQ, -⟩ := mem_removingSpace_succ.1 h
    have := lt_card_of_mem_removingSpace hQ
    rw [card_erase_of_mem (mem_diamSet.1 hx).1] at this
    omega

-- A removing chain through a leaf `x` of the diameter set can remove `x` first.
private theorem erase_mem_removingSpace {δ : L → L → ℝ} (hδ : IsTreeMetric δ) (j : ℕ) :
    ∀ {B Q : Finset L} {x : L}, x ∈ diamSet δ B → Q ∈ removingSpace δ (j + 1) B →
      x ∈ Q → Q.erase x ∈ removingSpace δ j (B.erase x) := by
  induction j with
  | zero =>
    intro B Q x hx hQ hxQ
    obtain ⟨y, hy, Q', hQ', rfl⟩ := mem_removingSpace_succ.1 hQ
    rw [removingSpace, mem_singleton] at hQ'
    subst hQ'
    have hxy : x = y := by simpa using hxQ
    subst hxy
    simp [removingSpace]
  | succ j ih =>
    intro B Q x hx hQ hxQ
    obtain ⟨y, hy, Q', hQ', rfl⟩ := mem_removingSpace_succ.1 hQ
    by_cases hyx : y = x
    · rw [hyx] at hQ' ⊢
      have hxQ' : x ∉ Q' := fun h => (notMem_erase x B) ((subset_of_mem_removingSpace hQ').1 h)
      rw [erase_insert hxQ']
      exact hQ'
    · have hxQ' : x ∈ Q' := (mem_insert.1 hxQ).resolve_left (Ne.symm hyx)
      have hB := lt_card_of_mem_removingSpace hQ
      have hx' : x ∈ diamSet δ (B.erase y) := mem_diamSet_erase hδ (by omega) hy hx (Ne.symm hyx)
      have hy' : y ∈ diamSet δ (B.erase x) := mem_diamSet_erase hδ (by omega) hx hy hyx
      have h := ih hx' hQ' hxQ'
      rw [erase_insert_of_ne hyx]
      refine mem_removingSpace_succ.2 ⟨y, hy', Q'.erase x, ?_, rfl⟩
      rwa [erase_right_comm]

-- Removing a leaf `x` of an optimal removing set leaves an optimal removing set of `A.erase x`.
private theorem IsOptimalRemoval.erase {δ : L → L → ℝ} {A R : Finset L} {k : ℕ} {x : L}
    (hR : IsOptimalRemoval δ A (k + 1) R) (hxR : x ∈ R) :
    IsOptimalRemoval δ (A.erase x) k (R.erase x) ∧ A \ R = A.erase x \ R.erase x := by
  have hxA := hR.1 hxR
  have e1 : A \ R = A.erase x \ R.erase x := by
    ext y
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨hy, hyR⟩
      exact ⟨⟨fun h => hyR (h ▸ hxR), hy⟩, fun h => hyR h.2⟩
    · rintro ⟨⟨hyx, hy⟩, hyR⟩
      exact ⟨hy, fun h => hyR ⟨hyx, h⟩⟩
  refine ⟨⟨erase_subset_erase x hR.1, by rw [card_erase_of_mem hxR, hR.2.1]; rfl,
    fun R' hR' hc => ?_⟩, e1⟩
  have hxR' : x ∉ R' := fun h => notMem_erase x A (hR' h)
  have h := hR.2.2 (insert x R') (insert_subset hxA (hR'.trans (erase_subset x A)))
    (by rw [card_insert_of_notMem hxR', hc])
  have e2 : A \ insert x R' = A.erase x \ R' := by
    ext y
    simp only [mem_sdiff, mem_erase, mem_insert, not_or]
    tauto
  rwa [e1, e2] at h

/-! ### Main results -/

/-- **Removing a diameter leaf keeps the other diameter leaves on the diameter.** Let $L$ be a set
of leaves and $\delta$ the leaf distances of a tree: for a finite tree with positive edge lengths
and a placement of the leaves on its vertices, $\delta(a, b)$ is the length of the path between the
vertices of $a$ and $b$. For a finite set $A$ of leaves, the diameter $\mathrm{diam}(A)$ is the
largest $\delta(a, b)$ over $a, b \in A$, and $0$ if $A$ is empty; a diameter pair of $A$ is a pair
of distinct leaves of $A$ at distance $\mathrm{diam}(A)$, and the diameter set $D(A)$ is the set of
the leaves of $A$ in a diameter pair. If $A$ has at least three leaves and $a \in D(A)$, then
$D(A) \setminus \{a\} \subseteq D(A \setminus \{a\})$.

Source: U. Mai and S. Mirarab, BMC Genomics 19 (Suppl 5) (2018), 272, Methods, Proposition 1, stated
there for every tree, with diameter pairs that may pair a leaf with itself; the proof, through the
four-point condition, is derived here. -/
theorem diamSet_erase_subset {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L} {a : L}
    (hA : 3 ≤ #A) (ha : a ∈ diamSet δ A) : (diamSet δ A).erase a ⊆ diamSet δ (A.erase a) :=
  fun _ hb => mem_diamSet_erase hδ hA ha (mem_of_mem_erase hb) (ne_of_mem_erase hb)

/-- **On a singly paired tree, every optimal removing set is reasonable.** Let $L$ be a set of
leaves and $\delta$ the leaf distances of a tree: for a finite tree with positive edge lengths and a
placement of the leaves on its vertices, $\delta(a, b)$ is the length of the path between the
vertices of $a$ and $b$. For a finite set $A$ of leaves, the diameter $\mathrm{diam}(A)$ is the
largest $\delta(a, b)$ over $a, b \in A$, and $0$ if $A$ is empty; a diameter pair of $A$ is a pair
of distinct leaves of $A$ at distance $\mathrm{diam}(A)$, and the diameter set $D(A)$ is the set of
the leaves of $A$ in a diameter pair. For $i \ge 0$, the reasonable $i$-removing space $S_i(A)$ is
the set of the sets $\{x_1, \dots, x_i\}$ of $i$ leaves of $A$ with
$x_j \in D(A \setminus \{x_1, \dots, x_{j-1}\})$ for every $j$, and an optimal $k$-removing set of
$A$ is a set of $k$ leaves of $A$ whose removal leaves the least diameter among all sets of $k$
leaves of $A$. The set $A$ is singly paired if every subset of $A$ with at least two leaves has
exactly one diameter pair. If $A$ is singly paired and $k$ is less than the number of leaves of $A$,
every optimal $k$-removing set of $A$ lies in $S_k(A)$.

Source: U. Mai and S. Mirarab, BMC Genomics 19 (Suppl 5) (2018), 272, Methods, Theorem 1, stated
there for every $k > 0$, with diameter pairs that may pair a leaf with itself; the statement for
$k = 0$ and the proof are derived here. -/
theorem mem_removingSpace_of_isOptimalRemoval {δ : L → L → ℝ} (hδ : IsTreeMetric δ) (k : ℕ) :
    ∀ {A R : Finset L}, IsSinglyPaired δ A → k < #A → IsOptimalRemoval δ A k R →
      R ∈ removingSpace δ k A := by
  induction k with
  | zero =>
    intro A R _ _ hR
    rw [card_eq_zero.1 hR.2.1]
    exact mem_singleton_self _
  | succ k ih =>
    intro A R hs hk hR
    obtain ⟨a, ha, b, hb, hab, habd, hD⟩ := hs.exists_diamSet hδ (by omega)
    have key : a ∈ R ∨ b ∈ R := by
      by_contra hcon
      obtain ⟨haR, hbR⟩ := not_or.1 hcon
      have h1 : diam δ A ≤ diam δ (A \ R) :=
        habd ▸ le_diam δ (mem_sdiff.2 ⟨ha, haR⟩) (mem_sdiff.2 ⟨hb, hbR⟩)
      rcases (by omega : #A = 2 ∨ 3 ≤ #A) with h2 | h3
      · have hAab : A = {a, b} := by
          refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.2 hb)) ?_).symm
          rw [h2, card_pair hab]
        have hRe : R = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => ?_
          have hxA := hR.1 hx
          rw [hAab, mem_insert, mem_singleton] at hxA
          rcases hxA with rfl | rfl
          · exact haR hx
          · exact hbR hx
        have := hR.2.1
        rw [hRe, card_empty] at this
        omega
      · obtain ⟨R'', haR'', hR''A, hR''c⟩ := exists_subsuperset_card_eq
          (singleton_subset_iff.2 ha) (by rw [card_singleton]; omega) (by omega : k + 1 ≤ #A)
        have h2 : diam δ (A \ R'') ≤ diam δ (A.erase a) := by
          refine diam_mono δ fun x hx => ?_
          obtain ⟨hxA, hxR⟩ := mem_sdiff.1 hx
          exact mem_erase.2 ⟨fun h => hxR (h ▸ singleton_subset_iff.1 haR''), hxA⟩
        have h3 := hs.diam_erase_lt hδ h3 ha hb hab habd
        have h4 := hR.2.2 R'' hR''A hR''c
        linarith
    obtain ⟨x, hxD, hxR⟩ : ∃ x ∈ diamSet δ A, x ∈ R := by
      rcases key with h | h
      · exact ⟨a, by rw [hD]; exact mem_insert_self a _, h⟩
      · exact ⟨b, by rw [hD]; exact mem_insert_of_mem (mem_singleton_self b), h⟩
    have hxA := (mem_diamSet.1 hxD).1
    have hopt := (hR.erase hxR).1
    have ih' := ih (hs.mono (erase_subset x A)) (by rw [card_erase_of_mem hxA]; omega) hopt
    exact mem_removingSpace_succ.2 ⟨x, hxD, R.erase x, ih', insert_erase hxR⟩

-- `insert x` is injective on the sets that do not contain `x`.
private theorem injOn_insert {x : L} {𝒮 : Finset (Finset L)} (h : ∀ Q ∈ 𝒮, x ∉ Q) :
    Set.InjOn (insert x) (𝒮 : Set (Finset L)) := by
  intro Q₁ h₁ Q₂ h₂ he
  have := congrArg (fun Z : Finset L => Z.erase x) he
  simpa [erase_insert (h Q₁ h₁), erase_insert (h Q₂ h₂)] using this

private theorem card_removingSpace_eq {δ : L → L → ℝ} (hδ : IsTreeMetric δ) (k : ℕ) :
    ∀ {A : Finset L}, IsSinglyPaired δ A → k < #A → #(removingSpace δ k A) = k + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hs hk
    rcases k with _ | _ | k
    · simp [removingSpace]
    · obtain ⟨a, ha, b, hb, hab, habd, hD⟩ := hs.exists_diamSet hδ (by omega)
      rw [removingSpace, hD, biUnion_insert, singleton_biUnion]
      simp only [removingSpace, image_singleton, insert_empty_eq]
      rw [card_union_of_disjoint (disjoint_singleton.2 (by simpa using hab))]
      simp
    · obtain ⟨a, ha, b, hb, hab, habd, hD⟩ := hs.exists_diamSet hδ (by omega)
      have h3 : 3 ≤ #A := by omega
      have haD : a ∈ diamSet δ A := by rw [hD]; exact mem_insert_self a _
      have hbD : b ∈ diamSet δ A := by rw [hD]; exact mem_insert_of_mem (mem_singleton_self b)
      have hbD' : b ∈ diamSet δ (A.erase a) := mem_diamSet_erase hδ h3 haD hbD (Ne.symm hab)
      have haD' : a ∈ diamSet δ (A.erase b) := mem_diamSet_erase hδ h3 hbD haD hab
      set X := (removingSpace δ (k + 1) (A.erase a)).image (insert a) with hX
      set Y := (removingSpace δ (k + 1) (A.erase b)).image (insert b) with hY
      set W := ((removingSpace δ k ((A.erase a).erase b)).image (insert b)).image (insert a) with hW
      have hsplit : removingSpace δ (k + 2) A = X ∪ Y := by
        rw [removingSpace, hD, biUnion_insert, singleton_biUnion]
      have hnot : ∀ {B : Finset L} {i : ℕ} {x : L}, ∀ Q ∈ removingSpace δ i (B.erase x), x ∉ Q :=
        fun Q hQ h => notMem_erase _ _ ((subset_of_mem_removingSpace hQ).1 h)
      have hcX : #X = k + 2 := by
        rw [hX, card_image_of_injOn (injOn_insert fun Q hQ => hnot Q hQ)]
        exact ih (k + 1) (by omega) (hs.mono (erase_subset a A))
          (by rw [card_erase_of_mem ha]; omega)
      have hcY : #Y = k + 2 := by
        rw [hY, card_image_of_injOn (injOn_insert fun Q hQ => hnot Q hQ)]
        exact ih (k + 1) (by omega) (hs.mono (erase_subset b A))
          (by rw [card_erase_of_mem hb]; omega)
      have hinter : X ∩ Y = W := by
        ext Z
        simp only [hX, hY, hW, mem_inter, mem_image]
        constructor
        · rintro ⟨⟨Q, hQ, rfl⟩, ⟨P, hP, hPZ⟩⟩
          have hbQ : b ∈ Q := by
            have : b ∈ insert a Q := hPZ ▸ mem_insert_self b P
            exact (mem_insert.1 this).resolve_left (Ne.symm hab)
          refine ⟨insert b (Q.erase b), ⟨Q.erase b, erase_mem_removingSpace hδ k hbD' hQ hbQ,
            rfl⟩, ?_⟩
          rw [insert_erase hbQ]
        · rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩
          refine ⟨⟨insert b R, mem_removingSpace_succ.2 ⟨b, hbD', R, hR, rfl⟩, rfl⟩,
            ⟨insert a R, mem_removingSpace_succ.2 ⟨a, haD', R, ?_, rfl⟩, insert_comm b a R⟩⟩
          rwa [erase_right_comm]
      have hcW : #W = k + 1 := by
        have hRab : ∀ R ∈ removingSpace δ k ((A.erase a).erase b), a ∉ R ∧ b ∉ R := by
          intro R hR
          have hsub := (subset_of_mem_removingSpace hR).1
          exact ⟨fun h => notMem_erase a A (erase_subset b _ (hsub h)), fun h => notMem_erase b _
            (hsub h)⟩
        rw [hW, card_image_of_injOn, card_image_of_injOn (injOn_insert fun R hR => (hRab R hR).2)]
        · exact ih k (by omega) (hs.mono ((erase_subset b _).trans (erase_subset a A)))
            (by rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha]; omega)
        · refine injOn_insert fun Z hZ => ?_
          obtain ⟨R, hR, rfl⟩ := mem_image.1 hZ
          rw [mem_insert, not_or]
          exact ⟨hab, (hRab R hR).1⟩
      have hu := card_union_add_card_inter X Y
      rw [hsplit]
      rw [hinter, hcX, hcY, hcW] at hu
      omega

/-- **Linear width of the reasonable removing spaces of a singly paired tree.** Let $L$ be a set of
leaves and $\delta$ the leaf distances of a tree: for a finite tree with positive edge lengths and a
placement of the leaves on its vertices, $\delta(a, b)$ is the length of the path between the
vertices of $a$ and $b$. For a finite set $A$ of leaves, the diameter $\mathrm{diam}(A)$ is the
largest $\delta(a, b)$ over $a, b \in A$, and $0$ if $A$ is empty; a diameter pair of $A$ is a pair
of distinct leaves of $A$ at distance $\mathrm{diam}(A)$, and the diameter set $D(A)$ is the set of
the leaves of $A$ in a diameter pair. For $i \ge 0$, the reasonable $i$-removing space $S_i(A)$ is
the set of the sets $\{x_1, \dots, x_i\}$ of $i$ leaves of $A$ with
$x_j \in D(A \setminus \{x_1, \dots, x_{j-1}\})$ for every $j$, and an optimal $k$-removing set of
$A$ is a set of $k$ leaves of $A$ whose removal leaves the least diameter among all sets of $k$
leaves of $A$. The set $A$ is singly paired if every subset of $A$ with at least two leaves has
exactly one diameter pair. If $A$ is singly paired and $k$ is less than the number of leaves of $A$,
then $S_k(A)$ has $k + 1$ sets, and the spaces $S_0(A), \dots, S_k(A)$ have $(k + 1)(k + 2)/2$ sets
in all.

Source: U. Mai and S. Mirarab, BMC Genomics 19 (Suppl 5) (2018), 272, Methods, Theorem 2 (states
that the $k$-removing space of a singly paired tree has $k + 1$ sets, with diameter pairs that may
pair a leaf with itself) and Corollary 1 (bounds the size of the spaces up to level $k$ by
$O(k^2)$); here $k$ is less than the number of leaves of $A$, and the total $(k + 1)(k + 2)/2$ and
the proof are derived here. -/
theorem card_removingSpace {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L}
    (hs : IsSinglyPaired δ A) {k : ℕ} (hk : k < #A) :
    #(removingSpace δ k A) = k + 1 ∧
      2 * ∑ i ∈ range (k + 1), #(removingSpace δ i A) = (k + 1) * (k + 2) := by
  refine ⟨card_removingSpace_eq hδ k hs hk, ?_⟩
  have h : ∀ i ∈ range (k + 1), #(removingSpace δ i A) = i + 1 := fun i hi =>
    card_removingSpace_eq hδ i hs (by rw [mem_range] at hi; omega)
  rw [sum_congr rfl h]
  clear h hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-! ### Ties -/

-- Some set of `k` leaves of `A` is an optimal `k`-removing set.
private theorem exists_isOptimalRemoval (δ : L → L → ℝ) {A : Finset L} {k : ℕ} (hk : k ≤ #A) :
    ∃ R, IsOptimalRemoval δ A k R := by
  obtain ⟨R, hR, hmin⟩ := (powersetCard k A).exists_min_image (fun R => diam δ (A \ R))
    (powersetCard_nonempty.2 hk)
  exact ⟨R, (mem_powersetCard.1 hR).1, (mem_powersetCard.1 hR).2,
    fun R' hR' hc => hmin R' (mem_powersetCard.2 ⟨hR', hc⟩)⟩

-- The step of the argument on ties: a diameter pair `a`, `b` of `A` and reasonable optimal
-- removing sets of `A.erase a` and `A.erase b` give a reasonable optimal removing set of `A` that
-- contains `a` or `b`.
private theorem exists_pair_step {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L} {k : ℕ}
    (hk : k + 1 < #A) {a b : L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (habd : δ a b = diam δ A)
    (iha : ∃ R ∈ removingSpace δ k (A.erase a), IsOptimalRemoval δ (A.erase a) k R)
    (ihb : ∃ R ∈ removingSpace δ k (A.erase b), IsOptimalRemoval δ (A.erase b) k R) :
    ∃ R ∈ removingSpace δ (k + 1) A, (a ∈ R ∨ b ∈ R) ∧ IsOptimalRemoval δ A (k + 1) R := by
  have haD : a ∈ diamSet δ A := mem_diamSet.2 ⟨ha, b, hb, Ne.symm hab, habd⟩
  have hbD : b ∈ diamSet δ A :=
    mem_diamSet.2 ⟨hb, a, ha, hab, by rw [dist_comm hδ]; exact habd⟩
  obtain ⟨R₀, hR₀⟩ := exists_isOptimalRemoval δ (le_of_lt hk)
  -- `insert x R` for a reasonable optimal removing set `R` of `A.erase x` is reasonable and of
  -- the right size
  have hins : ∀ x ∈ diamSet δ A, ∀ R ∈ removingSpace δ k (A.erase x),
      insert x R ∈ removingSpace δ (k + 1) A ∧ insert x R ⊆ A ∧ #(insert x R) = k + 1 ∧
        A \ insert x R = A.erase x \ R := by
    intro x hx R hR
    have hxA := (mem_diamSet.1 hx).1
    obtain ⟨hRA, hRc⟩ := subset_of_mem_removingSpace hR
    have hxR : x ∉ R := fun h => notMem_erase x A (hRA h)
    refine ⟨mem_removingSpace_succ.2 ⟨x, hx, R, hR, rfl⟩,
      insert_subset hxA (hRA.trans (erase_subset x A)), by rw [card_insert_of_notMem hxR, hRc],
      ?_⟩
    ext y
    simp only [mem_sdiff, mem_erase, mem_insert, not_or]
    tauto
  by_cases hcase : a ∈ R₀ ∨ b ∈ R₀
  · obtain ⟨x, hxD, hxR₀, hxab⟩ : ∃ x ∈ diamSet δ A, x ∈ R₀ ∧ (x = a ∨ x = b) := by
      rcases hcase with h | h
      · exact ⟨a, haD, h, Or.inl rfl⟩
      · exact ⟨b, hbD, h, Or.inr rfl⟩
    obtain ⟨R, hR, hRopt⟩ : ∃ R ∈ removingSpace δ k (A.erase x),
        IsOptimalRemoval δ (A.erase x) k R := by
      rcases hxab with rfl | rfl
      · exact iha
      · exact ihb
    obtain ⟨hopt₀, he₀⟩ := hR₀.erase hxR₀
    obtain ⟨hmem, hsub, hcard, hdiff⟩ := hins x hxD R hR
    refine ⟨insert x R, hmem, ?_, hsub, hcard, fun R' hR' hc => ?_⟩
    · rcases hxab with rfl | rfl
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr (mem_insert_self _ _)
    · rw [hdiff]
      calc diam δ (A.erase x \ R) ≤ diam δ (A.erase x \ R₀.erase x) :=
            hRopt.2.2 _ hopt₀.1 hopt₀.2.1
        _ = diam δ (A \ R₀) := by rw [he₀]
        _ ≤ diam δ (A \ R') := hR₀.2.2 R' hR' hc
  · obtain ⟨haR₀, hbR₀⟩ := not_or.1 hcase
    have h1 : diam δ A ≤ diam δ (A \ R₀) :=
      habd ▸ le_diam δ (mem_sdiff.2 ⟨ha, haR₀⟩) (mem_sdiff.2 ⟨hb, hbR₀⟩)
    obtain ⟨R, hR, -⟩ := iha
    obtain ⟨hmem, hsub, hcard, hdiff⟩ := hins a haD R hR
    refine ⟨insert a R, hmem, Or.inl (mem_insert_self _ _), hsub, hcard, fun R' hR' hc => ?_⟩
    calc diam δ (A \ insert a R) ≤ diam δ A := diam_mono δ sdiff_subset
      _ ≤ diam δ (A \ R₀) := h1
      _ ≤ diam δ (A \ R') := hR₀.2.2 R' hR' hc

-- Every removing space of index below the number of leaves holds an optimal removing set.
private theorem exists_mem_removingSpace_isOptimalRemoval {δ : L → L → ℝ} (hδ : IsTreeMetric δ)
    (k : ℕ) : ∀ {A : Finset L}, k < #A →
      ∃ R ∈ removingSpace δ k A, IsOptimalRemoval δ A k R := by
  induction k with
  | zero =>
    intro A _
    refine ⟨∅, mem_singleton_self _, empty_subset A, card_empty, fun R' _ hc => ?_⟩
    rw [card_eq_zero.1 hc]
  | succ k ih =>
    intro A hk
    obtain ⟨a, ha, b, hb, hab, habd⟩ := exists_diam hδ (by omega : 2 ≤ #A)
    obtain ⟨R, hR, -, hopt⟩ := exists_pair_step hδ hk ha hb hab habd
      (ih (by rw [card_erase_of_mem ha]; omega)) (ih (by rw [card_erase_of_mem hb]; omega))
    exact ⟨R, hR, hopt⟩

/-- **Breaking ties between diameter pairs keeps an optimal reasonable removing set.** Let $L$ be a
set of leaves and $\delta$ the leaf distances of a tree: for a finite tree with positive edge
lengths and a placement of the leaves on its vertices, $\delta(a, b)$ is the length of the path
between the vertices of $a$ and $b$. For a finite set $A$ of leaves, the diameter $\mathrm{diam}(A)$
is the largest $\delta(a, b)$ over $a, b \in A$, and $0$ if $A$ is empty; a diameter pair of $A$ is
a pair of distinct leaves of $A$ at distance $\mathrm{diam}(A)$, and the diameter set $D(A)$ is the
set of the leaves of $A$ in a diameter pair. For $i \ge 0$, the reasonable $i$-removing space
$S_i(A)$ is the set of the sets $\{x_1, \dots, x_i\}$ of $i$ leaves of $A$ with
$x_j \in D(A \setminus \{x_1, \dots, x_{j-1}\})$ for every $j$, and an optimal $k$-removing set of
$A$ is a set of $k$ leaves of $A$ whose removal leaves the least diameter among all sets of $k$
leaves of $A$. If $(a, b)$ is a diameter pair of $A$ and $k \ge 1$ is less than the number of leaves
of $A$, some optimal $k$-removing set of $A$ lies in $S_k(A)$ and contains $a$ or $b$.

Source: U. Mai and S. Mirarab, BMC Genomics 19 (Suppl 5) (2018), 272, Methods, Theorem 3 (states
it for any $k$, for the sets of $S_k(A)$ that contain $a$ or $b$, with diameter pairs that may pair
a leaf with itself); here $k$ is at least $1$ and less than the number of leaves of $A$, and the
proof is derived here. -/
theorem exists_mem_removingSpace_of_diam {δ : L → L → ℝ} (hδ : IsTreeMetric δ) {A : Finset L}
    {k : ℕ} (hk₁ : 1 ≤ k) (hk : k < #A) {a b : L} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (habd : δ a b = diam δ A) :
    ∃ R ∈ removingSpace δ k A, (a ∈ R ∨ b ∈ R) ∧ IsOptimalRemoval δ A k R := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact exists_pair_step hδ hk ha hb hab habd
    (exists_mem_removingSpace_isOptimalRemoval hδ k (by rw [card_erase_of_mem ha]; omega))
    (exists_mem_removingSpace_isOptimalRemoval hδ k (by rw [card_erase_of_mem hb]; omega))

end Domains.Biology.Phylogenetics.TreeShrink
