/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PhylogeneticShapley
public import MathlibExt.Combinatorics.Digraph.Caterpillar
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fair Proportion rankings under extinctions

The Fair Proportion index of a taxon $x$ of a rooted tree $T$ with edge lengths $\lambda$ is
$FP_T(x) = \sum_e \lambda_e / D_e$, summed over the edges $e$ on the path from the root to the
leaf of $x$, where $D_e$ is the number of taxa below $e$ (`fairProportion`). When the taxa of a
set $X'$ die out, the survivors $\tilde X = X \setminus X'$ are ranked again by the index of the
smaller tree. This module proves three results of Fischer, Francis and Wicke on strict rankings
that such extinctions reverse.

## Main results

- `mem_or_mem_of_rank_reversed`: if $FP_T$ is injective and the extinction of $X'$ reverses the
  ranking of the survivors, then $X'$ contains a taxon of every cherry.
- `exists_caterpillar_rank_reversed`: for every $n \ge 2$, the caterpillar with $n$ leaves has
  positive edge lengths for which $FP_T$ is injective and the extinction of the taxon with the
  smallest index reverses the ranking of the other taxa.
- `exists_fairProportion_eq`: on a rooted tree whose root is not a leaf, every vector of
  positive numbers is the vector of Fair Proportion indices for some positive edge lengths.

## Notes

Trees are digraphs with edges directed away from the root (`Digraph.IsRootedTree`), whose leaves
are labelled bijectively by the taxa, as in `shapleyValue_eq_fairProportion`. The index after
the extinction of $X'$ is `fairProportion` with only the survivors labelled: an edge $e$ on the
path to $x \in \tilde X$ contributes $\lambda_e / \tilde D_e$, where $\tilde D_e$ is the number
of survivors below $e$. In the source the index after the extinction is the Fair Proportion
index of the induced subtree $T_{\tilde X}$, obtained by suppressing vertices with one child,
adding up the lengths of merged edges, and deleting the edges above the lowest common ancestor
of $\tilde X$. Each edge of $T_{\tilde X}$ is a path of edges of $T$ with the same survivors
below them, so the index used here exceeds the index of $T_{\tilde X}$ at every survivor by the
same number, the length of the path from the root to that ancestor divided by $|\tilde X|$, and
the two indices rank $\tilde X$ in the same order.

The cherry result is proved for every rooted tree, every real edge length and every number of
taxa: the two taxa of a cherry that survives differ in both indices by the difference of their
pendant edge lengths. The source states it for rooted binary phylogenetic trees with at least
three leaves and strictly positive edge lengths.

The realizability result assumes that the root is not a leaf: the one-vertex tree has no edge,
so its index is $0$. For a rooted binary phylogenetic tree this means at least two leaves. The
proof gives every internal edge the same small length $\varepsilon$ and each pendant edge the
rest of the target value.

On the caterpillar, the edge into the spine vertex $w$ gets length $(n - w)(n - w - 1)$, and each
pendant edge the length that makes $FP_T = 3n^2 - v/2$ at the leaf vertex $v$. After the
extinction of the taxon at the leaf $2n - 2$, the index at the leaf vertex $v$ is
$3n^2 - v/2 + (v - n + 1)$. The source derives its caterpillar result from its Theorem 2.

Not stated here: Theorem 2 of the source, that for every rooted binary phylogenetic tree with
$n \ge 2$ leaves and every choice of one leaf from each cherry there are strictly positive edge
lengths for which the extinction of the chosen leaves reverses a strict ranking, the leaf with
the highest index surviving and the leaf with the lowest index dying out.

## References

- M. Fischer, A. Francis and K. Wicke, "Phylogenetic diversity rankings in the face of
  extinctions: the robustness of the Fair Proportion index", Systematic Biology 72(3) (2023),
  606–615, doi:10.1093/sysbio/syac030 (not read); numbering of arXiv:2107.00748v1 (the version
  read): the index (eq. (1), p. 3), induced subtrees (p. 3), reversible rankings (p. 4),
  Theorem 1 (p. 5), Theorem 2 and Corollary 1 (p. 6), Lemma 7 (p. 30).
- K. Wicke, A. Mooers and M. Steel, "Formal links between feature diversity and phylogenetic
  diversity", Systematic Biology 70(3) (2021), 480–490, doi:10.1093/sysbio/syaa062 (not read).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FairProportionExtinction

open WantedExt.Biology.PhylogeneticShapleyWanted
open Relation

variable {V X Y : Type*}

/-- A walk from a vertex without children stays at that vertex. -/
private theorem reflTransGen_iff_of_sink {G : Digraph V} {v w : V}
    (hv : ∀ z, ¬ G.Adj v z) : ReflTransGen G.Adj v w ↔ w = v := by
  refine ⟨fun h => ?_, fun h => h ▸ ReflTransGen.refl⟩
  rcases h.cases_head with h | ⟨z, hz, _⟩
  · exact h.symm
  · exact absurd hz (hv z)

private theorem mem_descendantTaxa [Fintype Y] {G : Digraph V} {lab : Y → V} {w : V}
    {a : Y} : a ∈ descendantTaxa G lab w ↔ ReflTransGen G.Adj w (lab a) := by
  classical
  unfold descendantTaxa
  simp

/-- For an injective labelling, a taxon whose vertex has no children is its only descendant
taxon. -/
private theorem descendantTaxa_sink [Fintype Y] {G : Digraph V}
    {lab : Y → V} (hlab : Function.Injective lab) {a : Y} (ha : ∀ z, ¬ G.Adj (lab a) z) :
    descendantTaxa G lab (lab a) = {a} := by
  ext c
  rw [mem_descendantTaxa, reflTransGen_iff_of_sink ha, hlab.eq_iff, Finset.mem_singleton]

/-- Counting descendant taxa through an injective labelling onto the vertex set `R`. -/
private theorem card_descendantTaxa [Fintype Y] {G : Digraph V}
    {lab : Y → V} (hlab : Function.Injective lab) (R : Finset V)
    (hR : ∀ v, v ∈ R ↔ ∃ y, lab y = v) (w : V) [DecidablePred (ReflTransGen G.Adj w)] :
    (descendantTaxa G lab w).card = (R.filter (ReflTransGen G.Adj w)).card := by
  refine Finset.card_bij (fun y _ => lab y) ?_ ?_ ?_
  · intro y hy
    rw [mem_descendantTaxa] at hy
    rw [Finset.mem_filter]
    exact ⟨(hR _).2 ⟨y, rfl⟩, hy⟩
  · intro y _ z _ h
    exact hlab h
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨y, rfl⟩ := (hR v).1 hv.1
    exact ⟨y, mem_descendantTaxa.2 hv.2, rfl⟩

open Classical in
/-- When the root has no parent and every other vertex has exactly one, and the length of an
edge $(u, w)$ is $L(w)$, the Fair Proportion index of a taxon is the sum of $L(w) / D_w$ over
the vertices $w$ other than the root from which its leaf is reachable, where $D_w$ is the
number of taxa below $w$. -/
private theorem fairProportion_eq_sum_child [Fintype V] [Fintype Y] {G : Digraph V}
    {root : V} (hroot : ∀ u, ¬ G.Adj u root) (hpar : ∀ w, w ≠ root → ∃! u, G.Adj u w)
    (lab : Y → V) (L : V → ℝ) (a : Y) :
    fairProportion G lab (fun _ w => L w) a =
      ∑ w : V, if w ≠ root ∧ ReflTransGen G.Adj w (lab a) then
        L w / ((descendantTaxa G lab w).card : ℝ) else 0 := by
  unfold fairProportion
  rw [Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w = root
  · subst hw
    simp [hroot]
  · obtain ⟨p, hp, hpu⟩ := hpar w hw
    rw [Finset.sum_eq_single p]
    · simp [hp, hw, mem_descendantTaxa]
    · intro u _ hu
      have : ¬ G.Adj u w := fun h => hu (hpu u h)
      simp [this]
    · simp

/-- For an injective labelling and two taxa whose vertices have no children and the same only
parent $p$, the difference of their Fair Proportion indices is the difference of the lengths
of the edges from $p$ to them. -/
private theorem fairProportion_sub_of_cherry [Fintype V] [Fintype Y] {G : Digraph V}
    {lab : Y → V} (hlab : Function.Injective lab) (length : V → V → ℝ) {p : V} {a b : Y}
    (hab : a ≠ b) (ha : ∀ z, ¬ G.Adj (lab a) z) (hb : ∀ z, ¬ G.Adj (lab b) z)
    (hpa : ∀ u, G.Adj u (lab a) ↔ u = p) (hpb : ∀ u, G.Adj u (lab b) ↔ u = p) :
    fairProportion G lab length a - fairProportion G lab length b =
      length p (lab a) - length p (lab b) := by
  classical
  have hne : lab a ≠ lab b := hlab.ne hab
  have hda := descendantTaxa_sink hlab ha
  have hdb := descendantTaxa_sink hlab hb
  have hreach : ∀ c, (∀ u, G.Adj u (lab c) ↔ u = p) → ∀ w, w ≠ lab c →
      (ReflTransGen G.Adj w (lab c) ↔ ReflTransGen G.Adj w p) := by
    intro c hc w hw
    constructor
    · intro h
      rcases h.cases_tail with h | ⟨z, hz, hzc⟩
      · exact absurd h.symm hw
      · rwa [(hc z).1 hzc] at hz
    · intro h
      exact h.tail ((hc p).2 rfl)
  unfold fairProportion
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  have key : ∀ e : V × V,
      ((if G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G lab e.2 then
          length e.1 e.2 / ((descendantTaxa G lab e.2).card : ℝ) else 0) -
        (if G.Adj e.1 e.2 ∧ b ∈ descendantTaxa G lab e.2 then
          length e.1 e.2 / ((descendantTaxa G lab e.2).card : ℝ) else 0)) =
      (if e = (p, lab a) then length p (lab a) else 0) -
        (if e = (p, lab b) then length p (lab b) else 0) := by
    rintro ⟨u, w⟩
    by_cases hwa : w = lab a
    · subst hwa
      have hbn : b ∉ descendantTaxa G lab (lab a) := by
        rw [hda, Finset.mem_singleton]
        exact hab.symm
      by_cases hup : u = p
      · subst hup
        simp [hda, hpa, hne, Ne.symm hab]
      · simp [hbn, hpa, hup]
    · by_cases hwb : w = lab b
      · subst hwb
        have han : a ∉ descendantTaxa G lab (lab b) := by
          rw [hdb, Finset.mem_singleton]
          exact hab
        by_cases hup : u = p
        · subst hup
          simp [hdb, hpb, hne.symm, hab]
        · simp [han, hpb, hup]
      · have hiff : a ∈ descendantTaxa G lab w ↔ b ∈ descendantTaxa G lab w := by
          rw [mem_descendantTaxa, mem_descendantTaxa, hreach a hpa w hwa, hreach b hpb w hwb]
        simp [hiff, hwa, hwb]
  rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

/-- **Rank-reversing extinctions take a taxon from every cherry.** Let $T$ be a finite rooted
tree with root $\rho$, given as a digraph with edges directed away from the root: $\rho$ has no
parent, every other vertex has exactly one parent, and every vertex is reachable from $\rho$.
Its leaves (the vertices without children) are labelled bijectively by a finite set $X$, and
every edge $e$ has a real length $\lambda_e$. For $x \in X$ let $FP_T(x) = \sum_e \lambda_e /
D_e$, summed over the edges $e = (u, w)$ such that the leaf of $x$ is $w$ or a descendant of
$w$, where $D_e$ is the number of taxa whose leaves are $w$ or descendants of $w$. Let $X'
\subseteq X$, let $\tilde X = X \setminus X'$, and for $x \in \tilde X$ let $FP_{\tilde T}(x)$
be the same sum with $D_e$ replaced by the number of taxa of $\tilde X$ whose leaves are $w$ or
descendants of $w$. Suppose that $FP_T$ is injective on $X$, and that for all $x, y \in \tilde
X$, $FP_T(x) < FP_T(y)$ if and only if $FP_{\tilde T}(y) < FP_{\tilde T}(x)$. Then for any two
distinct taxa $a$ and $b$ whose leaves have the same parent (a cherry), $a \in X'$ or
$b \in X'$.

Source: Fischer, Francis and Wicke (2023), Theorem 1 (p. 5 of arXiv:2107.00748v1), for rooted
binary phylogenetic trees with $|X| \ge 3$ and strictly positive edge lengths, with
$FP_{\tilde T}$ the Fair Proportion index of the subtree induced by $\tilde X$; the statement
for all rooted trees, real edge lengths and sizes of $X$, with $FP_{\tilde T}$ as above, is
proved here. -/
theorem mem_or_mem_of_rank_reversed [Fintype V] [Fintype X] [DecidableEq X] (G : Digraph V)
    [DecidableRel G.Adj] (root : V) (hT : G.IsRootedTree root) (label : X ≃ ↥G.leaves)
    (length : V → V → ℝ) {a b : X} (hab : a ≠ b) {p : V} (hpa : G.Adj p (label a))
    (hpb : G.Adj p (label b)) (X' : Finset X)
    (hstrict : Function.Injective (fairProportion G (fun x => (label x).val) length))
    (hrev : ∀ y z : {x // x ∉ X'},
      fairProportion G (fun x => (label x).val) length y.1 <
          fairProportion G (fun x => (label x).val) length z.1 ↔
        fairProportion G (fun x : {x // x ∉ X'} => (label x.1).val) length z <
          fairProportion G (fun x : {x // x ∉ X'} => (label x.1).val) length y) :
    a ∈ X' ∨ b ∈ X' := by
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  have hlab : Function.Injective (fun x => (label x).val) :=
    fun x y h => label.injective (Subtype.ext h)
  have hsink : ∀ x z, ¬ G.Adj (label x).val z := fun x => Digraph.mem_leaves.mp (label x).2
  have hpar : ∀ x, G.Adj p (label x).val → ∀ u, G.Adj u (label x).val ↔ u = p := by
    intro x hx u
    have hne : (label x).val ≠ root := fun h => hT.2.1 p (h ▸ hx)
    obtain ⟨q, -, hq⟩ := hT.2.2.1 _ hne
    exact ⟨fun hu => (hq u hu).trans (hq p hx).symm, fun hu => hu ▸ hx⟩
  have h1 := fairProportion_sub_of_cherry hlab length hab (hsink a) (hsink b) (hpar a hpa)
    (hpar b hpb)
  have hlab' : Function.Injective (fun x : {x // x ∉ X'} => (label x.1).val) :=
    fun x y h => Subtype.ext (hlab h)
  have h2 := fairProportion_sub_of_cherry hlab' length (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (fun h => hab (congrArg Subtype.val h)) (hsink a) (hsink b) (hpar a hpa) (hpar b hpb)
  have hne : fairProportion G (fun x => (label x).val) length a ≠
      fairProportion G (fun x => (label x).val) length b := fun h => hab (hstrict h)
  rcases hne.lt_or_gt with hlt | hgt
  · have h3 := (hrev ⟨a, ha⟩ ⟨b, hb⟩).1 hlt
    linarith
  · have h3 := (hrev ⟨b, hb⟩ ⟨a, ha⟩).1 hgt
    linarith

/-- **Every positive vector is a vector of Fair Proportion indices.** Let $T$ be a finite rooted
tree with root $\rho$, given as a digraph with edges directed away from the root: $\rho$ has no
parent, every other vertex has exactly one parent, and every vertex is reachable from $\rho$.
Suppose that $\rho$ is not a leaf, and that the leaves (the vertices without children) are
labelled bijectively by a finite set $X$. Then for every $\theta \colon X \to \mathbb{R}$ with
$\theta_x > 0$ for all $x \in X$ there are lengths $\lambda_e > 0$ on the edges $e$ of $T$ with
$FP_T(x) = \theta_x$ for every $x \in X$, where $FP_T(x) = \sum_e \lambda_e / D_e$, summed over
the edges $e = (u, w)$ such that the leaf of $x$ is $w$ or a descendant of $w$, and $D_e$ is the
number of taxa whose leaves are $w$ or descendants of $w$.

Source: Fischer, Francis and Wicke (2023), Lemma 7 (p. 30 of arXiv:2107.00748v1), for rooted
binary phylogenetic trees, where it is credited to the proof of Theorem 2 of Wicke, Mooers and
Steel (2021); the statement for rooted trees whose root is not a leaf is proved here. -/
theorem exists_fairProportion_eq [Fintype V] [Fintype X] (G : Digraph V) [DecidableRel G.Adj]
    (root : V) (hT : G.IsRootedTree root) (hroot : root ∉ G.leaves) (label : X ≃ ↥G.leaves)
    (θ : X → ℝ) (hθ : ∀ x, 0 < θ x) :
    ∃ length : V → V → ℝ, (∀ u w, G.Adj u w → 0 < length u w) ∧
      ∀ x, fairProportion G (fun x => (label x).val) length x = θ x := by
  classical
  have hlab : Function.Injective (fun x => (label x).val) :=
    fun x y h => label.injective (Subtype.ext h)
  have hsink : ∀ x z, ¬ G.Adj (label x).val z := fun x => Digraph.mem_leaves.mp (label x).2
  have hlab_root : ∀ x, (label x).val ≠ root := fun x h => hroot (h ▸ (label x).2)
  -- `S x`: the internal part of the index of `x` when every internal edge has length `1`.
  obtain ⟨S, hS_def⟩ : ∃ S : X → ℝ, S = fun x => ∑ w : V,
      if (¬ ∃ y, (label y).val = w) ∧ w ≠ root ∧ ReflTransGen G.Adj w (label x).val then
        1 / ((descendantTaxa G (fun x => (label x).val) w).card : ℝ) else 0 := ⟨_, rfl⟩
  have hS : ∀ x, 0 ≤ S x := by
    intro x
    rw [hS_def]
    exact Finset.sum_nonneg fun w _ => by split_ifs <;> positivity
  have hsum : 0 ≤ ∑ x, S x / θ x :=
    Finset.sum_nonneg fun x _ => div_nonneg (hS x) (hθ x).le
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 1 / (1 + ∑ x, S x / θ x) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hεS : ∀ x, ε * S x < θ x := by
    intro x
    have hle : S x / θ x ≤ ∑ y, S y / θ y :=
      Finset.single_le_sum (f := fun y => S y / θ y)
        (fun y _ => div_nonneg (hS y) (hθ y).le) (Finset.mem_univ x)
    have hθx := hθ x
    have h1 : θ x * (S x / θ x) = S x := by field_simp
    rw [hε_def, one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    nlinarith
  -- Internal edges get length `ε`; the pendant edge of `x` gets `θ x - ε * S x`.
  obtain ⟨L, hL_def⟩ : ∃ L : V → ℝ, ∀ w, L w = if h : ∃ y, (label y).val = w then
      θ h.choose - ε * S h.choose else ε := ⟨_, fun _ => rfl⟩
  have hL_lab : ∀ x, L (label x).val = θ x - ε * S x := by
    intro x
    have h : ∃ y, (label y).val = (label x).val := ⟨x, rfl⟩
    rw [hL_def, dite_eq_left h, hlab h.choose_spec]
  refine ⟨fun _ w => L w, fun u w _ => ?_, fun x => ?_⟩
  · change 0 < L w
    rw [hL_def]
    split_ifs with h
    · linarith [hεS h.choose]
    · exact hε
  · rw [fairProportion_eq_sum_child hT.2.1 hT.2.2.1]
    have hterm : ∀ w : V,
        (if w ≠ root ∧ ReflTransGen G.Adj w (label x).val then
          L w / ((descendantTaxa G (fun x => (label x).val) w).card : ℝ) else 0) =
        (if w = (label x).val then θ x - ε * S x else 0) +
          ε * (if (¬ ∃ y, (label y).val = w) ∧ w ≠ root ∧ ReflTransGen G.Adj w (label x).val
            then 1 / ((descendantTaxa G (fun x => (label x).val) w).card : ℝ) else 0) := by
      intro w
      by_cases hw : w = (label x).val
      · subst hw
        have hex : ∃ y, (label y).val = (label x).val := ⟨x, rfl⟩
        rw [descendantTaxa_sink hlab (hsink x), ite_eq_left ⟨hlab_root x, ReflTransGen.refl⟩,
          ite_eq_left rfl, hL_lab, ite_eq_right (fun h => h.1 hex)]
        simp
      · by_cases hwl : ∃ y, (label y).val = w
        · obtain ⟨y, rfl⟩ := hwl
          have hnr : ¬ ReflTransGen G.Adj (label y).val (label x).val := by
            rw [reflTransGen_iff_of_sink (hsink y)]
            exact fun h => hw h.symm
          rw [ite_eq_right (fun h => hnr h.2), ite_eq_right hw,
            ite_eq_right (fun h => h.1 ⟨y, rfl⟩)]
          simp
        · have hLw : L w = ε := by rw [hL_def, dite_eq_right hwl]
          rw [ite_eq_right hw, zero_add, hLw]
          by_cases hc : w ≠ root ∧ ReflTransGen G.Adj w (label x).val
          · rw [ite_eq_left hc, ite_eq_left ⟨hwl, hc⟩, mul_one_div]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), mul_zero]
    rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.mul_sum, ite_eq_left (Finset.mem_univ _), hS_def]
    ring

section Caterpillar

variable {n : ℕ}

private theorem cat_adj {u v : Fin (2 * n - 1)} :
    (Digraph.caterpillar n).Adj u v ↔ u.val < n - 1 ∧
      ((v.val = u.val + 1 ∧ v.val < n - 1) ∨ v.val = n - 1 + u.val ∨
        (u.val = n - 2 ∧ v.val = 2 * n - 2)) := Iff.rfl

private theorem cat_mem_leaves (hn : 2 ≤ n) {v : Fin (2 * n - 1)} :
    v ∈ (Digraph.caterpillar n).leaves ↔ n - 1 ≤ v.val := by
  rw [Digraph.mem_leaves]
  constructor
  · intro h
    by_contra hv
    rw [not_le] at hv
    exact h ⟨n - 1 + v.val, by omega⟩ (cat_adj.2 ⟨hv, Or.inr (Or.inl rfl)⟩)
  · intro hv w hw
    have := (cat_adj.1 hw).1
    omega

private theorem cat_not_adj_zero (hn : 2 ≤ n) (u : Fin (2 * n - 1)) :
    ¬ (Digraph.caterpillar n).Adj u ⟨0, by omega⟩ := by
  intro h
  rw [cat_adj] at h
  dsimp only at h
  omega

private theorem cat_existsUnique_parent (hn : 2 ≤ n) (w : Fin (2 * n - 1))
    (hw : w ≠ ⟨0, by omega⟩) : ∃! u, (Digraph.caterpillar n).Adj u w := by
  have hw0 : w.val ≠ 0 := fun h => hw (Fin.ext h)
  have hwl := w.isLt
  refine ⟨⟨if w.val < n - 1 then w.val - 1 else if w.val = 2 * n - 2 then n - 2
      else w.val - (n - 1), by split_ifs <;> omega⟩, ?_, ?_⟩
  · dsimp only
    split_ifs <;> omega
  · intro u hu
    rw [cat_adj] at hu
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

/-- From a spine vertex $w$, the caterpillar reaches a leaf $v$ exactly when
$n - 1 + w \le v$. -/
private theorem cat_reach_iff (hn : 2 ≤ n) {w v : Fin (2 * n - 1)} (hw : w.val < n - 1)
    (hv : n - 1 ≤ v.val) :
    ReflTransGen (Digraph.caterpillar n).Adj w v ↔ n - 1 + w.val ≤ v.val := by
  have hvl := v.isLt
  constructor
  · intro h
    suffices key : ∀ z, ReflTransGen (Digraph.caterpillar n).Adj w z →
        (z.val < n - 1 → w.val ≤ z.val) ∧ (n - 1 ≤ z.val → n - 1 + w.val ≤ z.val) from
      (key v h).2 hv
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ => le_rfl, fun h => by omega⟩
    | tail _ hadj ih =>
      rw [cat_adj] at hadj
      obtain ⟨ih1, -⟩ := ih
      obtain ⟨hb, hcase⟩ := hadj
      have hwb := ih1 hb
      constructor <;> intro <;> omega
  · intro h
    have spine : ∀ k (hk : w.val + k < n - 1),
        ReflTransGen (Digraph.caterpillar n).Adj w ⟨w.val + k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; exact ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).tail ?_
        rw [cat_adj]
        dsimp only
        omega
    by_cases hv2 : v.val = 2 * n - 2
    · refine (spine (n - 2 - w.val) (by omega)).tail ?_
      rw [cat_adj]
      dsimp only
      omega
    · refine (spine (v.val - (n - 1) - w.val) (by omega)).tail ?_
      rw [cat_adj]
      dsimp only
      omega

private theorem card_filter_le_val (N a : ℕ) :
    (Finset.univ.filter (fun v : Fin N => a ≤ v.val)).card = N - a := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter (fun v : Fin N => a ≤ v.val)).map Fin.valEmbedding =
      Finset.Ico a N := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [this, Nat.card_Ico]

/-- A spine vertex $w$ of the caterpillar has $n - w$ leaves below it. -/
private theorem cat_filter_reach (hn : 2 ≤ n) {w : Fin (2 * n - 1)} (hw : w.val < n - 1)
    [DecidablePred (ReflTransGen (Digraph.caterpillar n).Adj w)] :
    ((Digraph.caterpillar n).leaves.filter (ReflTransGen (Digraph.caterpillar n).Adj w)).card =
      n - w.val := by
  classical
  have : (Digraph.caterpillar n).leaves.filter (ReflTransGen (Digraph.caterpillar n).Adj w) =
      Finset.univ.filter (fun v : Fin (2 * n - 1) => n - 1 + w.val ≤ v.val) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cat_mem_leaves hn]
    constructor
    · rintro ⟨h1, h2⟩
      exact (cat_reach_iff hn hw h1).1 h2
    · intro h
      exact ⟨by omega, (cat_reach_iff hn hw (by omega)).2 h⟩
  rw [this, card_filter_le_val]
  omega

/-- The vertices $w$ of the caterpillar with $1 \le w < n - 1$ and $n - 1 + w \le v$: for a
leaf $v$, the spine vertices other than the root above $v$. -/
private def spineAbove (n : ℕ) (v : Fin (2 * n - 1)) : Finset (Fin (2 * n - 1)) :=
  Finset.univ.filter (fun w => 1 ≤ w.val ∧ w.val < n - 1 ∧ n - 1 + w.val ≤ v.val)

/-- Every vertex $w$ of `spineAbove n v` is a spine vertex: $w < n - 1$. -/
private theorem lt_of_mem_spineAbove {v w : Fin (2 * n - 1)} (hw : w ∈ spineAbove n v) :
    w.val < n - 1 := (Finset.mem_filter.1 hw).2.2.1

private theorem card_spineAbove (hn : 2 ≤ n) {v : Fin (2 * n - 1)} (hv1 : n - 1 ≤ v.val)
    (hv2 : v.val ≠ 2 * n - 2) : (spineAbove n v).card = v.val - (n - 1) := by
  have hvl := v.isLt
  rw [← Finset.card_map Fin.valEmbedding]
  have : (spineAbove n v).map Fin.valEmbedding = Finset.Icc 1 (v.val - (n - 1)) := by
    ext k
    simp only [spineAbove, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k, by omega⟩, ⟨h1, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  rw [this, Nat.card_Icc]
  omega

/-- Lengths for the edges of the caterpillar, by child endpoint: $(n - w)(n - w - 1)$ into a
spine vertex $w$, and $3n^2 - v/2 - \sum_u (n - u - 1)$ into a leaf $v$, the sum over the
vertices $u$ of `spineAbove n v`. -/
private noncomputable def catLength (n : ℕ) (w : Fin (2 * n - 1)) : ℝ :=
  if w.val < n - 1 then ((n : ℝ) - w.val) * ((n : ℝ) - w.val - 1)
  else 3 * (n : ℝ) ^ 2 - (w.val : ℝ) / 2 - ∑ u ∈ spineAbove n w, ((n : ℝ) - u.val - 1)

private theorem catLength_pos (hn : 2 ≤ n) (w : Fin (2 * n - 1)) : 0 < catLength n w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold catLength
  split_ifs with hw
  · have : (w.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : w.val + 2 ≤ n)
    nlinarith
  · have hwl := w.isLt
    have hsum : ∑ u ∈ spineAbove n w, ((n : ℝ) - u.val - 1) ≤
        (spineAbove n w).card • (n : ℝ) :=
      Finset.sum_le_card_nsmul _ _ _ fun u _ => by
        have : (0 : ℝ) ≤ u.val := Nat.cast_nonneg _
        linarith
    have hcard : ((spineAbove n w).card : ℝ) ≤ 2 * n := by
      have h1 := Finset.card_le_univ (spineAbove n w)
      rw [Fintype.card_fin] at h1
      exact_mod_cast (by omega : (spineAbove n w).card ≤ 2 * n)
    have hw2 : (w.val : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : w.val ≤ 2 * n)
    rw [nsmul_eq_mul] at hsum
    have hcn := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ n)
    nlinarith

/-- On the caterpillar with the lengths `catLength` and an injective labelling of some of its
leaves, the index of a taxon at the leaf $v$ is `catLength n v` plus the sum of
`catLength n w` $/ D_w$ over the vertices $w$ of `spineAbove n v`, where $D_w$ is the number of
taxa below $w$. -/
private theorem cat_fairProportion_eq [Fintype Y] (hn : 2 ≤ n) {lab : Y → Fin (2 * n - 1)}
    (hlab : Function.Injective lab) (hleaf : ∀ y, n - 1 ≤ (lab y).val) (a : Y) :
    fairProportion (Digraph.caterpillar n) lab (fun _ w => catLength n w) a =
      catLength n (lab a) + ∑ w ∈ spineAbove n (lab a),
        catLength n w / ((descendantTaxa (Digraph.caterpillar n) lab w).card : ℝ) := by
  classical
  have hsink : ∀ y z, ¬ (Digraph.caterpillar n).Adj (lab y) z := fun y z h => by
    have := (cat_adj.1 h).1
    have := hleaf y
    omega
  rw [fairProportion_eq_sum_child (root := ⟨0, by omega⟩) (cat_not_adj_zero hn)
    (cat_existsUnique_parent hn)]
  have ha := hleaf a
  trans ∑ w : Fin (2 * n - 1), ((if w = lab a then catLength n (lab a) else 0) +
    (if w ∈ spineAbove n (lab a) then
      catLength n w / ((descendantTaxa (Digraph.caterpillar n) lab w).card : ℝ) else 0))
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w = lab a
    · subst hw
      have hnot : lab a ∉ spineAbove n (lab a) := mt lt_of_mem_spineAbove (not_lt_of_ge ha)
      have hne0 : lab a ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h
        dsimp only at this
        omega
      rw [ite_eq_left ⟨hne0, ReflTransGen.refl⟩, ite_eq_left rfl, ite_eq_right hnot,
        descendantTaxa_sink hlab (hsink a)]
      simp
    · by_cases hwl : n - 1 ≤ w.val
      · have hwsink : ∀ z, ¬ (Digraph.caterpillar n).Adj w z := fun z h => by
          have := (cat_adj.1 h).1
          omega
        have hnr : ¬ ReflTransGen (Digraph.caterpillar n).Adj w (lab a) := by
          rw [reflTransGen_iff_of_sink hwsink]
          exact fun h => hw h.symm
        have hnot : w ∉ spineAbove n (lab a) := mt lt_of_mem_spineAbove (not_lt_of_ge hwl)
        rw [ite_eq_right (fun h => hnr h.2), ite_eq_right hw, ite_eq_right hnot, add_zero]
      · rw [not_le] at hwl
        have hiff : (w ≠ ⟨0, by omega⟩ ∧ ReflTransGen (Digraph.caterpillar n).Adj w (lab a)) ↔
            w ∈ spineAbove n (lab a) := by
          rw [cat_reach_iff hn hwl ha]
          simp only [spineAbove, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff]
          omega
        by_cases hc : w ∈ spineAbove n (lab a)
        · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc, ite_eq_right hw, zero_add]
        · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc, ite_eq_right hw, zero_add]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      Finset.sum_ite_mem, Finset.univ_inter]

/-- For a spine vertex $w < n - 1$ of the caterpillar and natural numbers $D, k$ with $k \le 1$
and $D + k = n - w$ in `ℕ`, we have `catLength n w` $/ D = (n - w - 1) + k$ in `ℝ`. -/
private theorem catLength_div_eq {w : Fin (2 * n - 1)} (hw : w.val < n - 1) {D k : ℕ} (hk : k ≤ 1)
    (hD : D + k = n - w.val) : catLength n w / (D : ℝ) = ((n : ℝ) - w.val - 1) + k := by
  have hn : (n : ℝ) = w.val + D + k := by exact_mod_cast (by omega : n = w.val + D + k)
  rw [div_eq_iff (Nat.cast_ne_zero.2 (by omega)), catLength, ite_eq_left hw, hn]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals push_cast; ring

/-- **On a caterpillar, the extinction of the taxon with the lowest index can reverse the ranking.**
Let $n \ge 2$ and let $T$ be the caterpillar with $n$ leaves (`Digraph.caterpillar`), on the
vertices $0, \dots, 2n - 2$ with root $0$: an edge from $u$ to $u + 1$ for $u < n - 2$, an edge from
$u$ to the leaf $n - 1 + u$ for $u \le n - 2$, and an edge from $n - 2$ to the leaf $2n - 2$. Let
its leaves be labelled bijectively by a finite set $X$. Then there are lengths $\lambda_e > 0$ on
the edges $e$ of $T$ and a taxon $x_0 \in X$ such that $FP_T$ is injective on $X$, $FP_T(x_0) \le
FP_T(x)$ for every $x \in X$, and, for $\tilde X = X \setminus \{x_0\}$ and all $x, y \in \tilde X$,
$FP_T(x) < FP_T(y)$ if and only if $FP_{\tilde T}(y) < FP_{\tilde T}(x)$. Here $FP_T(x) = \sum_e
\lambda_e / D_e$, summed over the edges $e = (u, w)$ such that the leaf of $x$ is $w$ or a
descendant of $w$, where $D_e$ is the number of taxa whose leaves are $w$ or descendants of $w$, and
$FP_{\tilde T}(x)$ is the same sum with $D_e$ replaced by the number of such taxa in $\tilde X$.

Source: Fischer, Francis and Wicke (2023), Corollary 1 (p. 6 of arXiv:2107.00748v1), derived
there from their Theorem 2, with $FP_{\tilde T}$ the Fair Proportion index of the subtree
induced by $\tilde X$; the explicit edge lengths and the direct proof are given here. -/
theorem exists_caterpillar_rank_reversed [Fintype X] [DecidableEq X] (n : ℕ) (hn : 2 ≤ n)
    (label : X ≃ ↥(Digraph.caterpillar n).leaves) :
    ∃ length : Fin (2 * n - 1) → Fin (2 * n - 1) → ℝ,
      (∀ u w, (Digraph.caterpillar n).Adj u w → 0 < length u w) ∧
      Function.Injective
        (fairProportion (Digraph.caterpillar n) (fun x => (label x).val) length) ∧
      ∃ x₀ : X,
        (∀ x, fairProportion (Digraph.caterpillar n) (fun x => (label x).val) length x₀ ≤
          fairProportion (Digraph.caterpillar n) (fun x => (label x).val) length x) ∧
        ∀ y z : {x // x ≠ x₀},
          fairProportion (Digraph.caterpillar n) (fun x => (label x).val) length y.1 <
              fairProportion (Digraph.caterpillar n) (fun x => (label x).val) length z.1 ↔
            fairProportion (Digraph.caterpillar n)
                (fun x : {x // x ≠ x₀} => (label x.1).val) length z <
              fairProportion (Digraph.caterpillar n)
                (fun x : {x // x ≠ x₀} => (label x.1).val) length y := by
  classical
  have hleaf : ∀ x, n - 1 ≤ (label x).val.val := fun x => (cat_mem_leaves hn).1 (label x).2
  have hlab : Function.Injective (fun x => (label x).val) :=
    fun x y h => label.injective (Subtype.ext h)
  have hR : ∀ v, v ∈ (Digraph.caterpillar n).leaves ↔ ∃ x, (label x).val = v := fun v =>
    ⟨fun h => ⟨label.symm ⟨v, h⟩, by simp⟩, by rintro ⟨x, rfl⟩; exact (label x).2⟩
  -- full index: `3 n ^ 2 - v / 2` at the leaf `v`
  have hfull : ∀ x, fairProportion (Digraph.caterpillar n) (fun x => (label x).val)
      (fun _ w => catLength n w) x = 3 * (n : ℝ) ^ 2 - ((label x).val.val : ℝ) / 2 := by
    intro x
    rw [cat_fairProportion_eq hn hlab hleaf x]
    have hsum : ∑ w ∈ spineAbove n (label x).val, catLength n w /
        ((descendantTaxa (Digraph.caterpillar n) (fun x => (label x).val) w).card : ℝ) =
        ∑ w ∈ spineAbove n (label x).val, ((n : ℝ) - w.val - 1) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := lt_of_mem_spineAbove hw
      rw [card_descendantTaxa hlab _ hR w, cat_filter_reach hn hw',
        catLength_div_eq hw' zero_le_one (add_zero (n - w.val)), Nat.cast_zero, add_zero]
    rw [hsum, catLength, ite_eq_right (by have := hleaf x; omega)]
    ring
  have hℓlt : 2 * n - 2 < 2 * n - 1 := by omega
  have hℓ : (⟨2 * n - 2, hℓlt⟩ : Fin (2 * n - 1)) ∈ (Digraph.caterpillar n).leaves :=
    (cat_mem_leaves hn).2 (by dsimp only; omega)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, label x₀ = ⟨⟨2 * n - 2, hℓlt⟩, hℓ⟩ :=
    ⟨label.symm ⟨⟨2 * n - 2, hℓlt⟩, hℓ⟩, by simp⟩
  have hx₀v : (label x₀).val.val = 2 * n - 2 := by rw [hx₀]
  -- index after deleting `x₀`: `3 n ^ 2 - v / 2 + (v - (n - 1))` at the leaf `v`
  have hlab' : Function.Injective (fun x : {x // x ≠ x₀} => (label x.1).val) :=
    fun x y h => Subtype.ext (hlab h)
  have hR' : ∀ v, v ∈ (Digraph.caterpillar n).leaves.erase (label x₀).val ↔
      ∃ y : {x // x ≠ x₀}, (label y.1).val = v := by
    intro v
    rw [Finset.mem_erase]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨⟨label.symm ⟨v, h⟩, fun h' => hne ?_⟩, by simp⟩
      rw [← h']
      simp
    · rintro ⟨y, rfl⟩
      exact ⟨fun h => y.2 (label.injective (Subtype.ext h)), (label y.1).2⟩
  have hres : ∀ y : {x // x ≠ x₀}, fairProportion (Digraph.caterpillar n)
      (fun x : {x // x ≠ x₀} => (label x.1).val) (fun _ w => catLength n w) y =
      3 * (n : ℝ) ^ 2 - ((label y.1).val.val : ℝ) / 2 +
        ((spineAbove n (label y.1).val).card : ℝ) := by
    intro y
    rw [cat_fairProportion_eq hn hlab' (fun y => hleaf y.1) y]
    have hsum : ∑ w ∈ spineAbove n (label y.1).val, catLength n w /
        ((descendantTaxa (Digraph.caterpillar n)
          (fun x : {x // x ≠ x₀} => (label x.1).val) w).card : ℝ) =
        ∑ w ∈ spineAbove n (label y.1).val, (((n : ℝ) - w.val - 1) + 1) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := lt_of_mem_spineAbove hw
      have hmem : (label x₀).val ∈ (Digraph.caterpillar n).leaves.filter
          (ReflTransGen (Digraph.caterpillar n).Adj w) := by
        rw [Finset.mem_filter]
        exact ⟨(label x₀).2, (cat_reach_iff hn hw' (by omega)).2 (by omega)⟩
      rw [card_descendantTaxa hlab' _ hR' w, Finset.filter_erase, Finset.card_erase_of_mem hmem,
        cat_filter_reach hn hw',
        catLength_div_eq hw' le_rfl (Nat.sub_add_cancel (by omega : 1 ≤ n - w.val)), Nat.cast_one]
    rw [hsum, Finset.sum_add_distrib, catLength, ite_eq_right (by have := hleaf y.1; omega)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hcard : ∀ y : {x // x ≠ x₀}, ((spineAbove n (label y.1).val).card : ℝ) + (n - 1 : ℕ) =
      ((label y.1).val.val : ℝ) := by
    intro y
    have hne : (label y.1).val.val ≠ 2 * n - 2 := fun h =>
      y.2 (label.injective (by rw [hx₀]; exact Subtype.ext (Fin.ext h)))
    rw [card_spineAbove hn (hleaf y.1) hne]
    have := hleaf y.1
    exact_mod_cast (by omega : (label y.1).val.val - (n - 1) + (n - 1) = (label y.1).val.val)
  refine ⟨fun _ w => catLength n w, fun u w _ => catLength_pos hn w, ?_, x₀, ?_, ?_⟩
  · intro x y hxy
    simp only [hfull] at hxy
    have h : ((label x).val.val : ℝ) = (label y).val.val := by linarith
    exact label.injective (Subtype.ext (Fin.ext (by exact_mod_cast h)))
  · intro x
    rw [hfull, hfull]
    have h1 : (label x).val.val ≤ (label x₀).val.val := by
      have := (label x).val.isLt
      omega
    have h2 : ((label x).val.val : ℝ) ≤ (label x₀).val.val := by exact_mod_cast h1
    linarith
  · intro y z
    rw [hfull, hfull, hres, hres]
    have hy := hcard y
    have hz := hcard z
    constructor <;> intro h <;> linarith

end Caterpillar

end Domains.Biology.Phylogenetics.FairProportionExtinction
