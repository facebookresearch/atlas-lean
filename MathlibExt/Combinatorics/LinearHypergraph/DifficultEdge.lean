/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges.Useful
import MathlibExt.Combinatorics.SimpleGraph.GFFactor

/-!
# A huge edge and the vertices of degree `n - 1` and `n - 2` (Lemma 7.12)

Lemma 7.12 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), numbered
as in arXiv v2: let $H$ be a linear hypergraph on $n$ vertices whose edges have at least two
vertices and let $e \in H$ be huge. Then either some matching $M' \ni e$ whose other edges have
two vertices covers every vertex of degree $n - 1$ and all except at most five vertices of degree
$n - 2$, or $\chi'(H) \le n$.

## Proof

In a linear hypergraph without singleton edges, a vertex $v$ satisfies
$\sum_{f \ni v} (|f| - 1) \le n - 1$. Hence a vertex of degree $n - 1$ lies only in edges of
size two and is joined by such an edge to every other vertex, a vertex of degree $n - 2$ misses
at most two other vertices, and no vertex of an edge with at least four vertices has degree
$n - 1$ or $n - 2$.

The paper applies the Tutte–Berge formula to the graph of two-vertex edges on these vertices.
We take instead a maximal set $M_1$ of pairwise disjoint two-vertex edges inside the set $W$ of
vertices of degree $n - 1$ or $n - 2$. No two-vertex edge lies inside $W \setminus V(M_1)$.

* If $M_1$ covers every vertex of degree $n - 1$, then the uncovered vertices of $W$ have
  degree $n - 2$ and are pairwise non-adjacent, so there are at most three; take
  $M' = M_1 \cup \{e\}$.
* Otherwise an uncovered vertex $w$ of degree $n - 1$ is adjacent to all other vertices, so it
  is the only uncovered vertex of $W$. If a vertex $x \ne w$ lies neither in $e$ nor in
  $V(M_1)$, add $wx$. If some vertex $u$ has degree $n - 2$, it lies in an edge $uu'$ of $M_1$;
  replace that edge by $wu'$. In the remaining case every vertex other than $w$ lies in $e$ or
  in $V(M_1)$, so $H \setminus (M_1 \cup \{e\})$ is a graph with at most one vertex of degree
  $n - 1$; Vizing's theorem for graphs with at most two vertices of maximum degree colours it
  with $n - 1$ colours, and the matching $M_1 \cup \{e\}$ takes the last colour.

The hypothesis of the paper that $\{e\}$ is a difficult matching is not used.

## Main results

* `exists_matching_or_edgeColorable`: the conclusion of Lemma 7.12 for an edge with at least
  four vertices.
* `lemma_7_12`: Lemma 7.12 as `Lemma712Statement`, assuming Theorem 4.5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-- **A maximal matching.** Every finite family $P$ of finite sets contains a subfamily $M$ of
pairwise disjoint sets such that every nonempty $f \in P$ meets $\bigcup M$. -/
private theorem exists_maximal_pairwiseDisjoint (P : Finset (Finset V)) :
    ∃ M ⊆ P, (M : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ f ∈ P, f.Nonempty → ¬ Disjoint f (M.biUnion id) := by
  classical
  obtain ⟨M, hMQ, hmax⟩ := (P.powerset.filter fun M : Finset (Finset V) =>
    (M : Set (Finset V)).PairwiseDisjoint id).exists_max_image card
      ⟨∅, mem_filter.2 ⟨empty_mem_powerset P, by simp⟩⟩
  rw [mem_filter, mem_powerset] at hMQ
  refine ⟨M, hMQ.1, hMQ.2, fun f hfP hfne hdisj => ?_⟩
  have hfM : f ∉ M := fun hfM => by
    obtain ⟨x, hx⟩ := hfne
    exact disjoint_left.1 hdisj hx (mem_biUnion.2 ⟨f, hfM, hx⟩)
  have hins : insert f M ∈ P.powerset.filter fun M : Finset (Finset V) =>
      (M : Set (Finset V)).PairwiseDisjoint id := by
    rw [mem_filter, mem_powerset, coe_insert]
    exact ⟨insert_subset hfP hMQ.1, hMQ.2.insert fun g hg _ =>
      Disjoint.mono_right (subset_biUnion_of_mem id (mem_coe.1 hg)) hdisj⟩
  have h := hmax _ hins
  rw [card_insert_of_notMem hfM] at h
  omega

variable [Fintype V] {H : Finset (Finset V)}

/-- **Edges through a vertex of a linear hypergraph.** For a vertex $v$ of a linear hypergraph
$H$ on $n$ vertices, $\sum_{f \in H,\, v \in f} (|f| - 1) \le n - 1$. -/
private theorem IsLinear.sum_card_sub_one_le (hH : IsLinear H) (v : V) :
    ∑ f ∈ H with v ∈ f, (#f - 1) ≤ Fintype.card V - 1 := by
  have h := hH.sum_card_sub_one_le_of_forall_mem (filter_subset (fun f => v ∈ f) H) (w := v)
    (fun g hg => (mem_filter.1 hg).2) (univ.erase v)
    (fun g _ x hx => mem_erase.2 ⟨ne_of_mem_erase hx, mem_univ x⟩)
  rwa [card_erase_of_mem (mem_univ v), card_univ] at h

/-- **Degree and large edges at a vertex.** Let $H$ be a linear hypergraph on $n$ vertices
whose edges have at least two vertices, and $v$ a vertex. Then $d_H(v) + b \le n - 1$, where
$b$ is the number of edges of $H$ through $v$ with more than two vertices. -/
private theorem IsLinear.degree_add_card_filter_le (hH : IsLinear H) (h2 : ∀ f ∈ H, 2 ≤ #f)
    (v : V) :
    degree H v + #((H.filter fun f => v ∈ f).filter fun f => ¬ #f = 2) ≤
      Fintype.card V - 1 := by
  calc degree H v + #((H.filter fun f => v ∈ f).filter fun f => ¬ #f = 2)
      = ∑ f ∈ H with v ∈ f, (1 + if ¬ #f = 2 then 1 else 0) := by
        simp only [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id,
          degree]
    _ ≤ ∑ f ∈ H with v ∈ f, (#f - 1) := sum_le_sum fun f hf => by
        have := h2 f (mem_filter.1 hf).1
        split_ifs with h <;> omega
    _ ≤ Fintype.card V - 1 := hH.sum_card_sub_one_le v

/-- **Edges at a vertex of degree $n - 1$.** In a linear hypergraph on $n$ vertices whose edges
have at least two vertices, every edge through a vertex of degree $n - 1$ has two vertices. -/
private theorem IsLinear.card_eq_two_of_degree_eq (hH : IsLinear H) (h2 : ∀ f ∈ H, 2 ≤ #f) {v : V}
    (hv : degree H v = Fintype.card V - 1) {f : Finset V} (hf : f ∈ H) (hvf : v ∈ f) :
    #f = 2 := by
  by_contra hne
  have h := hH.degree_add_card_filter_le h2 v
  have : 0 < #((H.filter fun f => v ∈ f).filter fun f => ¬ #f = 2) :=
    card_pos.2 ⟨f, mem_filter.2 ⟨mem_filter.2 ⟨hf, hvf⟩, hne⟩⟩
  omega

/-- **Degree of a vertex of an edge.** In a linear hypergraph on $n$ vertices whose edges have
at least two vertices, every vertex $v$ of an edge $e$ satisfies $d_H(v) + |e| \le n + 1$. -/
private theorem IsLinear.degree_add_card_le (hH : IsLinear H) (h2 : ∀ f ∈ H, 2 ≤ #f) {e : Finset V}
    (he : e ∈ H) {v : V} (hv : v ∈ e) : degree H v + #e ≤ Fintype.card V + 1 := by
  have hN : e ∈ H.filter fun f => v ∈ f := mem_filter.2 ⟨he, hv⟩
  have h1 := hH.sum_card_sub_one_le v
  have h7 : #e - 1 + ∑ f ∈ (H.filter fun f => v ∈ f).erase e, (#f - 1) =
      ∑ f ∈ H with v ∈ f, (#f - 1) := add_sum_erase _ (fun f => #f - 1) hN
  have h3 : #((H.filter fun f => v ∈ f).erase e) • 1 ≤
      ∑ f ∈ (H.filter fun f => v ∈ f).erase e, (#f - 1) :=
    card_nsmul_le_sum _ _ 1 fun f hf => by
      have := h2 f (mem_filter.1 (mem_of_mem_erase hf)).1
      omega
  rw [card_erase_of_mem hN, smul_eq_mul, mul_one] at h3
  have h4 : 0 < degree H v := card_pos.2 ⟨e, hN⟩
  have h5 := h2 e he
  have h8 : degree H v = #(H.filter fun f => v ∈ f) := rfl
  omega

/-- **Non-neighbours of a vertex.** Let $H$ be a linear hypergraph on $n$ vertices whose edges
have at least two vertices, and $v$ a vertex. The number $a$ of vertices $y \ne v$ with
$\{v, y\} \notin H$ satisfies $a + 2 d_H(v) \le 2 (n - 1)$. -/
private theorem IsLinear.card_filter_not_mem_add_two_mul_degree_le (hH : IsLinear H)
    (h2 : ∀ f ∈ H, 2 ≤ #f) (v : V) :
    #((univ.erase v).filter fun y => ({v, y} : Finset V) ∉ H) + 2 * degree H v ≤
      2 * (Fintype.card V - 1) := by
  have hkey := hH.degree_add_card_filter_le h2 v
  have hsub : (H.filter fun f => v ∈ f).filter (fun f => #f = 2) ⊆
      ((univ.erase v).filter fun y => ({v, y} : Finset V) ∈ H).image
        fun y => ({v, y} : Finset V) := by
    intro f hf
    rw [mem_filter, mem_filter] at hf
    obtain ⟨⟨hfH, hvf⟩, hf2⟩ := hf
    obtain ⟨y, hyv, rfl⟩ := exists_eq_pair_of_card_eq_two hf2 hvf
    exact mem_image.2 ⟨y, mem_filter.2 ⟨mem_erase.2 ⟨hyv, mem_univ y⟩, hfH⟩, rfl⟩
  have hT := (card_le_card hsub).trans card_image_le
  have hs1 : #((H.filter fun f => v ∈ f).filter fun f => #f = 2) +
      #((H.filter fun f => v ∈ f).filter fun f => ¬ #f = 2) = #(H.filter fun f => v ∈ f) :=
    card_filter_add_card_filter_not _
  have hs2 : #((univ.erase v).filter fun y => ({v, y} : Finset V) ∈ H) +
      #((univ.erase v).filter fun y => ({v, y} : Finset V) ∉ H) = #(univ.erase v) :=
    card_filter_add_card_filter_not _
  rw [card_erase_of_mem (mem_univ v), card_univ] at hs2
  have hdeg : degree H v = #(H.filter fun f => v ∈ f) := rfl
  omega

end MathlibExt.Combinatorics.LinearHypergraph

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

/-- Adding the edge $e$ to a matching $M$ of two-vertex edges disjoint from $e$ keeps the
coverage properties of the conclusion (7.12:a). -/
private theorem exists_matching_of_insert {V : Type*} [DecidableEq V] {H M : Finset (Finset V)}
    {e : Finset V} (he : e ∈ H) (hM : M ⊆ H) (hpd : (M : Set (Finset V)).PairwiseDisjoint id)
    (h2 : ∀ f ∈ M, #f = 2) (hdisj : Disjoint e (M.biUnion id)) {U₁ U₂ : Finset V}
    (h1 : U₁ ⊆ M.biUnion id) (h5 : #(U₂ \ M.biUnion id) ≤ 5) :
    ∃ M' ⊆ H, e ∈ M' ∧ (M' : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ f ∈ M', f ≠ e → #f = 2) ∧ U₁ ⊆ M'.biUnion id ∧ #(U₂ \ M'.biUnion id) ≤ 5 := by
  refine ⟨insert e M, insert_subset he hM, mem_insert_self e M, ?_, ?_, ?_, ?_⟩
  · rw [coe_insert]
    exact hpd.insert fun g hg _ =>
      Disjoint.mono_right (subset_biUnion_of_mem id (mem_coe.1 hg)) hdisj
  · intro f hf hfe
    exact h2 f ((mem_insert.1 hf).resolve_left hfe)
  · rw [biUnion_insert]
    exact h1.trans subset_union_right
  · refine le_trans (card_le_card fun x hx => ?_) h5
    rw [biUnion_insert, mem_sdiff, mem_union, not_or] at hx
    exact mem_sdiff.2 ⟨hx.1, hx.2.2⟩

/-- **A huge edge, for an edge with at least four vertices** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma
7.12). Let $V$ be a finite vertex set with $n = |V|$ and let $H$ be a linear hypergraph on $V$ (a
set of subsets of $V$, any two distinct ones sharing at most one vertex) whose edges all have at
least two vertices. Let $e \in H$ with $|e| \ge 4$. Then one or more of the following hold:

* (7.12:a) there is a set $M \subseteq H$ of pairwise disjoint edges with $e \in M$, every other
  edge of $M$ having exactly two vertices, such that $V(M) = \bigcup_{f \in M} f$ contains every
  vertex of degree $n - 1$ in $H$ and all except at most five vertices of degree $n - 2$ in $H$;
* (7.12:b) $\chi'(H) \le n$: $H$ admits a proper edge colouring with colours in
  $[n] = \{0, \dots, n - 1\}$, giving distinct colours to distinct intersecting edges.

Theorem 4.5 of the paper, Vizing's theorem in the form used there, is assumed as a hypothesis: for
every graph $G$ on a finite vertex set and every natural number $D$ with $\Delta(G) \le D$, $G$
admits a proper edge colouring with $D + 1$ colours, and if moreover $D > 0$ and at most two
vertices have degree exactly $D$, then $G$ has one with $D$ colours. The paper assumes instead that
$e$ is huge and that $\{e\}$ is a difficult matching, for $n$ large; this version needs only $|e|
\ge 4$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 7.12)][kang2023efl]. -/
theorem exists_matching_or_edgeColorable (h45 : Thm45Statement) {V : Type} [Fintype V]
    [DecidableEq V] {H : Finset (Finset V)} (hH : IsLinear H) (h2 : ∀ f ∈ H, 2 ≤ #f)
    {e : Finset V} (he : e ∈ H) (he4 : 4 ≤ #e) :
    (∃ M ⊆ H, e ∈ M ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ f ∈ M, f ≠ e → #f = 2) ∧ degEq H (Fintype.card V - 1) ⊆ M.biUnion id ∧
        #(degEq H (Fintype.card V - 2) \ M.biUnion id) ≤ 5) ∨
      EdgeColorable H (Fintype.card V) := by
  have hn4 : 4 ≤ Fintype.card V := he4.trans (card_le_univ e)
  have hdegle : ∀ v, degree H v ≤ Fintype.card V - 1 := fun v => by
    have := hH.degree_add_card_filter_le h2 v
    omega
  have hWe : ∀ v ∈ e, degree H v ≠ Fintype.card V - 1 ∧ degree H v ≠ Fintype.card V - 2 :=
    fun v hv => by
      have := hH.degree_add_card_le h2 he hv
      exact ⟨by omega, by omega⟩
  have hadj : ∀ w, degree H w = Fintype.card V - 1 → ∀ y, y ≠ w →
      ({w, y} : Finset V) ∈ H := by
    intro w hw y hyw
    by_contra hy
    have h := hH.card_filter_not_mem_add_two_mul_degree_le h2 w
    have : 0 < #((univ.erase w).filter fun y => ({w, y} : Finset V) ∉ H) :=
      card_pos.2 ⟨y, mem_filter.2 ⟨mem_erase.2 ⟨hyw, mem_univ y⟩, hy⟩⟩
    omega
  have hnn : ∀ z, degree H z = Fintype.card V - 2 →
      #((univ.erase z).filter fun y => ({z, y} : Finset V) ∉ H) ≤ 2 := by
    intro z hz
    have h := hH.card_filter_not_mem_add_two_mul_degree_le h2 z
    omega
  -- a maximal matching of two-vertex edges among the vertices of degree `n - 1` or `n - 2`
  obtain ⟨M₁, hM₁P, hpd, hmax⟩ := exists_maximal_pairwiseDisjoint (H.filter fun f => #f = 2 ∧
    ∀ y ∈ f, degree H y = Fintype.card V - 1 ∨ degree H y = Fintype.card V - 2)
  have hM₁H : M₁ ⊆ H := fun f hf => (mem_filter.1 (hM₁P hf)).1
  have hM₁2 : ∀ f ∈ M₁, #f = 2 := fun f hf => (mem_filter.1 (hM₁P hf)).2.1
  have hcovW : ∀ y ∈ M₁.biUnion id,
      degree H y = Fintype.card V - 1 ∨ degree H y = Fintype.card V - 2 := by
    intro y hy
    obtain ⟨f, hf, hyf⟩ := mem_biUnion.1 hy
    exact (mem_filter.1 (hM₁P hf)).2.2 y hyf
  have hcove : Disjoint e (M₁.biUnion id) := disjoint_left.2 fun y hye hy => by
    obtain ⟨ha, hb⟩ := hWe y hye
    rcases hcovW y hy with h | h
    · exact ha h
    · exact hb h
  have hmax' : ∀ a b, a ≠ b →
      (degree H a = Fintype.card V - 1 ∨ degree H a = Fintype.card V - 2) →
      (degree H b = Fintype.card V - 1 ∨ degree H b = Fintype.card V - 2) →
      a ∉ M₁.biUnion id → b ∉ M₁.biUnion id → ({a, b} : Finset V) ∉ H := by
    intro a b hab ha hb hac hbc habH
    refine hmax {a, b} (mem_filter.2 ⟨habH, card_pair hab, fun y hy => ?_⟩)
      (insert_nonempty a {b}) (disjoint_left.2 fun y hy => ?_)
    · rcases mem_insert.1 hy with rfl | hy
      · exact ha
      · rw [mem_singleton.1 hy]
        exact hb
    · rcases mem_insert.1 hy with rfl | hy
      · exact hac
      · rw [mem_singleton.1 hy]
        exact hbc
  by_cases hA : degEq H (Fintype.card V - 1) ⊆ M₁.biUnion id
  · -- every vertex of degree `n - 1` is covered
    left
    refine exists_matching_of_insert he hM₁H hpd hM₁2 hcove hA ?_
    rcases (degEq H (Fintype.card V - 2) \ M₁.biUnion id).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h, card_empty]
      omega
    · have hz' := hz
      rw [mem_sdiff, mem_degEq] at hz'
      have hsub : (degEq H (Fintype.card V - 2) \ M₁.biUnion id).erase z ⊆
          (univ.erase z).filter fun y => ({z, y} : Finset V) ∉ H := by
        intro y hy
        rw [mem_erase, mem_sdiff, mem_degEq] at hy
        exact mem_filter.2 ⟨mem_erase.2 ⟨hy.1, mem_univ y⟩,
          hmax' z y (Ne.symm hy.1) (Or.inr hz'.1) (Or.inr hy.2.1) hz'.2 hy.2.2⟩
      have h1 := card_le_card hsub
      have h2' := hnn z hz'.1
      have h3 := card_erase_add_one hz
      omega
  · obtain ⟨w, hw, hwc⟩ := not_subset.1 hA
    rw [mem_degEq] at hw
    have hwe : w ∉ e := fun h => (hWe w h).1 hw
    have hZ : ∀ y, (degree H y = Fintype.card V - 1 ∨ degree H y = Fintype.card V - 2) →
        y ∉ M₁.biUnion id → y = w := by
      intro y hy hyc
      by_contra hyw
      exact hmax' w y (Ne.symm hyw) (Or.inl hw) hy hwc hyc (hadj w hw y hyw)
    by_cases hB1 : ∃ x, x ≠ w ∧ x ∉ e ∧ x ∉ M₁.biUnion id
    · -- an uncovered vertex `x` outside `e`: add the edge `wx`
      obtain ⟨x, hxw, hxe, hxc⟩ := hB1
      left
      have hcov : ∀ y, (degree H y = Fintype.card V - 1 ∨ degree H y = Fintype.card V - 2) →
          y ∈ (insert {w, x} M₁).biUnion id := by
        intro y hy
        rw [biUnion_insert, mem_union]
        by_cases hyc : y ∈ M₁.biUnion id
        · exact Or.inr hyc
        · left
          rw [hZ y hy hyc]
          exact mem_insert_self w {x}
      refine exists_matching_of_insert he (insert_subset (hadj w hw x hxw) hM₁H) ?_ ?_ ?_
        (fun y hy => hcov y (Or.inl (mem_degEq.1 hy))) ?_
      · rw [coe_insert]
        refine hpd.insert fun g hg _ => disjoint_left.2 fun y hy hyg => ?_
        have hyc : y ∈ M₁.biUnion id := mem_biUnion.2 ⟨g, mem_coe.1 hg, hyg⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact hwc hyc
        · rw [mem_singleton.1 hy] at hyc
          exact hxc hyc
      · intro f hf
        rcases mem_insert.1 hf with rfl | hf
        · exact card_pair (Ne.symm hxw)
        · exact hM₁2 f hf
      · rw [biUnion_insert]
        refine disjoint_union_right.2 ⟨disjoint_left.2 fun y hye hy => ?_, hcove⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact hwe hye
        · rw [mem_singleton.1 hy] at hye
          exact hxe hye
      · rw [sdiff_eq_empty_iff_subset.2 fun y hy => hcov y (Or.inr (mem_degEq.1 hy)),
          card_empty]
        omega
    · push Not at hB1
      by_cases hB2 : ∃ u, degree H u = Fintype.card V - 2
      · -- a vertex `u` of degree `n - 2` lies in an edge `uu'` of `M₁`; replace it by `wu'`
        obtain ⟨u, hu⟩ := hB2
        left
        have huw : u ≠ w := by
          rintro rfl
          omega
        have huc : u ∈ M₁.biUnion id := by
          by_contra h
          exact huw (hZ u (Or.inr hu) h)
        obtain ⟨f, hf, huf⟩ := mem_biUnion.1 huc
        obtain ⟨u', hu'u, rfl⟩ := exists_eq_pair_of_card_eq_two (hM₁2 f hf) huf
        have hu'c : u' ∈ M₁.biUnion id :=
          mem_biUnion.2 ⟨_, hf, mem_insert_of_mem (mem_singleton_self u')⟩
        have hu'w : u' ≠ w := by
          rintro rfl
          exact hwc hu'c
        have hcov : ∀ y, (degree H y = Fintype.card V - 1 ∨ degree H y = Fintype.card V - 2) →
            y ≠ u → y ∈ (insert {w, u'} (M₁.erase {u, u'})).biUnion id := by
          intro y hy hyu
          rw [biUnion_insert, mem_union]
          by_cases hyc : y ∈ M₁.biUnion id
          · obtain ⟨g, hg, hyg⟩ := mem_biUnion.1 hyc
            by_cases hgf : g = {u, u'}
            · left
              rw [hgf] at hyg
              rcases mem_insert.1 hyg with h | h
              · exact absurd h hyu
              · exact mem_insert_of_mem h
            · exact Or.inr (mem_biUnion.2 ⟨g, mem_erase.2 ⟨hgf, hg⟩, hyg⟩)
          · left
            rw [hZ y hy hyc]
            exact mem_insert_self w {u'}
        refine exists_matching_of_insert he
          (insert_subset (hadj w hw u' hu'w) ((erase_subset _ _).trans hM₁H)) ?_ ?_ ?_
          (fun y hy => hcov y (Or.inl (mem_degEq.1 hy)) fun h => by
            rw [h, mem_degEq] at hy
            omega) ?_
        · rw [coe_insert]
          refine (hpd.subset (coe_subset.2 (erase_subset _ _))).insert fun g hg _ =>
            disjoint_left.2 fun y hy hyg => ?_
          rw [mem_coe, mem_erase] at hg
          rcases mem_insert.1 hy with rfl | hy
          · exact hwc (mem_biUnion.2 ⟨g, hg.2, hyg⟩)
          · rw [mem_singleton.1 hy] at hyg
            exact hg.1 (hpd.elim hg.2 hf (Finset.not_disjoint_iff.2
              ⟨u', hyg, mem_insert_of_mem (mem_singleton_self u')⟩))
        · intro g hg
          rcases mem_insert.1 hg with rfl | hg
          · exact card_pair (Ne.symm hu'w)
          · exact hM₁2 g (mem_of_mem_erase hg)
        · rw [biUnion_insert]
          refine disjoint_union_right.2 ⟨disjoint_left.2 fun y hye hy => ?_,
            disjoint_left.2 fun y hye hy => disjoint_left.1 hcove hye ?_⟩
          · rcases mem_insert.1 hy with rfl | hy
            · exact hwe hye
            · rw [mem_singleton.1 hy] at hye
              exact disjoint_left.1 hcove hye hu'c
          · obtain ⟨g, hg, hyg⟩ := mem_biUnion.1 hy
            exact mem_biUnion.2 ⟨g, mem_of_mem_erase hg, hyg⟩
        · refine le_trans (card_le_card (t := {u}) fun y hy => ?_) (by simp)
          rw [mem_sdiff, mem_degEq] at hy
          by_contra hyu
          exact hy.2 (hcov y (Or.inr hy.1) fun h => hyu (mem_singleton.2 h))
      · -- every vertex other than `w` lies in `e` or in `V(M₁)`: colour with Vizing
        push Not at hB2
        right
        have hS : insert e M₁ ⊆ H := insert_subset he hM₁H
        have hpdS : ((insert e M₁ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
          rw [coe_insert]
          exact hpd.insert fun g hg _ =>
            Disjoint.mono_right (subset_biUnion_of_mem id (mem_coe.1 hg)) hcove
        have hG2 : ∀ f ∈ H \ insert e M₁, #f = 2 := by
          intro f hf
          rw [mem_sdiff, mem_insert, not_or] at hf
          obtain ⟨hfH, hfe, -⟩ := hf
          obtain ⟨y, hyf, hye⟩ : ∃ y ∈ f, y ∉ e := by
            by_contra! hsub
            have h1 : f ∩ e = f := inter_eq_left.2 hsub
            have h3 := hH f hfH e he hfe
            rw [h1] at h3
            have := h2 f hfH
            omega
          have hy : degree H y = Fintype.card V - 1 := by
            by_cases hyw : y = w
            · rw [hyw]
              exact hw
            · rcases hcovW y (hB1 y hyw hye) with h | h
              · exact h
              · exact absurd h (hB2 y)
          exact hH.card_eq_two_of_degree_eq h2 hy hfH hyf
        have hdegG : ∀ v, degree (H \ insert e M₁) v ≤ degree H v := fun v =>
          card_le_card (filter_subset_filter _ sdiff_subset)
        have hdegS : ∀ v, ∀ g ∈ insert e M₁, v ∈ g →
            degree (H \ insert e M₁) v + 1 ≤ degree H v := by
          intro v g hg hvg
          have hgN : g ∈ H.filter fun f => v ∈ f := mem_filter.2 ⟨hS hg, hvg⟩
          have h1 : (H \ insert e M₁).filter (fun f => v ∈ f) ⊆
              (H.filter fun f => v ∈ f).erase g := by
            intro f hf
            rw [mem_filter, mem_sdiff] at hf
            exact mem_erase.2 ⟨fun hfg => hf.1.2 (hfg ▸ hg), mem_filter.2 ⟨hf.1.1, hf.2⟩⟩
          have h2' := card_le_card h1
          rw [card_erase_of_mem hgN] at h2'
          have h3 : 0 < degree H v := card_pos.2 ⟨g, hgN⟩
          unfold degree at h3 ⊢
          omega
        have hone : (univ.filter fun v => degree (H \ insert e M₁) v = Fintype.card V - 1) ⊆
            {w} := by
          intro v hv
          rw [mem_filter] at hv
          rw [mem_singleton]
          by_contra hvw
          have : ∃ g ∈ insert e M₁, v ∈ g := by
            by_cases hve : v ∈ e
            · exact ⟨e, mem_insert_self e M₁, hve⟩
            · obtain ⟨g, hg, hvg⟩ := mem_biUnion.1 (hB1 v hvw hve)
              exact ⟨g, mem_insert_of_mem hg, hvg⟩
          obtain ⟨g, hg, hvg⟩ := this
          have := hdegS v g hg hvg
          have := hdegle v
          omega
        obtain ⟨-, hcol⟩ := h45 V (H \ insert e M₁) hG2 (Fintype.card V - 1)
          fun v => (hdegG v).trans (hdegle v)
        obtain ⟨c', hc'⟩ := hcol (by omega) ((card_le_card hone).trans (by simp))
        refine ⟨fun f => if f ∈ insert e M₁ then ⟨Fintype.card V - 1, by omega⟩
          else Fin.castLE (by omega) (c' f), ?_⟩
        intro f hf g hg hfg hint
        obtain ⟨x, hx⟩ := hint
        rw [mem_inter] at hx
        simp only [ne_eq]
        split_ifs with hfS hgS hgS
        · exact absurd (hpdS.elim hfS hgS (Finset.not_disjoint_iff.2 ⟨x, hx.1, hx.2⟩)) hfg
        · intro h
          have h1 : Fintype.card V - 1 = (c' g).val := congrArg Fin.val h
          have := (c' g).isLt
          omega
        · intro h
          have h1 : (c' f).val = Fintype.card V - 1 := congrArg Fin.val h
          have := (c' f).isLt
          omega
        · intro h
          exact hc' f (mem_sdiff.2 ⟨hf, hfS⟩) g (mem_sdiff.2 ⟨hg, hgS⟩) hfg
            ⟨x, mem_inter.2 hx⟩ (Fin.castLE_injective _ h)

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.12.** A difficult huge edge. For all sufficiently
small $\beta > 0$ and all sufficiently large $n$ (depending on $\beta$), the following holds; this
is the paper's hierarchy $0 < 1/n_0 \ll \beta \ll 1$. Let $V$ be a finite vertex set with $n = |V|$
and let $H$ be a linear hypergraph on $V$ (a set of subsets of $V$, any two distinct ones sharing at
most one vertex) whose edges all have at least two vertices, that is, with no singleton edge (and no
empty edge). Let $e \in H$ be huge: $|e| \ge \beta n / 4$. Then one or more of the following hold:

* (7.12:a) there is a set $M \subseteq H$ of pairwise disjoint edges with $e \in M$, every other
  edge of $M$ having exactly two vertices, such that $V(M) = \bigcup_{f \in M} f$ contains every
  vertex of degree $n - 1$ in $H$ and all except at most five vertices of degree $n - 2$ in $H$;
* (7.12:b) $\chi'(H) \le n$: $H$ admits a proper edge colouring with colours in
  $[n] = \{0, \dots, n - 1\}$, giving distinct colours to distinct intersecting edges.

Theorem 4.5 of the paper, Vizing's theorem in the form used there, is assumed as a hypothesis: for
every graph $G$ on a finite vertex set and every natural number $D$ with $\Delta(G) \le D$, $G$
admits a proper edge colouring with $D + 1$ colours, and if moreover $D > 0$ and at most two
vertices have degree exactly $D$, then $G$ has one with $D$ colours. The paper also assumes that
$\{e\}$ is a difficult matching; this hypothesis is dropped (a strengthening).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 7.12)][kang2023efl]. -/
theorem lemma_7_12 (h45 : Thm45Statement) : Lemma712Statement := by
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun β hβ => ?_
  rw [Set.mem_Ioi] at hβ
  refine Filter.eventually_atTop.2 ⟨⌈16 / β⌉₊, fun n hn => ?_⟩
  intro V _ _ hV H hH h2 e he heβ
  subst hV
  have h16 : 16 / β ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hβ] at h16
  have he4 : 4 ≤ #e := by
    have : (4 : ℝ) ≤ #e := by linarith
    exact_mod_cast this
  exact exists_matching_or_edgeColorable h45 hH h2 he he4

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
