/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.ClassOne
public import MathlibExt.Combinatorics.SimpleGraph.HallTutteMatchings
public import MathlibExt.Combinatorics.SimpleGraph.ForbiddenListEdgeColoring

/-!
# Matching and list-colouring statements from the proved graph results

This file derives the statements of Observations 7.8, 7.9 and 9.1 and Lemma 9.2 of D. Y. Kang,
T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*,
Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), where graphs are sets of two-element
vertex sets, from the results proved for relations and `SimpleGraph`s in
`SimpleGraph.HallTutteMatchings` and `SimpleGraph.ForbiddenListEdgeColoring`.

`Lemma92Statement` assumes a nonempty colour type, since the colouring is a total map
`Finset V → κ`.

## Main results

* `obs_7_8 : Obs78Statement`, `obs_7_9 : Obs79Statement`, `obs_9_1 : Obs91Statement`.
* `lemma_9_2 : Lemma92Statement`, from `lemma_9_2_of_nonempty`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

section Bipartite

variable {W : Type*} [DecidableEq W]

/-- A two-element set containing $u$ is $\{u, v\}$ for some $v \ne u$. -/
private theorem exists_eq_pair_of_card_eq_two {e : Finset W} {u : W} (he : e.card = 2)
    (hu : u ∈ e) :
    ∃ v, v ≠ u ∧ e = {u, v} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨y, hxy.symm, rfl⟩
  · rw [mem_singleton] at hu
    subst hu
    exact ⟨x, hxy, pair_comm _ _⟩

/-- **Left degrees of a bipartite graph.** If every edge of $G$ is $\{a, b\}$ with $a \in A$,
$b \in B$, where $A, B$ are disjoint, then every $a \in A$ has
$d_G(a) \le |\{b \in B : \{a, b\} \in G\}|$. -/
private theorem degree_le_card_filter_left (G : Finset (Finset W)) (A B : Finset W)
    (hAB : Disjoint A B) (hG : ∀ e ∈ G, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) {a : W} (ha : a ∈ A) :
    degree G a ≤ (B.filter fun b => ({a, b} : Finset W) ∈ G).card := by
  unfold degree
  refine (card_le_card fun e he => ?_).trans
    (card_image_le (s := B.filter fun b => ({a, b} : Finset W) ∈ G) (f := fun b => {a, b}))
  rw [mem_filter] at he
  obtain ⟨a', ha', b, hb, rfl⟩ := hG e he.1
  rcases mem_insert.1 he.2 with h | h
  · subst h
    exact mem_image.2 ⟨b, mem_filter.2 ⟨hb, he.1⟩, rfl⟩
  · rw [mem_singleton] at h
    subst h
    exact absurd hb (disjoint_left.1 hAB ha)

/-- **Right degrees of a bipartite graph.** If every edge of $G$ is $\{a, b\}$ with $a \in A$,
$b \in B$, where $A, B$ are disjoint, then every $b \in B$ has
$d_G(b) \le |\{a \in A : \{a, b\} \in G\}|$. -/
private theorem degree_le_card_filter_right (G : Finset (Finset W)) (A B : Finset W)
    (hAB : Disjoint A B) (hG : ∀ e ∈ G, ∃ a ∈ A, ∃ b ∈ B, e = {a, b}) {b : W} (hb : b ∈ B) :
    degree G b ≤ (A.filter fun a => ({a, b} : Finset W) ∈ G).card := by
  unfold degree
  refine (card_le_card fun e he => ?_).trans
    (card_image_le (s := A.filter fun a => ({a, b} : Finset W) ∈ G) (f := fun a => {a, b}))
  rw [mem_filter] at he
  obtain ⟨a, ha, b', hb', rfl⟩ := hG e he.1
  rcases mem_insert.1 he.2 with h | h
  · subst h
    exact absurd hb (disjoint_left.1 hAB ha)
  · rw [mem_singleton] at h
    subst h
    exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, he.1⟩, rfl⟩

/-- **A matching from an injection.** If $A, B$ are disjoint and $f : A \to B$ is injective
with $\{a, f(a)\} \in G$ for every $a \in A$, then $G$ has a matching covering $A$. -/
private theorem exists_matching_of_injective (A B : Finset W) (G : Finset (Finset W))
    (hAB : Disjoint A B) (f : A → W) (hf : Function.Injective f)
    (hfB : ∀ a, f a ∈ B ∧ ({a.1, f a} : Finset W) ∈ G) :
    ∃ M ⊆ G, (M : Set (Finset W)).PairwiseDisjoint id ∧ A ⊆ M.biUnion id := by
  refine ⟨A.attach.image fun a => {a.1, f a}, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, -, rfl⟩ := mem_image.1 he
    exact (hfB a).2
  · intro e he e' he' hne
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
    obtain ⟨a', -, rfl⟩ := mem_image.1 (mem_coe.1 he')
    have haa : a ≠ a' := fun h => hne (h ▸ rfl)
    have hva : a.1 ≠ a'.1 := fun h => haa (Subtype.ext h)
    have hfa : f a ≠ f a' := hf.ne haa
    have h1 : a.1 ≠ f a' := fun h => disjoint_left.1 hAB a.2 (h ▸ (hfB a').1)
    have h2 : f a ≠ a'.1 := fun h => disjoint_left.1 hAB a'.2 (h ▸ (hfB a).1)
    rw [Function.onFun, id, id, disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    exacts [hva h, h1 h, h2 h, hfa h]
  · intro v hv
    exact mem_biUnion.2 ⟨{v, f ⟨v, hv⟩}, mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩,
      mem_insert_self _ _⟩

end Bipartite

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 9.1.** Let $A, B$ be disjoint subsets of a finite
set and let $G$ be a bipartite graph with parts $A$ and $B$ (every edge is $\{a, b\}$ with $a \in
A$, $b \in B$). Let $\delta_A, \delta_B \in \mathbb N$ with $d_G(a) \ge \delta_A$ for every $a \in
A$ and $d_G(b) \ge \delta_B$ for every $b \in B$. If $|A| \le |B|$ and $\delta_A + \delta_B \ge
|A|$, then $G$ has a matching (a set of pairwise disjoint edges) covering $A$. The paper takes
$\delta_A$ and $\delta_B$ to be the least degrees in $A$ and in $B$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.1)][kang2023efl]. -/
theorem obs_9_1 : Obs91Statement := by
  intro W _ _ A B G hAB hG dA dB hA hB hcard hd
  obtain ⟨f, hf, hfB⟩ := Matching.exists_injective_of_le_add_minDegree
    (fun a b => ({a, b} : Finset W) ∈ G) A B dA dB
    (fun a ha => (hA a ha).trans (degree_le_card_filter_left G A B hAB hG ha))
    (fun b hb => (hB b hb).trans (degree_le_card_filter_right G A B hAB hG hb)) hcard hd
  exact exists_matching_of_injective A B G hAB f hf hfB

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.8.** Let $\rho \in (0, 1]$. There is $\xi_0 > 0$
such that for every $\xi \in (0, \xi_0)$ the following holds. Let $A, B$ be disjoint subsets of a
finite set and let $G$ be a bipartite graph with parts $A$ and $B$ (every edge is $\{a, b\}$ with $a
\in A$, $b \in B$) that is upper $(\rho, \xi)$-regular on $A \cup B$: $e_G(S, T) \le (\rho +
\xi)|S||T|$ for all disjoint $S, T \subseteq A \cup B$ with $|S|, |T| \ge \xi |A \cup B|$, where
$e_G(S, T)$ is the number of pairs $(x, y) \in S \times T$ with $\{x, y\} \in G$. If $|A \cup B| \le
\rho |A| / \xi$ and every $v \in A$ has $d_G(v) \ge 2 \rho |A|$, then $G$ has a matching (a set of
pairwise disjoint edges) covering $A$. (The paper's hierarchy is $0 < \xi \ll \rho \le 1$.) The
proof shows that every $\xi \in (0, \rho)$ works.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.8)][kang2023efl]. -/
theorem obs_7_8 : Obs78Statement := by
  intro ρ hρ
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hρ.1).filter_mono nhdsWithin_le_nhds] with ξ hξ0 hξρ
  intro W _ _ A B G hAB hG hreg hsize hdeg
  have hξ : (0 : ℝ) < ξ := hξ0
  have hcardAB : (((A ∪ B).card : ℕ) : ℝ) = A.card + B.card := by
    rw [card_union_of_disjoint hAB]
    push_cast
    ring
  have hsz : ξ * (A.card + B.card) ≤ ρ * A.card := by
    have := (le_div_iff₀ hξ).1 hsize
    rw [← hcardAB]
    linarith
  have hdg : ∀ a ∈ A, 2 * ρ * A.card ≤
      ((B.filter fun b => ({a, b} : Finset W) ∈ G).card : ℝ) := fun a ha =>
    (hdeg a ha).trans (by exact_mod_cast degree_le_card_filter_left G A B hAB hG ha)
  have hrg : ∀ S ⊆ A, ∀ T ⊆ B, ξ * (A.card + B.card) ≤ S.card →
      ξ * (A.card + B.card) ≤ T.card →
      ((Rel.interedges (fun a b => ({a, b} : Finset W) ∈ G) S T).card : ℝ) ≤
        (ρ + ξ) * S.card * T.card := by
    intro S hS T hT hSξ hTξ
    rw [← hcardAB] at hSξ hTξ
    exact hreg S (hS.trans subset_union_left) T (hT.trans subset_union_right)
      (disjoint_of_subset_left hS (disjoint_of_subset_right hT hAB)) hSξ hTξ
  obtain ⟨f, hf, hfB⟩ := Matching.exists_injective_of_isUpperRegular
    (fun a b => ({a, b} : Finset W) ∈ G) A B ρ ξ hξ.le hξρ hsz hdg hrg
  exact exists_matching_of_injective A B G hAB f hf hfB

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Observation 7.9.** Let $\rho \in (0, 1]$. There is $\xi_0 > 0$
such that for every $\xi \in (0, \xi_0)$ there is $m_0$ such that for every even $m \ge m_0$ the
following holds. Let $X$ be a set of $m$ elements of a finite set and let $G$ be a graph on $X$ (a
set of two-element subsets of $X$) that is upper $(\rho, \xi)$-regular on $X$: $e_G(S, T) \le
(\rho + \xi)|S||T|$ for all disjoint $S, T \subseteq X$ with $|S|, |T| \ge \xi m$, where $e_G(S, T)$
is the number of pairs $(x, y) \in S \times T$ with $\{x, y\} \in G$. If every $v \in X$ has $d_G(v)
\ge 3 \rho m / 4$, then $G$ has a perfect matching: a set of pairwise disjoint edges covering $X$.
(The paper's hierarchy is $0 < 1/m \ll \xi \ll \rho \le 1$.) The proof shows that every $\xi \in (0,
\rho/12)$ and every even $m \ge 64/\rho^2$ work.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.9)][kang2023efl]. -/
theorem obs_7_9 : Obs79Statement := by
  intro ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < ρ / 12 by positivity)).filter_mono nhdsWithin_le_nhds]
    with ξ hξ0 hξρ
  filter_upwards [eventually_ge_atTop ⌈64 / ρ ^ 2⌉₊] with m hm W _ _ X G hX heven hGX hreg hdeg
  classical
  have hξ : (0 : ℝ) < ξ := hξ0
  let Gs : SimpleGraph X := SimpleGraph.fromRel fun x y => ({x.1, y.1} : Finset W) ∈ G
  have hadj : ∀ x y : X, Gs.Adj x y ↔ x ≠ y ∧ ({x.1, y.1} : Finset W) ∈ G := by
    intro x y
    simp only [Gs, SimpleGraph.fromRel_adj, pair_comm (y : W) x, or_self]
  have hcardX : Fintype.card X = m := by simp [hX]
  have hdegle : ∀ v : X, degree G v.1 ≤ Gs.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold degree
    refine (card_le_card fun e he => ?_).trans
      (card_image_le (s := Gs.neighborFinset v) (f := fun y : X => ({v.1, y.1} : Finset W)))
    rw [mem_filter] at he
    obtain ⟨heG, hve⟩ := he
    obtain ⟨u, huv, rfl⟩ := exists_eq_pair_of_card_eq_two (hGX _ heG).1 hve
    have huX : u ∈ X := (hGX _ heG).2 (mem_insert_of_mem (mem_singleton_self u))
    refine mem_image.2 ⟨⟨u, huX⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, hadj]
    exact ⟨fun h => huv (congrArg Subtype.val h).symm, heG⟩
  have hm' : (64 : ℝ) ≤ ρ ^ 2 * Fintype.card X := by
    rw [hcardX]
    have h1 : 64 / ρ ^ 2 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hev' : Even (Fintype.card X) := by
    rwa [hcardX]
  have hdeg' : ∀ v, 3 * ρ * Fintype.card X / 4 ≤ (Gs.degree v : ℝ) := by
    intro v
    rw [hcardX]
    exact (hdeg v.1 v.2).trans (by exact_mod_cast hdegle v)
  have hreg' : ∀ S T : Finset X, Disjoint S T → ξ * Fintype.card X ≤ S.card →
      ξ * Fintype.card X ≤ T.card →
      ((Gs.interedges S T).card : ℝ) ≤ (ρ + ξ) * S.card * T.card := by
    intro S T hST hS hT
    rw [hcardX] at hS hT
    have hS' : S.map (Function.Embedding.subtype _) ⊆ X := fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    have hT' : T.map (Function.Embedding.subtype _) ⊆ X := fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    have h := hreg _ hS' _ hT' ((Finset.disjoint_map _).2 hST) (by rw [card_map, hX]; exact hS)
      (by rw [card_map, hX]; exact hT)
    rw [card_map, card_map] at h
    refine le_trans ?_ h
    have hle : (Gs.interedges S T).card ≤
        eBetween G (S.map (Function.Embedding.subtype _))
          (T.map (Function.Embedding.subtype _)) := by
      refine card_le_card_of_injOn (fun q : X × X => (q.1.1, q.2.1)) ?_ ?_
      · intro q hq
        rw [mem_coe, SimpleGraph.mem_interedges_iff] at hq
        rw [mem_coe, mem_filter, mem_product]
        exact ⟨⟨mem_map_of_mem _ hq.1, mem_map_of_mem _ hq.2.1⟩, ((hadj _ _).1 hq.2.2).2⟩
      · intro q _ q' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    exact_mod_cast hle
  obtain ⟨M, hM⟩ := Matching.exists_isPerfectMatching_of_isUpperRegular Gs ρ ξ hξ (by linarith)
    hm' hev' hdeg' hreg'
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  have hM' : ∀ v, ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w := hM
  choose p hp hpu using hM'
  have hpp : ∀ v, p (p v) = v := fun v => (hpu (p v) v (hp v).symm).symm
  have hedge : ∀ u x : X, (x = u ∨ x = p u) →
      ({u.1, (p u).1} : Finset W) = {x.1, (p x).1} := by
    rintro u x (rfl | rfl)
    · rfl
    · rw [hpp, pair_comm]
  refine ⟨(univ : Finset X).image fun v => ({v.1, (p v).1} : Finset W), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, -, rfl⟩ := mem_image.1 he
    exact ((hadj _ _).1 (M.adj_sub (hp v))).2
  · intro e he e' he' hne
    obtain ⟨u, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
    obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_coe.1 he')
    rw [Function.onFun, id, id, disjoint_left]
    intro z hz hz'
    simp only [mem_insert, mem_singleton] at hz hz'
    obtain ⟨x, hxz, hxu⟩ : ∃ x : X, z = x.1 ∧ (x = u ∨ x = p u) := by
      rcases hz with h | h
      · exact ⟨u, h, Or.inl rfl⟩
      · exact ⟨p u, h, Or.inr rfl⟩
    have hxv : x = v ∨ x = p v := by
      rcases hz' with h | h
      · exact Or.inl (Subtype.ext (hxz.symm.trans h))
      · exact Or.inr (Subtype.ext (hxz.symm.trans h))
    exact hne ((hedge u x hxu).trans (hedge v x hxv).symm)
  · intro v hv
    exact mem_biUnion.2 ⟨_, mem_image.2 ⟨⟨v, hv⟩, mem_univ _, rfl⟩, mem_insert_self _ _⟩

/-- **Edge colourings avoiding forbidden colours** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma 9.2). Let
$\delta \in (0, 1)$, let $G$ be a graph on a finite vertex set $V$ (a set of two-element subsets of
$V$) with $n = |V|$, let $C$ be a finite set of colours, taken from a nonempty set, with $|C| \ge 7
\delta n$, and for every vertex $w$ let $C_w \subseteq C$, such that (i) $d_G(w) \le |C| - |C_w|$
for every vertex $w$; (ii) some $U \subseteq V$ with $|U| \le \delta n$ meets every edge of $G$;
(iii) $|C_w| \le \delta n$ for every vertex $w$; and (iv) every $c \in C$ lies in $C_w$ for at most
$\delta n$ vertices $w$. Then $G$ has a proper edge colouring $\varphi$ (distinct edges sharing a
vertex get distinct colours) with $\varphi(e) \in C$ for every edge $e$ and $\varphi(uv) \notin C_u
\cup C_v$ for every edge $uv$. The colours are taken from a nonempty set because a colouring here
assigns a colour to every subset of $V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 9.2)][kang2023efl]. -/
theorem lemma_9_2_of_nonempty (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (V : Type) [Fintype V]
    [DecidableEq V] (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2) (κ : Type)
    [DecidableEq κ] [Nonempty κ] (C : Finset κ) (hC : 7 * δ * Fintype.card V ≤ (C.card : ℝ))
    (Cw : V → Finset κ) (hCw : ∀ w, Cw w ⊆ C) (h1 : ∀ w, degree G w + (Cw w).card ≤ C.card)
    (hU : ∃ U : Finset V, (U.card : ℝ) ≤ δ * Fintype.card V ∧ ∀ e ∈ G, (e ∩ U).Nonempty)
    (h3 : ∀ w, ((Cw w).card : ℝ) ≤ δ * Fintype.card V)
    (h4 : ∀ c ∈ C, ((univ.filter fun w => c ∈ Cw w).card : ℝ) ≤ δ * Fintype.card V) :
    ∃ φ : Finset V → κ, IsProperEdgeColoring G φ ∧ ∀ e ∈ G, φ e ∈ C ∧ ∀ w ∈ e, φ e ∉ Cw w := by
  obtain ⟨U, hUc, hcov⟩ := hU
  refine exists_isProperEdgeColoring_avoiding_lists δ G hG C hC Cw h1 U hUc hcov h3 fun c => ?_
  by_cases hc : c ∈ C
  · exact h4 c hc
  · have : (univ.filter fun w => c ∈ Cw w) = ∅ :=
      filter_eq_empty_iff.2 fun w _ hw => hc (hCw w hw)
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg hδ.1.le (Nat.cast_nonneg _)

/-- **Edge colourings avoiding forbidden colours** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma 9.2). Let
$\delta \in (0, 1)$, let $G$ be a graph on a finite vertex set $V$ (a set of two-element subsets of
$V$) with $n = |V|$, let $C$ be a finite set of colours, taken from a nonempty set, with $|C| \ge 7
\delta n$, and for every vertex $w$ let $C_w \subseteq C$, such that (i) $d_G(w) \le |C| - |C_w|$
for every vertex $w$; (ii) some $U \subseteq V$ with $|U| \le \delta n$ meets every edge of $G$;
(iii) $|C_w| \le \delta n$ for every vertex $w$; and (iv) every $c \in C$ lies in $C_w$ for at most
$\delta n$ vertices $w$. Then $G$ has a proper edge colouring $\varphi$ (distinct edges sharing a
vertex get distinct colours) with $\varphi(e) \in C$ for every edge $e$ and $\varphi(uv) \notin C_u
\cup C_v$ for every edge $uv$. The colours are taken from a nonempty set because a colouring here
assigns a colour to every subset of $V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 9.2)][kang2023efl]. -/
theorem lemma_9_2 : Lemma92Statement :=
  fun δ hδ V _ _ G hG κ _ _ C hC Cw hCw h1 hU h3 h4 =>
    lemma_9_2_of_nonempty δ hδ V G hG κ C hC Cw hCw h1 hU h3 h4

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
