/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.LargeEdges
public import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges

/-!
# Section 5 statements from the proved large-edge results

This file derives the `Prop`-valued statements of Section 5 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), from the results proved in `LinearHypergraph.LargeEdges`.

`Obs52Statement`, `Prop53Statement` and `Prop54Statement` assume at least one vertex; they
follow from `obs_5_2_of_pos`, `prop_5_3_of_pos` and `prop_5_4_of_pos`, which do not need
linearity.

## Main results

* `lemma_5_1 : Lemma51Statement`.
* `prop_5_5 : Prop55Statement`, through
  `card_commonNeighbors_add_two_le_of_le_card`, Proposition 5.5 for a general $\delta$.
* `obs_5_2 : Obs52Statement`, `prop_5_3 : Prop53Statement`,
  `prop_5_4 : Prop54Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Common neighbours.** For edges $e, f$ of $H$, the common neighbours of $e$ and $f$ form
the set $N_H(e) \cap N_H(f)$. -/
private theorem commonNeighbors_eq_inter_nbrs {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (e f : Finset V) : commonNeighbors H e f = nbrs H e ∩ nbrs H f := by
  ext g
  simp only [commonNeighbors, nbrs, mem_filter, mem_inter]
  tauto

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 5.1.** There is $\delta_0 > 0$ such that for every
$\delta \in (0, \delta_0)$ there is $n_0$ with the following property for every $n \ge n_0$. If $H$
is a linear hypergraph on a finite vertex set $V$ with $|V| = n$ (any two distinct edges share at
most one vertex) and every edge $e \in H$ has $|e| \ge (1 - \delta)\sqrt n$, then $H$ has a proper
edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get
distinct colours) in which every colour is used on at most two edges of $H$. (The paper's
hierarchy is $0 < 1/n_0 \ll \delta \ll 1$.) The proof shows that $\delta_0 = 1/1000$ and
$n_0 = 10^{14}$ suffice.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 5.1)][kang2023efl]. -/
theorem lemma_5_1 : Lemma51Statement := by
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 / 1000 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with δ hδ
  filter_upwards [eventually_ge_atTop (10 ^ 14)] with n hn V _ _ hV H hH hsize
  subst hV
  refine exists_coloring_of_forall_sqrt_le_card_aux hn rfl hH fun e he => ?_
  calc (1 - 1 / 1000 : ℝ) * Real.sqrt (Fintype.card V)
      ≤ (1 - δ) * Real.sqrt (Fintype.card V) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ ≤ #e := hsize e he

/-- **Disjoint pairs of edges give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus,
Observation 5.2). Let $H$ be a hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$. Let $P$
be a set of ordered pairs $(e, f)$ of distinct disjoint edges of $H$ whose $2|P|$ entries are
pairwise distinct, with $|P| = \max(|H| - n, 0)$. Then $H$ has a proper edge colouring $c$ with
colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get distinct colours) in which
every colour is used on at most two edges of $H$. In the paper's terms, $P$ is a matching of
size $e(H) - n$ in the complement of the line graph of $H$; the paper does not assume $n \ge 1$.
Linearity of $H$ is not needed.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 5.2)][kang2023efl]. -/
theorem obs_5_2_of_pos (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hV : 0 < Fintype.card V) (P : Finset (Finset V × Finset V))
    (hP : ∀ p ∈ P, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2 ∧ Disjoint p.1 p.2)
    (hPc : (P.image Prod.fst ∪ P.image Prod.snd).card = 2 * P.card)
    (ht : P.card = H.card - Fintype.card V) :
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2 := by
  classical
  have hMle : #(P.image Prod.fst) ≤ #P := card_image_le
  have hNle : #(P.image Prod.snd) ≤ #P := card_image_le
  have hun := card_union_add_card_inter (P.image Prod.fst) (P.image Prod.snd)
  have hMP : #(P.image Prod.fst) = #P := by omega
  have hNP : #(P.image Prod.snd) = #P := by omega
  have hdisj : Disjoint (P.image Prod.fst) (P.image Prod.snd) :=
    disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega))
  have hsnd : Set.InjOn Prod.snd (P : Set (Finset V × Finset V)) := card_image_iff.1 hNP
  have hex : ∀ e ∈ P.image Prod.fst, ∃ p ∈ P, p.1 = e := fun e he => mem_image.1 he
  choose! q hqP hq using hex
  refine exists_coloring_of_matching hV H (P.image Prod.fst) (fun e => (q e).2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact (hP p hp).1
  · intro e he
    exact mem_sdiff.2 ⟨(hP _ (hqP e he)).2.1,
      fun hm => disjoint_left.1 hdisj hm (mem_image_of_mem _ (hqP e he))⟩
  · intro e he e' he' h
    have he1 := mem_coe.1 he
    have he2 := mem_coe.1 he'
    have := hsnd (mem_coe.2 (hqP e he1)) (mem_coe.2 (hqP e' he2)) h
    calc e = (q e).1 := (hq e he1).symm
      _ = (q e').1 := by rw [this]
      _ = e' := hq e' he2
  · intro e he
    have := (hP _ (hqP e he)).2.2.2
    rwa [hq e he] at this
  · omega

/-- **Useful pairs give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.3). Let
$H$ be a hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$, and let $t = \max(|H| - n, 0)$.
Let $a_1, \dots, a_t, b_1, \dots, b_t$ be $2t$ distinct edges of $H$, any two of which intersect,
such that $\{a_i, b_i\}$ is useful for every $i$; here $N_H(e)$ denotes the set of edges $g \in H$
with $g \ne e$ and $g \cap e \ne \emptyset$, and a pair $\{e, f\}$ is useful if $e, f \in H$, $e \ne
f$, $e \cap f \ne \emptyset$ and $|N_H(e) \cap N_H(f)| \le n - 2$. Then $H$ has a proper edge
colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get
distinct colours) in which every colour is used on at most two edges of $H$. The paper does not
assume $n \ge 1$. Linearity of $H$ is not needed.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.3)][kang2023efl]. -/
theorem prop_5_3_of_pos (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hV : 0 < Fintype.card V) (a b : Fin (H.card - Fintype.card V) → Finset V)
    (hinj : Function.Injective (Sum.elim a b)) (hmem : ∀ x, Sum.elim a b x ∈ H)
    (hint : ∀ x y, x ≠ y → (Sum.elim a b x ∩ Sum.elim a b y).Nonempty)
    (huse : ∀ i, IsUsefulPair H (a i) (b i)) :
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2 := by
  classical
  by_cases hle : H.card ≤ Fintype.card V
  · exact exists_coloring_of_matching hV H ∅ id (empty_subset _) (by simp) (by simp) (by simp)
      (by simpa using hle)
  refine exists_coloring_of_pairs hV H ((univ : Finset _).image (Sum.elim a b)) ?_ ?_
    (by omega) a b ?_ ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    exact hmem x
  · intro e he f hf hef
    obtain ⟨x, -, rfl⟩ := mem_image.1 he
    obtain ⟨y, -, rfl⟩ := mem_image.1 hf
    exact hint x y fun h => hef (congrArg _ h)
  · exact fun i => mem_image.2 ⟨Sum.inl i, mem_univ _, rfl⟩
  · exact fun i => mem_image.2 ⟨Sum.inr i, mem_univ _, rfl⟩
  · exact fun i j h => Sum.inl_injective (@hinj (Sum.inl i) (Sum.inl j) h)
  · exact fun i j h => Sum.inr_injective (@hinj (Sum.inr i) (Sum.inr j) h)
  · exact fun i j h => Sum.inl_ne_inr (@hinj (Sum.inl i) (Sum.inr j) h)
  · intro i
    have := (huse i).2.2.2.2
    rwa [← commonNeighbors_eq_inter_nbrs] at this

/-- **Useful pairs inside a large part give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus,
Proposition 5.4). Let $H$ be a hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$, and let
$H = A \cup B$ with $A \cap B = \emptyset$ and $|A| + |B| - n \le |A|/4$ (in real arithmetic). If
every pair $\{e, f\}$ of distinct intersecting edges $e, f \in A$ is useful, where $N_H(e)$ denotes
the set of edges $g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$, and a pair $\{e, f\}$ is
useful if $e, f \in H$, $e \ne f$, $e \cap f \ne \emptyset$ and $|N_H(e) \cap N_H(f)| \le n - 2$,
then $H$ has a proper edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ (distinct edges
sharing a vertex get distinct colours) in which every colour is used on at most two edges of
$H$. The paper does not assume $n \ge 1$. Linearity of $H$ is not needed.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.4)][kang2023efl]. -/
theorem prop_5_4_of_pos (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (hV : 0 < Fintype.card V) (A B : Finset (Finset V)) (hAB : A ∪ B = H) (hdisj : Disjoint A B)
    (hsize : (A.card : ℝ) + B.card - Fintype.card V ≤ A.card / 4)
    (huse : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → (e ∩ f).Nonempty → IsUsefulPair H e f) :
    ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H c ∧
      ∀ i, (colorClass H c i).card ≤ 2 := by
  classical
  have hHc : #H = #A + #B := by rw [← hAB, card_union_of_disjoint hdisj]
  have h4 : 4 * #H ≤ 4 * Fintype.card V + #A := by
    have : (4 * #H : ℝ) ≤ 4 * Fintype.card V + #A := by
      rw [hHc]
      push_cast
      linarith
    exact_mod_cast this
  refine exists_coloring_of_clique_pairs hV H fun R hRH hRcl hRbig => ?_
  have hRA : #R ≤ #(R ∩ A) + #B := by
    refine (card_le_card fun e he => ?_).trans (card_union_le (R ∩ A) B)
    have := hRH he
    rw [← hAB, mem_union] at this
    rcases this with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨he, h⟩)
    · exact mem_union_right _ h
  have hRle : #R ≤ #H := card_le_card hRH
  obtain ⟨x, y, hx, hy, hxi, hyi, hxy, hP⟩ := exists_pairs_of_forall
    (fun e f => #(commonNeighbors H e f) + 2 ≤ Fintype.card V) (R ∩ A)
    (#H - Fintype.card V) fun S hS hSbig => by
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < #S by omega)
      have hu' := mem_inter.1 (hS hu)
      have hv' := mem_inter.1 (hS hv)
      refine ⟨u, hu, v, hv, huv, ?_⟩
      have := (huse u hu'.2 v hv'.2 huv (hRcl u hu'.1 v hv'.1 huv)).2.2.2.2
      rwa [← commonNeighbors_eq_inter_nbrs] at this
  exact ⟨x, y, fun i => (mem_inter.1 (hx i)).1, fun i => (mem_inter.1 (hy i)).1, hxi, hyi, hxy,
    hP⟩

/-- **Disjoint pairs of edges give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus,
Observation 5.2). Let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$.
Let $P$ be a set of ordered pairs $(e, f)$ of distinct disjoint edges of $H$ whose $2|P|$ entries
are pairwise distinct, with $|P| = \max(|H| - n, 0)$. Then $H$ has a proper edge colouring $c$ with
colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get distinct colours) in which
every colour is used on at most two edges of $H$. In the paper's terms, $P$ is a matching of
size $e(H) - n$ in the complement of the line graph of $H$; the paper does not assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 5.2)][kang2023efl]. -/
theorem obs_5_2 : Obs52Statement :=
  fun V _ _ H _ hV P hP hPc ht => obs_5_2_of_pos V H hV P hP hPc ht

/-- **Useful pairs give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.3). Let
$H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$, and let $t = \max(|H| -
n, 0)$. Let $a_1, \dots, a_t, b_1, \dots, b_t$ be $2t$ distinct edges of $H$, any two of which
intersect, such that $\{a_i, b_i\}$ is useful for every $i$; here $N_H(e)$ denotes the set of edges
$g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$, and a pair $\{e, f\}$ is useful if $e, f \in
H$, $e \ne f$, $e \cap f \ne \emptyset$ and $|N_H(e) \cap N_H(f)| \le n - 2$. Then $H$ has a proper
edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$ (distinct edges sharing a vertex get
distinct colours) in which every colour is used on at most two edges of $H$. The paper does not
assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.3)][kang2023efl]. -/
theorem prop_5_3 : Prop53Statement :=
  fun V _ _ H _ hV a b hinj hmem hint huse => prop_5_3_of_pos V H hV a b hinj hmem hint huse

/-- **Useful pairs inside a large part give an $n$-colouring** (Kang–Kelly–Kühn–Methuku–Osthus,
Proposition 5.4). Let $H$ be a linear hypergraph on a finite vertex set $V$ with $n = |V| \ge 1$,
and let $H = A \cup B$ with $A \cap B = \emptyset$ and $|A| + |B| - n \le |A|/4$ (in real
arithmetic). If every pair $\{e, f\}$ of distinct intersecting edges $e, f \in A$ is useful, where
$N_H(e)$ denotes the set of edges $g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$, and a pair
$\{e, f\}$ is useful if $e, f \in H$, $e \ne f$, $e \cap f \ne \emptyset$ and $|N_H(e) \cap N_H(f)|
\le n - 2$, then $H$ has a proper edge colouring $c$ with colours in $[n] = \{0, \dots, n-1\}$
(distinct edges sharing a vertex get distinct colours) in which every colour is used on at most
two edges of $H$. The paper does not assume $n \ge 1$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.4)][kang2023efl]. -/
theorem prop_5_4 : Prop54Statement :=
  fun V _ _ H _ hV A B hAB hdisj hsize huse => prop_5_4_of_pos V H hV A B hAB hdisj hsize huse

private lemma arith_five_five_one (G S n K δ : ℝ) (hK : 11 ≤ K) (hδ : δ ≤ 1 / 4)
    (hG : 2 * K - 1 ≤ G) (h : G * ((1 - δ) * (K - 1) - 1) ≤ S) (hS : S + 1 ≤ n)
    (hn : n ≤ K ^ 2 + K + 1) : False := by
  have hq : 3 / 4 * (K - 1) - 1 ≤ (1 - δ) * (K - 1) - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 4 - δ by linarith) (show 0 ≤ K - 1 by linarith)]
  have hq0 : 0 ≤ (1 - δ) * (K - 1) - 1 := by linarith
  have e1 := mul_le_mul_of_nonneg_right hG hq0
  have e2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * K - 1 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ K - 11 by linarith) (show 0 ≤ K by linarith)]

private lemma arith_five_five_two (a b S₁ S₂ n K δ : ℝ) (hK : 11 ≤ K) (hKδ : 1 ≤ δ * K)
    (ha0 : 0 ≤ a) (ha : a * δ ≤ 1 / 3) (h₁ : a * ((1 - δ) * (K - 1) - 1) ≤ S₁)
    (h₂ : b * (K - 1) ≤ S₂) (h₃ : S₁ + S₂ + (2 * K - 1) ≤ n) (hn : (K - 1) ^ 2 + K + 1 ≤ n)
    (hc : n + 1 ≤ (K - 1) ^ 2 + a + b + 2) : False := by
  have hb : n - 1 - (K - 1) ^ 2 - a ≤ b := by linarith
  have e1 := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ K - 1 by linarith)
  have e2 := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ K - 1 by linarith)
  have e3 : a ≤ K / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hKδ ha0,
      mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ K by linarith)]
  have e4 : 0 ≤ (n - (K - 1) ^ 2 - K - 1) * (K - 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [e1, e2, e3, e4]

/-- **Proposition 5.5 with explicit parameters** (Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.5).
Let $0 < \delta \le 1/4$, let $k \ge 11$ be an integer with $\delta k \ge 1$, and let $H$ be a
linear hypergraph on a finite vertex set $V$ with $n = |V|$ and $(k - 1)^2 + k + 1 \le n \le k^2 +
k + 1$, in which every edge has at least $(1 - \delta)(k - 1)$ vertices. Let $e \ne f$ be edges of
$H$ with $|e|, |f| \le k$ and let $w \in e \cap f$. If $|e| \le k - 1$, or $|f| \le k - 1$, or at
most $1/(3\delta)$ edges of $H$ with at most $k - 1$ vertices contain $w$, then $|N_H(e) \cap
N_H(f)| \le n - 2$, where $N_H(e)$ is the set of edges $g \in H$ with $g \ne e$ and $g \cap e \ne
\emptyset$. This is the paper's Proposition 5.5 with explicit conditions on $\delta$ and $k$ in
place of its hierarchy; the bound $(1 - \delta)(k - 1)$ on edge sizes follows from the paper's $(1 -
\delta)\sqrt n$ since $(k - 1)^2 \le n$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.5)][kang2023efl]. -/
theorem card_commonNeighbors_add_two_le_of_le_card {V : Type*} [Fintype V]
    [DecidableEq V] {H : Finset (Finset V)} (hH : IsLinear H) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 4) {k : ℕ} (hk : 11 ≤ k) (hkδ : 1 ≤ δ * k)
    (hn₁ : (k - 1) ^ 2 + k + 1 ≤ Fintype.card V) (hn₂ : Fintype.card V ≤ k ^ 2 + k + 1)
    (hmin : ∀ g ∈ H, (1 - δ) * ((k : ℝ) - 1) ≤ #g) {e f : Finset V} (he : e ∈ H) (hf : f ∈ H)
    (hef : e ≠ f) (hek : #e ≤ k) (hfk : #f ≤ k) {w : V} (hwe : w ∈ e) (hwf : w ∈ f)
    (hsmall : #e + 1 ≤ k ∨ #f + 1 ≤ k ∨
      (#(H.filter fun g => w ∈ g ∧ #g + 1 ≤ k) : ℝ) ≤ 1 / (3 * δ)) :
    #(commonNeighbors H e f) + 2 ≤ Fintype.card V := by
  set G := H.filter fun g => w ∈ g ∧ g ≠ e ∧ g ≠ f with hG_def
  have hCN := hH.card_commonNeighbors_le he hf hef hwe hwf
  rw [← hG_def] at hCN
  have hGH : G ⊆ H := filter_subset _ _
  have hGw : ∀ g ∈ G, w ∈ g := fun g hg => (mem_filter.1 hg).2.1
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hn1 : 1 ≤ Fintype.card V := by
    generalize (k - 1) ^ 2 = P at hn₁
    omega
  have hlow : ∀ g ∈ H, (1 - δ) * ((k : ℝ) - 1) - 1 ≤ ((#g - 1 : ℕ) : ℝ) := by
    intro g hg
    have h := hmin g hg
    have h75 : (3 / 4 : ℝ) * 10 ≤ (1 - δ) * ((k : ℝ) - 1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have h1 : 1 ≤ #g := by exact_mod_cast (show (1 : ℝ) ≤ #g by linarith)
    rw [Nat.cast_sub h1]
    push_cast
    linarith
  have hsumR : ∀ T ⊆ H, (#T : ℝ) * ((1 - δ) * ((k : ℝ) - 1) - 1) ≤
      ((∑ g ∈ T, (#g - 1) : ℕ) : ℝ) := by
    intro T hT
    rw [Nat.cast_sum]
    have := card_nsmul_le_sum T (fun g => ((#g - 1 : ℕ) : ℝ)) _ fun g hg => hlow g (hT hg)
    rwa [nsmul_eq_mul] at this
  have part1 : (#e - 1) * (#f - 1) ≤ (k - 2) * (k - 1) →
      #(commonNeighbors H e f) + 2 ≤ Fintype.card V := by
    intro hX
    have hstar := hH.sum_card_sub_one_le_of_forall_mem hGH hGw (univ.erase w)
      fun g _ => erase_subset_erase w (subset_univ g)
    rw [card_erase_of_mem (mem_univ w), card_univ] at hstar
    have hd : #G ≤ 2 * k - 2 := by
      by_contra hcon
      have hsum := hsumR G hGH
      generalize ∑ g ∈ G, (#g - 1) = s at hstar hsum
      have hG2 : (2 * (k : ℝ) - 1) ≤ #G := by
        have h2 : 2 * k ≤ #G + 1 := by omega
        have : ((2 * k : ℕ) : ℝ) ≤ ((#G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at this
        linarith
      have hS : (s : ℝ) + 1 ≤ Fintype.card V := by
        exact_mod_cast (show s + 1 ≤ Fintype.card V by omega)
      have hnR : (Fintype.card V : ℝ) ≤ (k : ℝ) ^ 2 + k + 1 := by exact_mod_cast hn₂
      exact arith_five_five_one _ _ _ _ _ hkR hδ hG2 hsum hS hnR
    have hP : (k - 2) * (k - 1) + 2 * k ≤ Fintype.card V := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
      rw [show j + 2 - 1 = j + 1 by omega] at hn₁
      nlinarith [hn₁]
    generalize (k - 2) * (k - 1) = P at hX hP
    generalize (#e - 1) * (#f - 1) = X at hX hCN
    omega
  rcases hsmall with h | h | h
  · exact part1 (Nat.mul_le_mul (by omega) (by omega))
  · exact part1 (by rw [mul_comm (k - 2)]; exact Nat.mul_le_mul (by omega) (by omega))
  by_cases hek' : #e + 1 ≤ k
  · exact part1 (Nat.mul_le_mul (by omega) (by omega))
  by_cases hfk' : #f + 1 ≤ k
  · exact part1 (by rw [mul_comm (k - 2)]; exact Nat.mul_le_mul (by omega) (by omega))
  have hek'' : #e = k := by omega
  have hfk'' : #f = k := by omega
  set Gs := G.filter fun g => #g + 1 ≤ k with hGs_def
  set Gb := G.filter fun g => ¬(#g + 1 ≤ k) with hGb_def
  have hsplitcard : #Gs + #Gb = #G := card_filter_add_card_filter_not _
  have hsplitsum : ∑ g ∈ Gs, (#g - 1) + ∑ g ∈ Gb, (#g - 1) = ∑ g ∈ G, (#g - 1) :=
    sum_filter_add_sum_filter_not _ _ _
  have hGs : (#Gs : ℝ) ≤ 1 / (3 * δ) := by
    refine le_trans ?_ h
    exact_mod_cast card_le_card fun g hg => by
      simp only [hGs_def, hG_def, mem_filter] at hg ⊢
      exact ⟨hg.1.1, hg.1.2.1, hg.2⟩
  have hY : ∀ g ∈ G, g.erase w ⊆ univ \ (e ∪ f) := by
    intro g hg v hv
    rw [mem_erase] at hv
    obtain ⟨hgH, -, hge, hgf⟩ := mem_filter.1 hg
    refine mem_sdiff.2 ⟨mem_univ _, ?_⟩
    rw [mem_union, not_or]
    exact ⟨fun hve => hv.1 (hH.eq_of_mem_inter hgH he hge hv.2 hve (hGw g hg) hwe),
      fun hvf => hv.1 (hH.eq_of_mem_inter hgH hf hgf hv.2 hvf (hGw g hg) hwf)⟩
  have hstar := hH.sum_card_sub_one_le_of_forall_mem hGH hGw _ hY
  have hYcard : #(univ \ (e ∪ f)) + (2 * k - 1) = Fintype.card V := by
    have hint : #(e ∩ f) = 1 :=
      le_antisymm (hH e he f hf hef) (card_pos.2 ⟨w, mem_inter.2 ⟨hwe, hwf⟩⟩)
    have hun := card_union_add_card_inter e f
    have hle : #(e ∪ f) ≤ Fintype.card V := card_le_univ _
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have hS₁ := hsumR Gs ((filter_subset _ _).trans hGH)
  have hS₂ : #Gb * (k - 1) ≤ ∑ g ∈ Gb, (#g - 1) := by
    have := card_nsmul_le_sum Gb (fun g => #g - 1) (k - 1) fun g hg => by
      have := (mem_filter.1 hg).2
      omega
    simpa using this
  generalize ∑ g ∈ Gs, (#g - 1) = s₁ at hS₁ hsplitsum
  generalize ∑ g ∈ Gb, (#g - 1) = s₂ at hS₂ hsplitsum
  generalize ∑ g ∈ G, (#g - 1) = s at hsplitsum hstar
  have hmain : (k - 1) * (k - 1) + #Gs + #Gb + 2 ≤ Fintype.card V := by
    by_contra hc
    have hc' : Fintype.card V + 1 ≤ (k - 1) * (k - 1) + #Gs + #Gb + 2 := by omega
    have hcR : (Fintype.card V : ℝ) + 1 ≤ ((k : ℝ) - 1) ^ 2 + #Gs + #Gb + 2 := by
      have : ((Fintype.card V + 1 : ℕ) : ℝ) ≤ (((k - 1) * (k - 1) + #Gs + #Gb + 2 : ℕ) : ℝ) := by
        exact_mod_cast hc'
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
      nlinarith [this]
    have h₂ : (#Gb : ℝ) * ((k : ℝ) - 1) ≤ s₂ := by
      have : ((#Gb * (k - 1) : ℕ) : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hS₂
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
      exact this
    have h₃ : (s₁ : ℝ) + s₂ + (2 * (k : ℝ) - 1) ≤ Fintype.card V := by
      have : ((s₁ + s₂ + (2 * k - 1) : ℕ) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (show s₁ + s₂ + (2 * k - 1) ≤ Fintype.card V by omega)
      push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)] at this
      exact this
    have hnR : ((k : ℝ) - 1) ^ 2 + k + 1 ≤ Fintype.card V := by
      have : (((k - 1) ^ 2 + k + 1 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hn₁
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at this
      exact this
    have ha : (#Gs : ℝ) * δ ≤ 1 / 3 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * δ)).1 hGs
      linarith
    exact arith_five_five_two _ _ _ _ _ _ _ hkR hkδ (by positivity) ha hS₁ h₂ h₃ hnR hcR
  rw [hek'', hfk''] at hCN
  generalize (k - 1) * (k - 1) = P at hCN hmain
  omega

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.5.** There is $\delta_0 > 0$ such that for every
$\delta \in (0, \delta_0)$ there is $n_0$ with the following property. Let $n \ge n_0$ and $k \in
\mathbb N$ with $\max(k - 1, 0)^2 + k + 1 \le n \le k^2 + k + 1$ (the maximum matters only for $k =
0$, which is excluded once $n \ge 2$). Let $H$ be a linear hypergraph on a finite vertex set $V$
with $|V| = n$ in which every edge has at least $(1 - \delta)\sqrt n$ vertices, let $e \ne f$ be
intersecting edges of $H$ with $|e|, |f| \le k$, let $w \in e \cap f$, and let $m$ count the edges
of $H$ that contain $w$ and have at most $k - 1$ vertices. If $|e| \le k - 1$, or $|f| \le k -
1$, or $m \le 1/(3\delta)$, then $\{e, f\}$ is useful, that is, $|N_H(e) \cap N_H(f)| \le n - 2$,
where $N_H(e)$ is the set of edges $g \in H$ with $g \ne e$ and $g \cap e \ne \emptyset$. (The
paper's hierarchy is $0 < 1/n_0 \ll \delta \ll 1$.) The proof shows that $\delta_0 = 1/4$ and
$n_0 = \max(11, \lceil 1/\delta \rceil)^2 + 1$ suffice.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.5)][kang2023efl]. -/
theorem prop_5_5 : Prop55Statement := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 4 := by
    filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds
      (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono nhdsWithin_le_nhds] with δ h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hδ] with δ hδ'
  obtain ⟨hδ0, hδ4⟩ := hδ'
  filter_upwards [eventually_ge_atTop ((max 11 ⌈1 / δ⌉₊) ^ 2 + 1)] with n hn k hk₁ hk₂ V _ _
    hV H hH hsize e he f hf hef hint hek hfk w hw hsmall
  have hkK : max 11 ⌈1 / δ⌉₊ ≤ k := by
    by_contra hlt
    have h1 : k + 1 ≤ max 11 ⌈1 / δ⌉₊ := by omega
    have := Nat.mul_le_mul h1 h1
    nlinarith
  have hk11 : 11 ≤ k := le_trans (le_max_left _ _) hkK
  have hkδ : 1 ≤ δ * k := by
    have h1 : 1 / δ ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hkK)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  subst hV
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk11
  have hsq : ((k : ℝ) - 1) ≤ Real.sqrt (Fintype.card V) := by
    rw [Real.le_sqrt' (by linarith)]
    have h1 : (k - 1) ^ 2 ≤ Fintype.card V := by
      generalize (k - 1) ^ 2 = P at hk₁ ⊢
      omega
    have : (((k - 1 : ℕ) : ℝ)) ^ 2 ≤ Fintype.card V := by exact_mod_cast h1
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hmin : ∀ g ∈ H, (1 - δ) * ((k : ℝ) - 1) ≤ #g := fun g hg =>
    (mul_le_mul_of_nonneg_left hsq (by linarith)).trans (hsize g hg)
  obtain ⟨hwe, hwf⟩ := mem_inter.1 hw
  refine ⟨he, hf, hef, hint, ?_⟩
  rw [← commonNeighbors_eq_inter_nbrs]
  exact card_commonNeighbors_add_two_le_of_le_card hH hδ0 hδ4.le hk11 hkδ hk₁ hk₂ hmin he hf hef
    hek hfk hwe hwf hsmall

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
