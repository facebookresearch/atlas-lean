/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.TypeB
public import MathlibExt.Combinatorics.LinearHypergraph.Reordering

/-!
# Theorem 6.1: the case without a dense part (Case 1)

The first case of the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618:
the non-huge edges are split into `G₁` (late edges of the first reordering, with few earlier
neighbours) and `L₁` (the earlier edges), and the second reordering gives every edge of `L₁` at
most $(1 - 3\sigma) n$ earlier neighbours in `L₁`. Ordering the huge edges first, then `L₁`,
then `G₁` gives every large edge at most $(1 - 2\sigma) n$ earlier neighbours, and
`typeA_of_split` gives a Type A colouring.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Conclusion of the reordering lemma.** For reals $\tau$, $K$ and a hypergraph $H$ (a
finite set of edges) on a finite set of $n$ vertices, let $A = 1 + 3\tau^{1/4}K^4$, where
$\tau^{1/4}$ is the real power (the fourth root when $\tau \ge 0$). The statement is: there is a
rank function $\mathrm{rk}$ on edges, injective on $H$ (a linear order $\preceq$ of the edges),
such that either

(6.2:a) every $e \in H$ has backward degree $d^{\preceq}(e) \le (1 - \tau) n$, or

(6.2:b) for some $e^* \in H$ the set
$W = \{f \in H : \mathrm{rk}(f) \le \mathrm{rk}(e^*), |f| \le A|e^*|\}$ satisfies (W1)
$|e| \le A|f|$ for all $e, f \in W$, (W2)
$\mathrm{vol}(W) \ge (1 - \tau - 7\tau^{1/4}/K)^2/A$, (O1) every $f \in H$ with
$\mathrm{rk}(f) > \mathrm{rk}(e^*)$ has $d^{\preceq}(f) \le (1 - \tau) n$, and (O2) $|e| \le |f|$
for all $e, f \in H$ with $\mathrm{rk}(f) \le \mathrm{rk}(e) \le \mathrm{rk}(e^*)$.

Here the backward degree $d^{\preceq}(e)$ is the number of edges $f \ne e$ of $H$ with
$f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$, and
$\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} / \binom{n}{2}$. This is the conclusion of
Lemma 6.2 of Kang, Kelly, Kühn, Methuku and Osthus, with $W$ in the explicit form that its proof
constructs.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Lemma 6.2. -/
def ReorderConclusion [Fintype V] (τ K : ℝ) (H : Finset (Finset V)) : Prop :=
  ∃ rk : Finset V → ℕ, Set.InjOn rk H ∧
    ((∀ e ∈ H, (predDeg H rk e : ℝ) ≤ (1 - τ) * Fintype.card V) ∨
     ∃ e' ∈ H,
       (∀ e ∈ H.filter (fun f => rk f ≤ rk e' ∧
            (f.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * e'.card),
         ∀ f ∈ H.filter (fun f => rk f ≤ rk e' ∧
            (f.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * e'.card),
         (e.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * f.card) ∧
       (1 - τ - 7 * τ ^ (1 / 4 : ℝ) / K) ^ 2 / (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) ≤
         vol (H.filter fun f => rk f ≤ rk e' ∧
           (f.card : ℝ) ≤ (1 + 3 * τ ^ (1 / 4 : ℝ) * K ^ 4) * e'.card) ∧
       (∀ f ∈ H, rk e' < rk f → (predDeg H rk f : ℝ) ≤ (1 - τ) * Fintype.card V) ∧
       ∀ e ∈ H, ∀ f ∈ H, rk f ≤ rk e → rk e ≤ rk e' → e.card ≤ f.card)

-- Earlier neighbours split: if the edges of `A` all come before `e` in `rk` and are disjoint
-- from `G`, then the neighbours of `e` in `A` and its earlier neighbours in `G` are together at
-- most its earlier neighbours in any superset of $A \cup G$.
theorem card_filter_add_predDeg_le {A G H : Finset (Finset V)} {rk : Finset V → ℕ}
    {e : Finset V} (hAG : Disjoint A G) (hAH : A ⊆ H) (hGH : G ⊆ H) (heA : e ∉ A)
    (hA : ∀ a ∈ A, rk a < rk e) :
    #(A.filter fun f => (f ∩ e).Nonempty) + predDeg G rk e ≤ predDeg H rk e := by
  unfold predDeg
  rw [← card_union_of_disjoint (disjoint_filter_filter hAG)]
  refine card_le_card fun g hg => ?_
  rw [mem_union, mem_filter, mem_filter] at hg
  rw [mem_filter]
  rcases hg with ⟨hgA, hint⟩ | ⟨hgG, h⟩
  · exact ⟨hAH hgA, fun h => heA (h ▸ hgA), hint, hA g hgA⟩
  · exact ⟨hGH hgG, h⟩

/-- **Theorem 6.1, Case 1.** Let $H$ be a linear hypergraph on a finite set of $n$ vertices,
let $r_1, r_0$ be integers and $\beta, \gamma_1, \sigma, \gamma_2$ reals with $\beta > 0$,
$\sigma > 0$, $r_0 \ge 1$, $3\sigma \le 1$, $\gamma_2/3 \le 1 - 3\sigma$, $\gamma_1 \le \sigma/2$,
$r_0 \le \gamma_1 n$ and $r_0 < \beta n/4$, and suppose every edge of $H$ has more than $r_1$
vertices. Assume (a), (b), (c) and (d) below. Then $H$ has a Type A colouring.

(a) $H_{\mathrm{med}}$ has a $\gamma_1$-bounded proper edge colouring with natural-number
colours that uses at most $\gamma_1 n$ colours on $H_{\mathrm{med}}$.

(b) $H \setminus H_{\mathrm{huge}}$ is the disjoint union of $G_1$ and $L_1$, and
$\mathrm{rk}_1$ is a rank function injective on $G_1$ such that every edge of $L_1$ has smaller
rank than every edge of $G_1$ and $d^{\mathrm{rk}_1}_{H \setminus H_{\mathrm{huge}}}(e) \le
\gamma_2 n/3$ for every $e \in G_1$.

(c) $\mathrm{rk}_2$ is a rank function injective on $L_1$ with
$d^{\mathrm{rk}_2}_{L_1}(e) \le (1 - 3\sigma) n$ for every $e \in L_1$.

(d) $|H_{\mathrm{huge}}| \le \sigma n$ and
$|H_{\mathrm{huge}}| + N_\beta + n/(\beta r_0/10) + 1 < \sigma n/2$.

Notation: $H$ is linear if any two distinct edges share at most one vertex; $H_{\mathrm{huge}} = \{e
\in H : |e| \ge \beta n/4\}$ and $H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$; for a rank
function $\mathrm{rk}$ on edges and a set $F$ of edges, $d^{\mathrm{rk}}_F(e)$ is the number of
edges $f \ne e$ of $F$ with $f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$; and
$N_\beta = |\{e \in H : |e| > \beta n/10\}|$. An edge colouring is proper if distinct intersecting
edges get distinct colours, and $\gamma_1$-bounded on a set $F$ of edges if every colour is assigned
to at most one edge of $F$ or the edges of $F$ of that colour cover at most $\gamma_1 n$ vertices. A
colour covers the vertices of the edges of $H$ that have it. A Type A colouring is a proper edge
colouring $\varphi$ of $H$ with colours in $\{0, \dots, n - 1\}$ that uses at most $(1 - \sigma) n$
colours on $H$, such that no other edge of $H$ has the colour of a huge edge, and for some set
$C_{\mathrm{med}}$ of at most $\gamma_1 n$ colours, every medium edge has a colour in
$C_{\mathrm{med}}$, every colour in $C_{\mathrm{med}}$ covers at most $\gamma_1 n$ vertices, and
every colour outside $C_{\mathrm{med}}$ that no huge edge has covers at most $\beta n$ vertices.

In the paper this case is a step of the proof of Theorem 6.1; here the setting that the
proof builds before the case split is taken as hypotheses.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), proof of Theorem 6.1, Case 1. -/
theorem thm61_case1 [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ}
    {β γ₁ σ γ₂ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hr₀ : 1 ≤ r₀) (hsize : ∀ e ∈ H, r₁ < #e)
    (hmed : ∃ φ : Finset V → ℕ, IsProperEdgeColoring (mediumEdges H r₁ r₀) φ ∧
      IsBoundedColoring (mediumEdges H r₁ r₀) φ γ₁ ∧
      (((mediumEdges H r₁ r₀).image φ).card : ℝ) ≤ γ₁ * Fintype.card V)
    {G₁ L₁ : Finset (Finset V)} (hGL : G₁ ∪ L₁ = H \ hugeEdges H β) (hGLd : Disjoint G₁ L₁)
    {rk₁ rk₂ : Finset V → ℕ} (hrk₁ : Set.InjOn rk₁ G₁) (hrk₂ : Set.InjOn rk₂ L₁)
    (hG₁ : ∀ e ∈ G₁, (predDeg (H \ hugeEdges H β) rk₁ e : ℝ) ≤ γ₂ / 3 * Fintype.card V)
    (hL₁G₁ : ∀ a ∈ L₁, ∀ e ∈ G₁, rk₁ a < rk₁ e)
    (hL₁ : ∀ e ∈ L₁, (predDeg L₁ rk₂ e : ℝ) ≤ (1 - 3 * σ) * Fintype.card V)
    (hγ₂ : γ₂ / 3 ≤ 1 - 3 * σ) (hσ1 : 3 * σ ≤ 1)
    (hroom : (#(hugeEdges H β) : ℝ) + #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) + 1 < σ / 2 * Fintype.card V)
    (hhugeσ : (#(hugeEdges H β) : ℝ) ≤ σ * Fintype.card V)
    (hγ₁σ : γ₁ ≤ σ / 2) (hr₀γ : (r₀ : ℝ) ≤ γ₁ * Fintype.card V)
    (hr₀β : (r₀ : ℝ) < β * Fintype.card V / 4) :
    ∃ c, IsTypeAColoring H r₁ r₀ β γ₁ σ c := by
  classical
  set hg := hugeEdges H β with hhg
  set Y := largeEdges H r₀ with hY
  -- the ordering: huge edges, then `L₁`, then `G₁`
  obtain ⟨rkh, hrkh, -⟩ := exists_rank_antitone_card hg
  set rk := appendRank hg rkh (appendRank L₁ rk₂ rk₁) with hrk
  have hHsplit : H = hg ∪ (L₁ ∪ G₁) := by
    rw [union_comm L₁ G₁, hGL]
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · intro he
      by_cases h : e ∈ hg
      · exact Or.inl h
      · exact Or.inr ⟨he, h⟩
    · rintro (h | h)
      · exact hugeEdges_subset h
      · exact h.1
  have hinj : Set.InjOn rk (hg ∪ (L₁ ∪ G₁) : Finset (Finset V)) :=
    appendRank_injOn hrkh (appendRank_injOn hrk₂ hrk₁)
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hdeg : ∀ e ∈ H, (predDeg H rk e : ℝ) ≤ (1 - 2 * σ) * Fintype.card V := by
    intro e he
    have hhgc : #(hg.filter fun g => g ≠ e ∧ (g ∩ e).Nonempty) ≤ #hg :=
      card_le_card (filter_subset _ _)
    by_cases heh : e ∈ hg
    · have h1 : predDeg H rk e ≤ predDeg hg rkh e := by
        rw [hHsplit]
        exact predDeg_appendRank_of_mem heh
      have h2 : predDeg hg rkh e ≤ #hg := card_le_card (filter_subset _ _)
      have : (predDeg H rk e : ℝ) ≤ #hg := by exact_mod_cast h1.trans h2
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 3 * σ by linarith) hn0]
    have h1 : predDeg H rk e ≤ #(hg.filter fun g => g ≠ e ∧ (g ∩ e).Nonempty) +
        predDeg (L₁ ∪ G₁) (appendRank L₁ rk₂ rk₁) e := by
      rw [hHsplit]
      exact predDeg_appendRank_of_notMem heh
    have heLG : e ∈ L₁ ∪ G₁ := by
      have := he
      rw [hHsplit] at this
      exact (mem_union.1 this).resolve_left heh
    by_cases heL : e ∈ L₁
    · have h2 : predDeg (L₁ ∪ G₁) (appendRank L₁ rk₂ rk₁) e ≤ predDeg L₁ rk₂ e :=
        predDeg_appendRank_of_mem heL
      have : (predDeg H rk e : ℝ) ≤ #hg + predDeg L₁ rk₂ e := by
        exact_mod_cast h1.trans (Nat.add_le_add hhgc h2)
      have := hL₁ e heL
      linarith
    · have heG : e ∈ G₁ := (mem_union.1 heLG).resolve_left heL
      have h2 : predDeg (L₁ ∪ G₁) (appendRank L₁ rk₂ rk₁) e ≤
          #(L₁.filter fun g => g ≠ e ∧ (g ∩ e).Nonempty) + predDeg G₁ rk₁ e :=
        predDeg_appendRank_of_notMem heL
      have hsplit := card_filter_add_predDeg_le (A := L₁) (G := G₁)
        (H := H \ hugeEdges H β) (rk := rk₁) (e := e) hGLd.symm
        (by rw [← hGL]; exact subset_union_right) (by rw [← hGL]; exact subset_union_left)
        heL fun a ha => hL₁G₁ a ha e heG
      have h3 : #(L₁.filter fun g => g ≠ e ∧ (g ∩ e).Nonempty) ≤
          #(L₁.filter fun g => (g ∩ e).Nonempty) :=
        card_le_card fun g hg => by
          rw [mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.2⟩
      have : (predDeg H rk e : ℝ) ≤ #hg + predDeg (H \ hugeEdges H β) rk₁ e := by
        exact_mod_cast h1.trans (Nat.add_le_add hhgc (h2.trans (by omega)))
      have := hG₁ e heG
      nlinarith [mul_le_mul_of_nonneg_right hγ₂ hn0]
  have hYH : Y ⊆ H := largeEdges_subset
  refine typeA_of_split hH hβ hσ hr₀ hsize hmed (X := ∅) (Y := Y) (by rw [empty_union])
    (disjoint_empty_left _) (Or.inl rfl) (L := ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1)
    (fun _ => 0) (by simp [IsProperEdgeColoring]) (fun i => Or.inl (by simp [colorClass]))
    (by simp) (rk := rk) (hinj.mono (by rw [← hHsplit]; exact hYH)) (fun e he => ?_) ?_ ?_
    hroom hr₀γ hr₀β
  · have h1 := predDeg_mono hYH rk e
    have h2 := hdeg e (hYH he)
    have : (predDeg Y rk e : ℝ) ≤ predDeg H rk e := by exact_mod_cast h1
    simp only [filter_empty, card_empty, Nat.cast_zero, add_zero]
    linarith
  · have hpos : (0 : ℝ) ≤ (1 - 3 * σ / 2) * Fintype.card V := by
      have h0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      nlinarith
    have h1 := Nat.le_ceil ((1 - 3 * σ / 2) * Fintype.card V)
    rcases Nat.eq_zero_or_pos ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ with h0 | h0
    · rw [h0] at h1 ⊢
      simp only [Nat.cast_zero] at h1
      simp only [zero_tsub, Nat.cast_zero]
      linarith
    · rw [Nat.cast_sub h0, Nat.cast_one]
      linarith
  · have h1 : (⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 : ℕ) ≤
        (1 - 3 * σ / 2) * Fintype.card V := by
      rcases Nat.eq_zero_or_pos ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ with h0 | h0
      · rw [h0]
        simp only [zero_tsub, Nat.cast_zero]
        have h0' : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
        nlinarith
      · rw [Nat.cast_sub h0, Nat.cast_one]
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 - 3 * σ / 2) * Fintype.card V by
          have h0' : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
          nlinarith)
        linarith
    nlinarith

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
