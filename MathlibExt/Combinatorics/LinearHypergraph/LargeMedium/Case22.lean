/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Case1

/-!
# Theorem 6.1: the FPP-extremal case (Case 2.2)

Case 2.2 of the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618.
The second reordering splits `L₁` into the edges `L₂` up to its last dense edge $e_2^*$, all of
size at least $|e_2^*| \ge (1 - \delta)\sqrt n$, and the later edges `G₂`. Lemma 5.1 colours
$L_2 \cup H_{\mathrm{huge}}$, and `typeB_of_split` completes a Type B colouring.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Theorem 6.1, Case 2.2.** Let $H$ be a linear hypergraph on a finite set of $n$
vertices, let $r_1, r_0$ be integers and $\beta, \gamma_1, \delta, \gamma_2, \sigma$ reals with
$\beta > 0$, $\gamma_1 > 0$, $\sigma > 0$, $\gamma_2 \ge 0$, $r_1 \ge 1$, $r_0 \ge 1$ and
$\beta \le \gamma_1/2$, and suppose every edge $e$ of $H$ has $r_1 < |e| < \delta n/2$ and
$\mathrm{vol}(H_{\mathrm{ex}}) \ge 1 - \delta$. Assume (a) to (d) below. Then $H$ has a Type B
colouring.

(a) $H \setminus H_{\mathrm{huge}}$ is the disjoint union of $G_1$ and $L_1$ with
$H_{\mathrm{med}} \subseteq G_1$, and $\mathrm{rk}_1$ is a rank function injective on $G_1$
such that every edge of $L_1$ has smaller rank than every edge of $G_1$ and
$d^{\mathrm{rk}_1}_{H \setminus H_{\mathrm{huge}}}(e) \le \gamma_2 n/3$ for every $e \in G_1$.

(b) $L_1$ is the disjoint union of $L_2$ and $G_2$, and $\mathrm{rk}_2$ is a rank function
injective on $G_2$ such that every edge of $L_2$ has smaller rank than every edge of $G_2$ and
$d^{\mathrm{rk}_2}_{L_1}(e) \le (1 - 3\sigma) n$ for every $e \in G_2$.

(c) $L_2 \cup H_{\mathrm{huge}}$ has a proper edge colouring with colours in
$\{0, \dots, n - 1\}$ in which every colour is assigned to at most two of its edges.

(d) $|H_{\mathrm{huge}}| \le \sigma n$, $|H_{\mathrm{huge}}| \le \gamma_2 n/6$,
$\gamma_2 n + |H_{\mathrm{huge}}| \le n$,
$|H_{\mathrm{huge}}| + N_\beta + n/(\beta r_0/10) < 2\sigma n$ and
$|\{e \in H : |e| > \gamma_1 n/4\}| + n/(\gamma_1 r_1/4) + 1 < \gamma_2 n/2$.

Notation: $H$ is linear if any two distinct edges share at most one vertex; $H_{\mathrm{huge}} = \{e
\in H : |e| \ge \beta n/4\}$ and $H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$; for a rank
function $\mathrm{rk}$ on edges and a set $F$ of edges, $d^{\mathrm{rk}}_F(e)$ is the number of
edges $f \ne e$ of $F$ with $f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$; and
$N_\beta = |\{e \in H : |e| > \beta n/10\}|$. An edge colouring is proper if distinct intersecting
edges get distinct colours, and $\gamma_1$-bounded on a set $F$ of edges if every colour is assigned
to at most one edge of $F$ or the edges of $F$ of that colour cover at most $\gamma_1 n$ vertices. A
colour covers the vertices of the edges of $H$ that have it. Further, $H_{\mathrm{ex}} = \{e \in H :
\bigl||e| - \sqrt n\bigr| \le \delta\sqrt n\}$ and $\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2}
/ \binom{n}{2}$. A Type B colouring is a proper edge colouring $\varphi$ of $H$ with colours in
$\{0, \dots, n - 1\}$ such that $\mathrm{vol}(H_{\mathrm{ex}}) \ge 1 - \delta$, the colour of every
huge edge covers at most $\delta n$ vertices, and for some set $C_{\mathrm{med}}$ of at most
$\gamma_2 n$ colours, every medium edge has a colour in $C_{\mathrm{med}}$, every colour in
$C_{\mathrm{med}}$ covers at most $\gamma_1 n$ vertices, and every colour outside $C_{\mathrm{med}}$
that no huge edge has covers at most $\beta n$ vertices.

In the paper this case is a step of the proof of Theorem 6.1; here the setting that the proof builds
before the case split is taken as hypotheses. In particular the colouring in (c) is the one the
paper obtains from Lemma 5.1.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), proof of Theorem 6.1, Case 2.2. -/
theorem thm61_case22 [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ}
    {β γ₁ δ γ₂ σ : ℝ} (hβ : 0 < β) (hγ₁ : 0 < γ₁) (hσ : 0 < σ) (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀)
    (hβγ : β ≤ γ₁ / 2) (hsize : ∀ e ∈ H, r₁ < #e)
    (hvol : 1 - δ ≤ vol (extremalEdges H δ)) (hsmall : ∀ e ∈ H, (#e : ℝ) < δ * Fintype.card V / 2)
    {G₁ L₁ L₂ G₂ : Finset (Finset V)} (hGL : G₁ ∪ L₁ = H \ hugeEdges H β)
    (hGLd : Disjoint G₁ L₁) (hL₂G₂ : L₂ ∪ G₂ = L₁) (hL₂G₂d : Disjoint L₂ G₂)
    (hmedG₁ : mediumEdges H r₁ r₀ ⊆ G₁)
    {rk₁ rk₂ : Finset V → ℕ} (hrk₁ : Set.InjOn rk₁ G₁) (hrk₂ : Set.InjOn rk₂ G₂)
    (hG₁ : ∀ e ∈ G₁, (predDeg (H \ hugeEdges H β) rk₁ e : ℝ) ≤ γ₂ / 3 * Fintype.card V)
    (hL₁G₁ : ∀ a ∈ L₁, ∀ e ∈ G₁, rk₁ a < rk₁ e)
    (hG₂ : ∀ e ∈ G₂, (predDeg L₁ rk₂ e : ℝ) ≤ (1 - 3 * σ) * Fintype.card V)
    (hL₂G₂r : ∀ a ∈ L₂, ∀ e ∈ G₂, rk₂ a < rk₂ e)
    (φ₁ : Finset V → Fin (Fintype.card V)) (hφ₁p : IsProperEdgeColoring (L₂ ∪ hugeEdges H β) φ₁)
    (hφ₁c : ∀ i, #(colorClass (L₂ ∪ hugeEdges H β) φ₁ i) ≤ 2)
    (hhugeσ : (#(hugeEdges H β) : ℝ) ≤ σ * Fintype.card V)
    (hhugeγ : (#(hugeEdges H β) : ℝ) ≤ γ₂ / 6 * Fintype.card V)
    (hroomQ : (#(hugeEdges H β) : ℝ) + #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) < 2 * σ * Fintype.card V)
    (hroomR : (#(H.filter fun e => γ₁ / 2 * Fintype.card V / 2 < #e) : ℝ) +
      Fintype.card V / (γ₁ / 2 / 2 * (r₁ : ℝ)) + 1 < γ₂ / 2 * Fintype.card V)
    (hCmed : γ₂ * Fintype.card V + #(hugeEdges H β) ≤ Fintype.card V) (hγ₂ : 0 ≤ γ₂) :
    ∃ c, IsTypeBColoring H r₁ r₀ β γ₁ δ γ₂ c := by
  classical
  set hg := hugeEdges H β with hhg
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hL₁H' : L₁ ⊆ H \ hg := hGL ▸ subset_union_right
  have hG₁H' : G₁ ⊆ H \ hg := hGL ▸ subset_union_left
  have hL₂L₁ : L₂ ⊆ L₁ := hL₂G₂ ▸ subset_union_left
  have hG₂L₁ : G₂ ⊆ L₁ := hL₂G₂ ▸ subset_union_right
  have hnh : ∀ e ∈ H \ hg, e ∉ hg := fun e he => (mem_sdiff.1 he).2
  have hPQR : (L₂ ∪ hg) ∪ (G₂ ∪ G₁) = H := by
    ext e
    simp only [mem_union]
    constructor
    · rintro ((h | h) | h | h)
      · exact (mem_sdiff.1 (hL₁H' (hL₂L₁ h))).1
      · exact hugeEdges_subset h
      · exact (mem_sdiff.1 (hL₁H' (hG₂L₁ h))).1
      · exact (mem_sdiff.1 (hG₁H' h)).1
    · intro he
      by_cases h : e ∈ hg
      · exact Or.inl (Or.inr h)
      · have : e ∈ G₁ ∪ L₁ := hGL ▸ mem_sdiff.2 ⟨he, h⟩
        rcases mem_union.1 this with h1 | h1
        · exact Or.inr (Or.inr h1)
        · rw [← hL₂G₂] at h1
          rcases mem_union.1 h1 with h2 | h2
          · exact Or.inl (Or.inl h2)
          · exact Or.inr (Or.inl h2)
  have hdPQ : Disjoint (L₂ ∪ hg) G₂ := disjoint_union_left.2 ⟨hL₂G₂d,
    disjoint_left.2 fun e he he' => hnh e (hL₁H' (hG₂L₁ he')) he⟩
  have hdPR : Disjoint (L₂ ∪ hg) G₁ := disjoint_union_left.2
    ⟨disjoint_left.2 fun e he he' => disjoint_left.1 hGLd he' (hL₂L₁ he),
     disjoint_left.2 fun e he he' => hnh e (hG₁H' he') he⟩
  have hdQR : Disjoint G₂ G₁ := disjoint_left.2 fun e he he' =>
    disjoint_left.1 hGLd he' (hG₂L₁ he)
  have hL₁large : ∀ e ∈ L₁, r₀ < #e := fun e he => by
    have heH := (mem_sdiff.1 (hL₁H' he)).1
    by_contra h
    exact disjoint_left.1 hGLd (hmedG₁ (mem_filter.2 ⟨heH, hsize e heH, not_lt.1 h⟩)) he
  refine typeB_of_split hH hβ hγ₁ hσ hr₁ hr₀ hβγ hvol (P := L₂ ∪ hg) (Q := G₂) (R := G₁)
    hPQR hdPQ hdPR hdQR
    subset_union_right hmedG₁ (fun e he => hL₁large e (hG₂L₁ he))
    (fun e he => hsize e (mem_sdiff.1 (hG₁H' he)).1) hsmall φ₁ hφ₁p hφ₁c hrk₂ hrk₁
    (fun e he => ?_) (fun e he => ?_) hroomQ hroomR hCmed hγ₂
  · -- `Q = G₂`
    have h1 := card_filter_add_predDeg_le (A := L₂) (G := G₂) (H := L₁) (rk := rk₂) (e := e)
      hL₂G₂d hL₂L₁ hG₂L₁ (fun h => disjoint_left.1 hL₂G₂d h he) fun a ha => hL₂G₂r a ha e he
    have h2 : #((L₂ ∪ hg).filter fun f => (f ∩ e).Nonempty) ≤
        #(L₂.filter fun f => (f ∩ e).Nonempty) + #hg := by
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
    have h3 : (predDeg G₂ rk₂ e : ℝ) + #((L₂ ∪ hg).filter fun f => (f ∩ e).Nonempty) ≤
        predDeg L₁ rk₂ e + #hg := by exact_mod_cast (by omega)
    have := hG₂ e he
    linarith
  · -- `R = G₁`
    have hPQ : (L₂ ∪ hg) ∪ G₂ = L₁ ∪ hg := by
      rw [union_right_comm, hL₂G₂]
    have h1 := card_filter_add_predDeg_le (A := L₁) (G := G₁) (H := H \ hg) (rk := rk₁) (e := e)
      hGLd.symm hL₁H' hG₁H' (fun h => disjoint_left.1 hGLd he h) fun a ha => hL₁G₁ a ha e he
    have h2 : #(((L₂ ∪ hg) ∪ G₂).filter fun f => (f ∩ e).Nonempty) ≤
        #(L₁.filter fun f => (f ∩ e).Nonempty) + #hg := by
      rw [hPQ, filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
    have h3 : (predDeg G₁ rk₁ e : ℝ) + #(((L₂ ∪ hg) ∪ G₂).filter fun f => (f ∩ e).Nonempty) ≤
        predDeg (H \ hg) rk₁ e + #hg := by exact_mod_cast (by omega)
    have := hG₁ e he
    linarith

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
