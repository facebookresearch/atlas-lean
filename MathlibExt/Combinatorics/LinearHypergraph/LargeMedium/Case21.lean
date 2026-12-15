/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Case22

/-!
# Theorem 6.1: the dense but not FPP-extremal case (Case 2.1)

Case 2.1 of the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618.
The dense set `W₂` of almost equal edge sizes is coloured by Corollary 6.5 and made bounded by
Proposition 6.8 (Claim 1); the remaining early edges $H_3 = (L_2 \setminus W_2) \cup
H_{\mathrm{huge}}$ have small volume, so a third reordering gives them few earlier neighbours
and they are coloured greedily with few new colours (Claim 2); `typeA_of_split` finishes
(Claim 3).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Theorem 6.1, Case 2.1.** Let $H$ be a linear hypergraph on a finite set of $n$
vertices, let $r_1, r_0, m_1, M$ be integers and $\beta, \gamma_1, \sigma, \gamma_2, \tau_3,
K_3, v_2$ reals with $\beta > 0$, $\sigma > 0$, $r_0 \ge 1$, $3\sigma \le 1$,
$\gamma_2/3 \le 1 - 3\sigma$, $\gamma_1 \le \sigma/2$, $r_0 \le \gamma_1 n$ and
$r_0 < \beta n/4$, and suppose every edge of $H$ has more than $r_1$ vertices. Assume (a) to (g)
below. Then $H$ has a Type A colouring.

(a) $H_{\mathrm{med}}$ has a $\gamma_1$-bounded proper edge colouring with natural-number
colours that uses at most $\gamma_1 n$ colours on $H_{\mathrm{med}}$.

(b) $H \setminus H_{\mathrm{huge}}$ is the disjoint union of $G_1$ and $L_1$, and
$\mathrm{rk}_1$ is a rank function injective on $G_1$ such that every edge of $L_1$ has smaller
rank than every edge of $G_1$ and $d^{\mathrm{rk}_1}_{H \setminus H_{\mathrm{huge}}}(e) \le
\gamma_2 n/3$ for every $e \in G_1$.

(c) $L_1$ is the disjoint union of $L_2$ and $G_2$, and $\mathrm{rk}_2$ is a rank function
injective on $G_2$ such that every edge of $L_2$ has smaller rank than every edge of $G_2$ and
$d^{\mathrm{rk}_2}_{L_1}(e) \le (1 - 3\sigma) n$ for every $e \in G_2$.

(d) $W_2 \subseteq L_2$ has a proper edge colouring with $m_1$ colours, and
$\mathrm{vol}(W_2) \ge v_2$.

(e) The set $F = (L_2 \setminus W_2) \cup H_{\mathrm{huge}}$ satisfies the conclusion of the
reordering lemma (Lemma 6.2) with $\tau_3$ and $K_3$: there is a rank function $\mathrm{rk}$
injective on $F$ such that either every $e \in F$ has $d^{\mathrm{rk}}_F(e) \le (1 - \tau_3) n$, or
for some $e^* \in F$ the set $W = \{f \in F : \mathrm{rk}(f) \le \mathrm{rk}(e^*), |f| \le
A|e^*|\}$, where $A = 1 + 3\tau_3^{1/4}K_3^4$, satisfies $|e| \le A|f|$ for all $e, f \in W$ and
$\mathrm{vol}(W) \ge (1 - \tau_3 - 7\tau_3^{1/4}/K_3)^2/A$, every $f \in F$ with $\mathrm{rk}(f) >
\mathrm{rk}(e^*)$ has $d^{\mathrm{rk}}_F(f) \le (1 - \tau_3) n$, and $|e| \le |f|$ for all $e, f \in
F$ with $\mathrm{rk}(f) \le \mathrm{rk}(e) \le \mathrm{rk}(e^*)$. Here $\tau_3^{1/4}$ is the real
power (the fourth root when $\tau_3 \ge 0$) and $\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} /
\binom{n}{2}$.

(f) $1 - v_2 < (1 - \tau_3 - 7\tau_3^{1/4}/K_3)^2/(1 + 3\tau_3^{1/4}K_3^4)$,
$(1 - \tau_3) n + N_\beta + n/(\beta r_0/10) < M$ and
$m_1 + 2n/((\beta/5)^2 r_0) + M \le \lceil (1 - 3\sigma/2) n \rceil - 1$.

(g) $|H_{\mathrm{huge}}| \le \sigma n$ and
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
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), proof of Theorem 6.1, Case 2.1. -/
theorem thm61_case21 [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ}
    {β γ₁ σ γ₂ τ₃ K₃ v₂ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hr₀ : 1 ≤ r₀)
    (hsize : ∀ e ∈ H, r₁ < #e)
    (hmed : ∃ φ : Finset V → ℕ, IsProperEdgeColoring (mediumEdges H r₁ r₀) φ ∧
      IsBoundedColoring (mediumEdges H r₁ r₀) φ γ₁ ∧
      (((mediumEdges H r₁ r₀).image φ).card : ℝ) ≤ γ₁ * Fintype.card V)
    {G₁ L₁ L₂ G₂ W₂ : Finset (Finset V)} (hGL : G₁ ∪ L₁ = H \ hugeEdges H β)
    (hGLd : Disjoint G₁ L₁) (hL₂G₂ : L₂ ∪ G₂ = L₁) (hL₂G₂d : Disjoint L₂ G₂) (hW₂ : W₂ ⊆ L₂)
    {rk₁ rk₂ : Finset V → ℕ} (hrk₁ : Set.InjOn rk₁ G₁) (hrk₂ : Set.InjOn rk₂ G₂)
    (hG₁ : ∀ e ∈ G₁, (predDeg (H \ hugeEdges H β) rk₁ e : ℝ) ≤ γ₂ / 3 * Fintype.card V)
    (hL₁G₁ : ∀ a ∈ L₁, ∀ e ∈ G₁, rk₁ a < rk₁ e)
    (hG₂ : ∀ e ∈ G₂, (predDeg L₁ rk₂ e : ℝ) ≤ (1 - 3 * σ) * Fintype.card V)
    (hL₂G₂r : ∀ a ∈ L₂, ∀ e ∈ G₂, rk₂ a < rk₂ e)
    {m₁ M : ℕ} (hW₂c : EdgeColorable W₂ m₁) (hvW : v₂ ≤ vol W₂)
    (hR3 : ReorderConclusion τ₃ K₃ ((L₂ \ W₂) ∪ hugeEdges H β))
    (hv₃ : 1 - v₂ < (1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃) ^ 2 /
      (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4))
    (hM : (1 - τ₃) * Fintype.card V + #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) < M)
    (hcols : (m₁ : ℝ) + 2 * Fintype.card V / ((β / 5) ^ 2 * r₀) + M ≤
      ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1)
    (hγ₂ : γ₂ / 3 ≤ 1 - 3 * σ) (hσ1 : 3 * σ ≤ 1)
    (hroom : (#(hugeEdges H β) : ℝ) + #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) + 1 < σ / 2 * Fintype.card V)
    (hhugeσ : (#(hugeEdges H β) : ℝ) ≤ σ * Fintype.card V)
    (hγ₁σ : γ₁ ≤ σ / 2) (hr₀γ : (r₀ : ℝ) ≤ γ₁ * Fintype.card V)
    (hr₀β : (r₀ : ℝ) < β * Fintype.card V / 4) :
    ∃ c, IsTypeAColoring H r₁ r₀ β γ₁ σ c := by
  classical
  set hg := hugeEdges H β with hhg
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hL₁H' : L₁ ⊆ H \ hg := hGL ▸ subset_union_right
  have hG₁H' : G₁ ⊆ H \ hg := hGL ▸ subset_union_left
  have hL₂L₁ : L₂ ⊆ L₁ := hL₂G₂ ▸ subset_union_left
  have hG₂L₁ : G₂ ⊆ L₁ := hL₂G₂ ▸ subset_union_right
  have hL₁H : L₁ ⊆ H := hL₁H'.trans sdiff_subset
  have hnh : ∀ e ∈ H \ hg, e ∉ hg := fun e he => (mem_sdiff.1 he).2
  have hhugeL : ∀ e ∈ hg, r₀ < #e := fun e he => by
    have := (mem_filter.1 he).2
    have : (r₀ : ℝ) < #e := by linarith
    exact_mod_cast this
  -- the parts
  set WL := W₂.filter fun e => r₀ < #e with hWL
  set H3 := (L₂ \ W₂) ∪ hg with hH3
  set H3L := H3.filter fun e => r₀ < #e with hH3L
  set X := (L₂ ∪ hg).filter fun e => r₀ < #e with hX
  set Y := (G₂ ∪ G₁).filter fun e => r₀ < #e with hY
  have hWLH : WL ⊆ H := (filter_subset _ _).trans (hW₂.trans (hL₂L₁.trans hL₁H))
  have hH3H : H3 ⊆ H := union_subset (sdiff_subset.trans (hL₂L₁.trans hL₁H)) hugeEdges_subset
  have hdW3 : Disjoint W₂ H3 := disjoint_union_right.2 ⟨disjoint_sdiff,
    disjoint_left.2 fun e he he' => hnh e (hL₁H' (hL₂L₁ (hW₂ he))) he'⟩
  have hXsplit : X = WL ∪ H3L := by
    ext e
    simp only [hX, hWL, hH3L, hH3, mem_filter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨h | h, hl⟩
      · by_cases hw : e ∈ W₂
        · exact Or.inl ⟨hw, hl⟩
        · exact Or.inr ⟨Or.inl ⟨h, hw⟩, hl⟩
      · exact Or.inr ⟨Or.inr h, hl⟩
    · rintro (⟨hw, hl⟩ | ⟨h | h, hl⟩)
      · exact ⟨Or.inl (hW₂ hw), hl⟩
      · exact ⟨Or.inl h.1, hl⟩
      · exact ⟨Or.inr h, hl⟩
  have hdWL3 : Disjoint WL H3L := disjoint_filter_filter hdW3
  -- Claim 1: `W₂`
  obtain ⟨c₁, hc₁p, hc₁b, hc₁n⟩ := exists_isBoundedColoring_of_edgeColorable (hH.mono hWLH)
    (r := r₀) hr₀ (fun e he => (mem_filter.1 he).2) (by positivity : 0 < β / 5)
    (hW₂c.mono (filter_subset _ _))
  obtain ⟨φ', hφ'r, hφ'iff⟩ := exists_relabel WL c₁ 0
  set m' := #(WL.image c₁) with hm'
  have hφ'p : IsProperEdgeColoring WL φ' := IsProperEdgeColoring.of_iff hc₁p hφ'iff
  have hφ'b : IsBoundedColoring WL φ' (β / 5) := IsBoundedColoring.of_iff hc₁b hφ'iff
  -- Claim 2: `H₃`
  obtain ⟨rk₃, hrk₃, hR3a | ⟨e', he', -, hvol', -, -⟩⟩ := hR3
  swap
  · exfalso
    have h1 := vol_mono (filter_subset (fun f => rk₃ f ≤ rk₃ e' ∧
      (f.card : ℝ) ≤ (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4) * e'.card) H3)
    have h2 : vol W₂ + vol H3 ≤ 1 := by
      rw [← vol_union hdW3]
      exact hH.vol_le_one (union_subset (hW₂.trans (hL₂L₁.trans hL₁H)) hH3H)
    linarith
  obtain ⟨φ'', hφ''p, hφ''L, hφ''b⟩ := exists_isBoundedColoring_of_lists (H := H3L) (hH.mono
    ((filter_subset _ _).trans hH3H)) (hrk₃.mono (filter_subset _ _)) (r := r₀ + 1) (by omega)
    (fun e he => (mem_filter.1 he).2) (by positivity : 0 < β / 5)
    (fun _ => Ico m' (m' + M)) fun e he => by
      have h1 : (predDeg H3L rk₃ e : ℝ) ≤ predDeg H3 rk₃ e := by
        exact_mod_cast predDeg_mono (filter_subset _ _) rk₃ e
      have h2 := hR3a e (mem_filter.1 he).1
      have h3 : (#(H3L.filter fun e => β / 5 * Fintype.card V / 2 < #e) : ℝ) ≤
          #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) := by
        exact_mod_cast card_le_card (filter_subset_filter _ ((filter_subset _ _).trans hH3H))
      have hr : ((r₀ + 1 - 1 : ℕ) : ℝ) = r₀ := by simp
      rw [hr, Nat.card_Ico, Nat.add_sub_cancel_left]
      linarith
  -- the colouring of `X`
  set φX := glue WL φ' φ'' with hφX
  have hφ''r : ∀ e ∈ H3L, m' ≤ φ'' e ∧ φ'' e < m' + M := fun e he => mem_Ico.1 (hφ''L e he)
  have hφXp : IsProperEdgeColoring X φX := by
    rw [hXsplit]
    exact IsProperEdgeColoring.glue hφ'p hφ''p fun a ha b hb _ h => by
      have := (hφ'r a ha).2
      have := (hφ''r b hb).1
      omega
  have hXv : ∀ e ∈ X, φX e < m' + M := by
    intro e he
    rw [hXsplit] at he
    rcases mem_union.1 he with h | h
    · rw [hφX, glue_of_mem h]
      have := (hφ'r e h).2
      omega
    · rw [hφX, glue_of_notMem (disjoint_right.1 hdWL3 h)]
      exact (hφ''r e h).2
  have hφXb : IsBoundedColoring X φX (β / 5) := by
    intro i
    have hsub := colorClass_glue_subset WL H3L φ' φ'' i
    rw [← hXsplit] at hsub
    have hsub' : colorClass X φX i ⊆ colorClass WL φ' i ∨ colorClass X φX i ⊆
        colorClass H3L φ'' i := by
      rcases lt_or_ge i m' with hi | hi
      · left
        intro e he
        rcases mem_union.1 (hsub he) with h | h
        · exact h
        · exfalso
          have := (hφ''r e (mem_colorClass.1 h).1).1
          rw [(mem_colorClass.1 h).2] at this
          omega
      · right
        intro e he
        rcases mem_union.1 (hsub he) with h | h
        · exfalso
          have := (hφ'r e (mem_colorClass.1 h).1).2
          rw [(mem_colorClass.1 h).2] at this
          omega
        · exact h
    rcases hsub' with h | h
    · have hc : (#(covered id (colorClass X φX i)) : ℝ) ≤ #(covered id (colorClass WL φ' i)) := by
        exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ h)
      rcases hφ'b i with h1 | h1
      · exact Or.inl ((card_le_card h).trans h1)
      · exact Or.inr (hc.trans h1)
    · have hc : (#(covered id (colorClass X φX i)) : ℝ) ≤
          #(covered id (colorClass H3L φ'' i)) := by
        exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ h)
      rcases hφ''b i with h1 | h1
      · exact Or.inl ((card_le_card h).trans h1)
      · exact Or.inr (hc.trans h1)
  -- Claim 3: the ordering of `Y`
  set rk := appendRank G₂ rk₂ rk₁ with hrk
  have hdQR : Disjoint G₂ G₁ := disjoint_left.2 fun e he he' =>
    disjoint_left.1 hGLd he' (hG₂L₁ he)
  have hinj : Set.InjOn rk (G₂ ∪ G₁ : Finset (Finset V)) := appendRank_injOn hrk₂ hrk₁
  have hdegY : ∀ e ∈ Y, (predDeg Y rk e : ℝ) + #(X.filter fun f => (f ∩ e).Nonempty) ≤
      (1 - 2 * σ) * Fintype.card V := by
    intro e he
    have heQR := (mem_filter.1 he).1
    have h0 : predDeg Y rk e ≤ predDeg (G₂ ∪ G₁) rk e := predDeg_mono (filter_subset _ _) rk e
    have hX1 : #(X.filter fun f => (f ∩ e).Nonempty) ≤
        #(L₂.filter fun f => (f ∩ e).Nonempty) + #hg := by
      refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
    by_cases heQ : e ∈ G₂
    · have h1 : predDeg (G₂ ∪ G₁) rk e ≤ predDeg G₂ rk₂ e := predDeg_appendRank_of_mem heQ
      have h2 := card_filter_add_predDeg_le (A := L₂) (G := G₂) (H := L₁) (rk := rk₂) (e := e)
        hL₂G₂d hL₂L₁ hG₂L₁ (fun h => disjoint_left.1 hL₂G₂d h heQ) fun a ha => hL₂G₂r a ha e heQ
      have h3 : (predDeg Y rk e : ℝ) + #(X.filter fun f => (f ∩ e).Nonempty) ≤
          predDeg L₁ rk₂ e + #hg := by exact_mod_cast (by omega)
      have := hG₂ e heQ
      linarith
    · have heR : e ∈ G₁ := (mem_union.1 heQR).resolve_left heQ
      have h1 : predDeg (G₂ ∪ G₁) rk e ≤
          #(G₂.filter fun g => g ≠ e ∧ (g ∩ e).Nonempty) + predDeg G₁ rk₁ e :=
        predDeg_appendRank_of_notMem heQ
      have hG2 : #(G₂.filter fun g => g ≠ e ∧ (g ∩ e).Nonempty) ≤
          #(G₂.filter fun g => (g ∩ e).Nonempty) :=
        card_le_card fun g hg => by
          rw [mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.2⟩
      have hL1 : #(L₂.filter fun f => (f ∩ e).Nonempty) +
          #(G₂.filter fun g => (g ∩ e).Nonempty) ≤ #(L₁.filter fun f => (f ∩ e).Nonempty) := by
        rw [← card_union_of_disjoint (disjoint_filter_filter hL₂G₂d), ← filter_union, hL₂G₂]
      have h2 := card_filter_add_predDeg_le (A := L₁) (G := G₁) (H := H \ hg) (rk := rk₁)
        (e := e) hGLd.symm hL₁H' hG₁H' (fun h => disjoint_left.1 hGLd heR h)
        fun a ha => hL₁G₁ a ha e heR
      have h3 : (predDeg Y rk e : ℝ) + #(X.filter fun f => (f ∩ e).Nonempty) ≤
          predDeg (H \ hg) rk₁ e + #hg := by exact_mod_cast (by omega)
      have := hG₁ e heR
      nlinarith [mul_le_mul_of_nonneg_right hγ₂ hn0]
  have hXY : X ∪ Y = largeEdges H r₀ := by
    ext e
    simp only [hX, hY, largeEdges, mem_union, mem_filter]
    constructor
    · rintro (⟨h, hl⟩ | ⟨h, hl⟩)
      · rcases h with h | h
        · exact ⟨hL₁H (hL₂L₁ h), hl⟩
        · exact ⟨hugeEdges_subset h, hl⟩
      · rcases h with h | h
        · exact ⟨hL₁H (hG₂L₁ h), hl⟩
        · exact ⟨(mem_sdiff.1 (hG₁H' h)).1, hl⟩
    · rintro ⟨he, hl⟩
      by_cases h : e ∈ hg
      · exact Or.inl ⟨Or.inr h, hl⟩
      · have : e ∈ G₁ ∪ L₁ := hGL ▸ mem_sdiff.2 ⟨he, h⟩
        rcases mem_union.1 this with h1 | h1
        · exact Or.inr ⟨Or.inr h1, hl⟩
        · rw [← hL₂G₂] at h1
          rcases mem_union.1 h1 with h2 | h2
          · exact Or.inl ⟨Or.inl h2, hl⟩
          · exact Or.inr ⟨Or.inl h2, hl⟩
  have hdXY : Disjoint X Y := disjoint_filter_filter (disjoint_union_left.2
    ⟨disjoint_union_right.2 ⟨hL₂G₂d, disjoint_left.2 fun e he he' =>
      disjoint_left.1 hGLd he' (hL₂L₁ he)⟩,
     disjoint_union_right.2 ⟨disjoint_left.2 fun e he he' => hnh e (hL₁H' (hG₂L₁ he')) he,
      disjoint_left.2 fun e he he' => hnh e (hG₁H' he') he⟩⟩)
  have hL : (1 - 3 * σ / 2) * Fintype.card V - 1 ≤
      ((⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil ((1 - 3 * σ / 2) * Fintype.card V)
    rcases Nat.eq_zero_or_pos ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ with h0 | h0
    · rw [h0] at h1 ⊢
      simp only [Nat.cast_zero] at h1
      simp only [zero_tsub, Nat.cast_zero]
      linarith
    · rw [Nat.cast_sub h0, Nat.cast_one]
      linarith
  have hLle : ((⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 : ℕ) : ℝ) ≤
      (1 - 3 * σ / 2) * Fintype.card V := by
    have hpos : (0 : ℝ) ≤ (1 - 3 * σ / 2) * Fintype.card V := by nlinarith
    rcases Nat.eq_zero_or_pos ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ with h0 | h0
    · rw [h0]
      simp only [zero_tsub, Nat.cast_zero]
      exact hpos
    · rw [Nat.cast_sub h0, Nat.cast_one]
      have := Nat.ceil_lt_add_one hpos
      linarith
  have hm'R : (m' : ℝ) ≤ m₁ + 2 * Fintype.card V / ((β / 5) ^ 2 * r₀) := hc₁n
  have hXL : ∀ e ∈ X, φX e < ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 := fun e he => by
    have h1 := hXv e he
    have h2 : (m' : ℝ) + M ≤ ((⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ with h0 | h0
      · rw [h0] at hcols ⊢
        simp only [Nat.cast_zero, zero_sub] at hcols
        have : (0 : ℝ) ≤ 2 * Fintype.card V / ((β / 5) ^ 2 * r₀) := by positivity
        have : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
        linarith
      · rw [Nat.cast_sub h0, Nat.cast_one]
        linarith
    have h3 : m' + M ≤ ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 := by exact_mod_cast h2
    omega
  refine typeA_of_split hH hβ hσ hr₀ hsize hmed hXY hdXY (Or.inr fun e he =>
      mem_filter.2 ⟨mem_union_right _ he, hhugeL e he⟩) φX hφXp hφXb hXL
    (hinj.mono (filter_subset _ _)) hdegY hL (by nlinarith) hroom hr₀γ hr₀β

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
