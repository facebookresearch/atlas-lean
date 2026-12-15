/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Reservoir
import MathlibExt.Combinatorics.LinearHypergraph.Counting
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph

/-!
# The regularising lemma (Lemma 10.6)

Lemma 10.6 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), numbered
as in arXiv v2: the small edges of $H$ outside a reservoir, together with singleton edges taken
from $H_{\mathrm{reg}}$, form a multi-hypergraph in which every vertex has degree
$(1 - \rho)(n - 1 \pm \beta n)$.

## Main results

* `degree_small_sdiff_le`: inequality (10.8), $d_{H_{\mathrm{small}} \setminus R}(w) \le
  (1 - \rho)(n - 1) + \xi n + 1$, from a lower bound on $d_R$.
* `reservoir_degree_bounds`: the degree bounds (10.9) and (10.11) for reservoirs of Types $A_1$,
  $A_2$ and $B$.
* `exists_regularised_of_degree_bounds`: the construction of $H'$ from these bounds.
* `lemma_10_6`: Lemma 10.6.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The degree of a vertex in a multi-hypergraph `Hs.disjSum T` of `H_reg`-type indices:
$d(w) = d_{H_s}(w) + |\{p \in T : p_1 = w\}|$. -/
private theorem mdegree_regEdge_disjSum (Hs : Finset (Finset V)) (T : Finset (V × ℕ)) (w : V) :
    mdegree regEdge (Hs.disjSum T) w = degree Hs w + (T.filter fun p => p.1 = w).card := by
  unfold mdegree degree
  have hset : (Hs.disjSum T).filter (fun i => w ∈ regEdge i) =
      (Hs.filter fun e => w ∈ e).disjSum (T.filter fun p => p.1 = w) := by
    ext i
    rcases i with e | p
    · simp only [mem_filter, inl_mem_disjSum, regEdge_inl]
    · simp only [mem_filter, inr_mem_disjSum, regEdge_inr, mem_singleton]
      exact and_congr_right fun _ => eq_comm
  rw [hset, card_disjSum]

/-- **Inequality (10.8).** Let $H$ be a linear hypergraph on $n \ge 1$ vertices,
$G = H^{(2)}$ and $R \subseteq E(G)$, with $0 \le \rho \le 1/2$, $\xi \ge 0$ and
$\rho n \ge 1$. If every vertex $w$ has $d_R(w) \ge \rho d_G(w) - \xi n$, or
$d_G(w) < (1 - \varepsilon) n$ with $3\rho \le \varepsilon$, then every vertex has
$d_{H_{\mathrm{small}} \setminus R}(w) \le (1 - \rho)(n - 1) + \xi n + 1$. -/
private theorem degree_small_sdiff_le {H Rres : Finset (Finset V)} (hH : IsLinear H)
    (hRG : Rres ⊆ twoEdges id H) {ρ ξ ε : ℝ} (r₁ : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hξ : 0 ≤ ξ) (hρn : 1 ≤ ρ * Fintype.card V)
    (hR : ∀ w, ρ * degree (twoEdges id H) w - ξ * Fintype.card V ≤ degree Rres w ∨
      ((degree (twoEdges id H) w : ℝ) < (1 - ε) * Fintype.card V ∧ 3 * ρ ≤ ε)) (w : V) :
    (degree ((smallEdges H r₁).filter fun e => e ∉ Rres) w : ℝ) ≤
      (1 - ρ) * (Fintype.card V - 1) + ξ * Fintype.card V + 1 := by
  set G := twoEdges id H with hG
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨w⟩
  -- split the edges at `w` by size
  have hsub : ((smallEdges H r₁).filter fun e => e ∉ Rres).filter (fun e => w ∈ e) ⊆
      ((G \ Rres).filter fun e => w ∈ e) ∪ (H.filter fun e => w ∈ e ∧ 3 ≤ e.card) ∪
        {{w}} := by
    intro e he
    simp only [mem_filter, smallEdges] at he
    obtain ⟨⟨⟨heH, -⟩, heR⟩, hwe⟩ := he
    simp only [mem_union, mem_filter, mem_singleton]
    have hpos : 1 ≤ e.card := card_pos.2 ⟨w, hwe⟩
    rcases Nat.lt_or_ge e.card 3 with h3 | h3
    · rcases (show e.card = 1 ∨ e.card = 2 by omega) with h1 | h2
      · right
        obtain ⟨a, rfl⟩ := card_eq_one.1 h1
        rw [mem_singleton.1 hwe]
      · left; left
        refine ⟨mem_sdiff.2 ⟨?_, heR⟩, hwe⟩
        rw [hG, twoEdges_id]
        exact mem_filter.2 ⟨heH, h2⟩
    · left; right
      exact ⟨heH, hwe, h3⟩
  have hD : degree ((smallEdges H r₁).filter fun e => e ∉ Rres) w ≤
      degree (G \ Rres) w + (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card + 1 := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := add_le_add (card_union_le _ _) (card_singleton _).le
      _ = _ := rfl
  have hGR : degree (G \ Rres) w + degree Rres w = degree G w := by
    rw [← degree_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset hRG]
  have hcount : degree G w + 2 * (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card ≤
      Fintype.card V - 1 := hH.degree_twoEdges_add_two_mul_le w
  have hD' : (degree ((smallEdges H r₁).filter fun e => e ∉ Rres) w : ℝ) ≤
      degree (G \ Rres) w + (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card + 1 := by
    exact_mod_cast hD
  have hGR' : (degree (G \ Rres) w : ℝ) + degree Rres w = degree G w := by exact_mod_cast hGR
  have hcount' : (degree G w : ℝ) + 2 * (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card ≤
      Fintype.card V - 1 := by
    have : degree G w + 2 * (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card + 1 ≤
        Fintype.card V := by omega
    have h' : ((degree G w + 2 * (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card + 1 : ℕ) : ℝ) ≤
        Fintype.card V := by exact_mod_cast this
    push_cast at h'
    linarith
  have hR0 : (0 : ℝ) ≤ degree Rres w := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card := Nat.cast_nonneg _
  have hξn : 0 ≤ ξ * Fintype.card V := by positivity
  rcases hR w with h | ⟨hlt, h3⟩
  · have hprod : 0 ≤ (1 / 2 - ρ) * ((Fintype.card V : ℝ) - 1 - degree G w) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hεn : 3 * ρ * Fintype.card V ≤ ε * Fintype.card V :=
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    nlinarith

/-- **Degree bounds (10.9) and (10.11) for reservoirs.** Let $R$ be a
$(\rho, \xi, \varepsilon, \mathcal V)$-reservoir of Type $A_1$ or $A_2$, or of Type $B$ with
$3\rho \le \varepsilon$, where $V(H) \in \mathcal V$, $\rho, \xi \ge 0$ and $\varepsilon \ge 0$.
Then every vertex $w$ has $d_R(w) \le \rho n + \xi n$, and either
$d_R(w) \ge \rho d_G(w) - \xi n$, or $d_G(w) < (1 - \varepsilon)n$ and $3\rho \le \varepsilon$. -/
private theorem reservoir_degree_bounds {H 𝒱 Rres : Finset (Finset V)} (h𝒱 : univ ∈ 𝒱)
    (hRG : Rres ⊆ twoEdges id H) {ρ ξ ε : ℝ} (hρ0 : 0 ≤ ρ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε)
    (htype : IsReservoirA1 H 𝒱 Rres ρ ξ ε ∨ IsReservoirA2 H 𝒱 Rres ρ ξ ε ∨
      (IsReservoirB H 𝒱 Rres ρ ξ ε ∧ 3 * ρ ≤ ε)) (w : V) :
    (ρ * degree (twoEdges id H) w - ξ * Fintype.card V ≤ degree Rres w ∨
      ((degree (twoEdges id H) w : ℝ) < (1 - ε) * Fintype.card V ∧ 3 * ρ ≤ ε)) ∧
    (degree Rres w : ℝ) ≤ ρ * Fintype.card V + ξ * Fintype.card V := by
  have hG2 : ∀ e ∈ twoEdges id H, e.card = 2 := fun e he => card_eq_two_of_mem_twoEdges he
  have hdG : (degree (twoEdges id H) w : ℝ) ≤ Fintype.card V := by
    have := degree_le_card_sub_one hG2 w
    have h' : degree (twoEdges id H) w ≤ Fintype.card V := this.trans (Nat.sub_le _ _)
    exact_mod_cast h'
  have hρdG : ρ * degree (twoEdges id H) w ≤ ρ * Fintype.card V :=
    mul_le_mul_of_nonneg_left hdG hρ0
  have hξn : 0 ≤ ξ * Fintype.card V := by positivity
  rcases htype with hA1 | hA2 | ⟨hB, h3⟩
  · have h := hA1.2.1 w
    rw [abs_le] at h
    exact ⟨Or.inl (by linarith), by linarith⟩
  · obtain ⟨Rabs, Rreg, rfl, -, -, hreg⟩ := hA2
    by_cases hwU : w ∈ nearFullVerts id H ε
    · have h := hreg.2.2.1 w hwU
      rw [abs_le] at h
      exact ⟨Or.inl (by linarith), by linarith⟩
    · obtain ⟨hlo, hhi⟩ := hreg.2.2.2 w hwU
      have hmax := le_max_left (ρ * (degree (twoEdges id H) w : ℝ))
        ((ρ - 20 * ε) * Fintype.card V)
      have hρε : 0 ≤ ρ * ε * Fintype.card V := by positivity
      refine ⟨Or.inl (by linarith), by nlinarith⟩
  · -- Type B: typicality with respect to `univ ∈ 𝒱`
    have hRG' : ∀ e ∈ Rres, e.card = 2 := fun e he => hG2 e (hRG he)
    have h := (hB.2.1 univ h𝒱 w).1
    rw [inter_univ, inter_univ, ← degree_eq_card_nbr hRG'] at h
    rw [abs_le] at h
    have hG'2 : ∀ e ∈ nearFullGraph id H ε, e.card = 2 := fun e he =>
      hG2 e (filter_subset _ _ he)
    have hcard : ((nbr (nearFullGraph id H ε) w).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast card_le_univ _
    refine ⟨?_, by nlinarith⟩
    by_cases hwU : w ∈ nearFullVerts id H ε
    · left
      have hnbr : nbr (nearFullGraph id H ε) w = nbr (twoEdges id H) w := by
        ext u
        simp only [mem_nbr, nearFullGraph, mem_filter, and_iff_left_iff_imp]
        intro _
        exact ⟨w, mem_inter.2 ⟨mem_insert_of_mem (mem_singleton_self w), hwU⟩⟩
      rw [hnbr, ← degree_eq_card_nbr hG2] at h
      linarith
    · right
      refine ⟨?_, h3⟩
      simp only [nearFullVerts, mem_highDeg, not_le] at hwU
      exact hwU

/-- **Construction of $H'$ in the proof of Lemma 10.6.** Let $H$ be a linear hypergraph on
$n \ge 3$ vertices, $R \subseteq E(H^{(2)})$, $0 \le \rho \le 1/4$, $0 < \beta \le 1/2$,
$0 \le \xi \le \beta/8$, $\beta r_1 \ge 8$ and $\beta n \ge 12$. If
$d_{H_{\mathrm{small}} \setminus R}(w) \le (1 - \rho)(n - 1) + \xi n + 1$ and
$d_R(w) \le \rho n + \xi n$ for every vertex $w$, then there is $H' \subseteq H_{\mathrm{reg}}$
consisting of the edges of $H_{\mathrm{small}} \setminus R$ and singleton edges with
$|d_{H'}(w) - (1 - \rho)(n - 1)| \le (1 - \rho)\beta n$ for every vertex $w$. -/
private theorem exists_regularised_of_degree_bounds {H Rres : Finset (Finset V)} (hH : IsLinear H)
    {ρ ξ β : ℝ} {r₁ : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 4) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hξβ : ξ ≤ β / 8) (hr₁ : 8 ≤ β * r₁) (hn : 12 ≤ β * Fintype.card V)
    (hn3 : 3 ≤ Fintype.card V)
    (h108 : ∀ w, (degree ((smallEdges H r₁).filter fun e => e ∉ Rres) w : ℝ) ≤
      (1 - ρ) * (Fintype.card V - 1) + ξ * Fintype.card V + 1)
    (hRup : ∀ w, (degree Rres w : ℝ) ≤ ρ * Fintype.card V + ξ * Fintype.card V) :
    ∃ s' ⊆ regIndex H,
      (∀ e, Sum.inl e ∈ s' ↔ e ∈ smallEdges H r₁ ∧ e ∉ Rres) ∧
      ∀ w, |(mdegree regEdge s' w : ℝ) - (1 - ρ) * (Fintype.card V - 1)| ≤
        (1 - ρ) * (β * Fintype.card V) := by
  set n := Fintype.card V with hn_def
  set Hs := (smallEdges H r₁).filter fun e => e ∉ Rres with hHs
  set k : ℕ := ⌊(1 - ρ) * ((n : ℝ) - 1) - β * n / 2⌋₊ with hk
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hx0 : 0 ≤ (1 - ρ) * ((n : ℝ) - 1) - β * n / 2 := by nlinarith
  have hk_lo : (1 - ρ) * ((n : ℝ) - 1) - β * n / 2 < k + 1 := Nat.lt_floor_add_one _
  have hk_hi : (k : ℝ) ≤ (1 - ρ) * ((n : ℝ) - 1) - β * n / 2 := Nat.floor_le hx0
  have hr₁pos : (0 : ℝ) < r₁ := by
    by_contra h
    have h' : (r₁ : ℝ) ≤ 0 := not_lt.1 h
    nlinarith
  -- degree bounds needed for `H' ⊆ H_reg`
  have hroom : ∀ w, k - degree Hs w ≤ n - 3 - degree H w := by
    intro w
    by_cases hkd : k ≤ degree Hs w
    · rw [Nat.sub_eq_zero_of_le hkd]
      exact Nat.zero_le _
    have hcover : H ⊆ Hs ∪ Rres ∪ largerEdges H r₁ := by
      intro e he
      simp only [mem_union, hHs, mem_filter, smallEdges, largerEdges]
      by_cases heR : e ∈ Rres
      · exact Or.inl (Or.inr heR)
      by_cases hsm : e.card ≤ r₁
      · exact Or.inl (Or.inl ⟨⟨he, hsm⟩, heR⟩)
      · exact Or.inr ⟨he, by omega⟩
    have hdH : degree H w ≤ degree Hs w + degree Rres w + degree (largerEdges H r₁) w := by
      have h1 := degree_mono hcover w
      have h2 := degree_union_le (Hs ∪ Rres) (largerEdges H r₁) w
      have h3 := degree_union_le Hs Rres w
      omega
    have hlarge := (hH.mono largerEdges_subset).degree_mul_le (v := w) (k := r₁ + 1)
      (fun e he _ => (mem_filter.1 he).2)
    simp only [Nat.add_sub_cancel] at hlarge
    have hlarge' : (degree (largerEdges H r₁) w : ℝ) * r₁ ≤ n := by
      have : degree (largerEdges H r₁) w * r₁ ≤ n := hlarge.trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hL : (degree (largerEdges H r₁) w : ℝ) ≤ β * n / 8 := by
      have hL0 : (0 : ℝ) ≤ degree (largerEdges H r₁) w := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hr₁ hL0]
    have hdH' : (degree H w : ℝ) ≤ degree Hs w + degree Rres w + degree (largerEdges H r₁) w := by
      exact_mod_cast hdH
    have hR := hRup w
    have hξn : ξ * n ≤ β * n / 8 := by
      have := mul_le_mul_of_nonneg_right hξβ (Nat.cast_nonneg n)
      linarith
    have hreal : (k : ℝ) + degree H w + 3 ≤ n + degree Hs w := by nlinarith
    have hnat : k + degree H w + 3 ≤ n + degree Hs w := by exact_mod_cast hreal
    omega
  set T : Finset (V × ℕ) := (univ ×ˢ range n).filter fun p => p.2 < k - degree Hs p.1 with hT
  have hfib : ∀ w, (T.filter fun p => p.1 = w).card = k - degree Hs w := by
    intro w
    have hset : T.filter (fun p => p.1 = w) = (range (k - degree Hs w)).image fun j => (w, j) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpT, hpw⟩ := mem_filter.1 hp
        obtain ⟨-, hp2⟩ := mem_filter.1 hpT
        refine mem_image.2 ⟨p.2, mem_range.2 (by rw [← hpw]; exact hp2), ?_⟩
        exact Prod.ext hpw.symm rfl
      · intro hp
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
        have hj' := mem_range.1 hj
        have := hroom w
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 ?_⟩, hj'⟩, rfl⟩
        omega
    rw [hset, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_range]
  refine ⟨Hs.disjSum T, ?_, ?_, ?_⟩
  · refine disjSum_mono ((filter_subset _ _).trans smallEdges_subset) ?_
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have := hroom p.1
    exact mem_filter.2 ⟨hp1, by omega⟩
  · intro e
    rw [inl_mem_disjSum, hHs, mem_filter]
  · intro w
    rw [mdegree_regEdge_disjSum, hfib]
    have hd := h108 w
    have h34 : 3 / 4 * (β * n) ≤ (1 - ρ) * (β * n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hξn : ξ * n ≤ β * n / 8 := by
      have := mul_le_mul_of_nonneg_right hξβ (Nat.cast_nonneg n)
      linarith
    rw [abs_le]
    by_cases hkd : k ≤ degree Hs w
    · rw [Nat.sub_eq_zero_of_le hkd, add_zero]
      have hkd' : (k : ℝ) ≤ degree Hs w := by exact_mod_cast hkd
      constructor <;> linarith
    · replace hkd := not_le.1 hkd
      rw [Nat.add_sub_cancel' hkd.le]
      constructor <;> linarith

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 10.6.** Regularising lemma. For all sufficiently small
$\beta, \varepsilon, \rho > 0$, then all sufficiently small $\xi > 0$ and all sufficiently large
natural numbers $r_1$ (depending on $\beta, \varepsilon, \rho$), and all sufficiently large $n$
(depending on all of them), the following holds; this is the paper's hierarchy $0 < 1/n_0 \ll \xi,
1/r_1 \ll \beta, \varepsilon, \rho \ll 1$. Let $V$ be a finite vertex set with $n = |V|$, let $H$ be
a linear hypergraph on $V$ (a set of subsets of $V$, any two distinct ones sharing at most one
vertex), and let $\mathcal V$ be a family of subsets of $V$ with $V \in \mathcal V$. Let
$G = H^{(2)}$ be the set of edges of $H$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Let
$R_{\mathrm{res}} \subseteq G$ be a $(\rho, \xi, \varepsilon, \mathcal V)$-reservoir of Type $A_1$
or of Type $A_2$, or a $(\rho, \xi, \varepsilon, \mathcal V)$-reservoir of Type $B$ with
$3\rho \le \varepsilon$. Then there is a multi-hypergraph $H' \subseteq H_{\mathrm{reg}}$ whose
edges from $H$ are exactly the edges $e \in H$ with $|e| \le r_1$ and $e \notin R_{\mathrm{res}}$
(the edges of $H_{\mathrm{small}} \setminus R_{\mathrm{res}}$), the remaining edges of $H'$ being
singleton edges of $H_{\mathrm{reg}}$, such that every vertex $w$ satisfies $\bigl|d_{H'}(w) - (1 -
\rho)(n - 1)\bigr| \le (1 - \rho) \beta n$, that is, $d_{H'}(w) = (1 - \rho)(n - 1 \pm \beta n)$.

Here $H_{\mathrm{reg}}$ (Definition 10.5) is the multi-hypergraph consisting of $H$ together with
$\max(0, n - 3 - d_H(w))$ copies of the singleton edge $\{w\}$ at each vertex $w$, and $d_{H'}(w)$
counts edges with multiplicity. The reservoir types are those of Definition 10.2: Type $A_1$ means a
$(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir; Type $A_2$ means $R_{\mathrm{res}} =
R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$, where $R_{\mathrm{abs}}$ is a
$(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$ that is lower
$(\rho/2, \xi, G')$-regular and $R_{\mathrm{reg}}$ is a $(\rho, \xi, \varepsilon, R_{\mathrm{abs}},
\mathcal V)$-regularising reservoir; Type $B$ means a $(\rho, \xi, \xi, \varepsilon)$-absorber for
$\mathcal V$. $R \subseteq G$ is a $(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir
(Definition 10.1) when $\bigl|d_R(v) - \rho\, d_G(v)\bigr| \le \xi n$ for every vertex $v$ and
$R \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$. Given a
$(\rho/2, \xi, \xi, \varepsilon)$-absorber $R_{\mathrm{abs}}$ for $\mathcal V$, a set
$R_{\mathrm{reg}}$ is a $(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising
reservoir (Definition 10.1) when $R_{\mathrm{reg}} \subseteq G \setminus R_{\mathrm{abs}}$ and
$R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ satisfies (R1)
$\bigl|d_{R_{\mathrm{res}}}(v) - \rho\, d_G(v)\bigr| \le \xi n$ for every $v \in U$ and (R2)
$\max(\rho\, d_G(w), (\rho - 20\varepsilon) n) \le d_{R_{\mathrm{res}}}(w) \le \rho (1 -
\varepsilon) n + \xi n$ for every vertex $w \notin U$. $R$ is lower $(\rho, \xi, G')$-regular
(Definition 9.3) when, for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, the number of
edges of $R \cap G'$ between $S$ and $T$ is at least $\rho\, e_{G'}(S, T) - \xi |S| |T|$. A
$(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$ (Definition
7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and
upper $(\rho, \xi, G')$-regular (Definition 7.1).

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 10.6. -/
theorem lemma_10_6 : Lemma106Statement := by
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))
    (prod_mem_prod (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)))] with p hp
  obtain ⟨β, ε, ρ⟩ := p
  simp only [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioi] at hp
  obtain ⟨⟨hβ0, hβ1⟩, hε0, hρ0, hρ1⟩ := hp
  dsimp only
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (show (0 : ℝ) < β / 8 by positivity))
    (eventually_ge_atTop ⌈8 / β⌉₊)] with q hq
  obtain ⟨ξ, r₁⟩ := q
  simp only [Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq] at hq
  obtain ⟨⟨hξ0, hξβ⟩, hr₁⟩ := hq
  dsimp only
  filter_upwards [eventually_ge_atTop ⌈12 / β + 1 / ρ + 3⌉₊] with n hn V _ _ hV H hH 𝒱 h𝒱 Rres
    hRG htype
  subst hV
  have hn' : 12 / β + 1 / ρ + 3 ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h12 : 12 / β ≤ Fintype.card V := by
    have : 0 < 1 / ρ := by positivity
    linarith
  have h1ρ : 1 / ρ ≤ Fintype.card V := by
    have : 0 < 12 / β := by positivity
    linarith
  have hr₁' : 8 / β ≤ (r₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr₁)
  have hbounds := reservoir_degree_bounds h𝒱 hRG hρ0.le hξ0.le hε0.le htype
  refine exists_regularised_of_degree_bounds hH hρ0.le hρ1.le hβ0 hβ1.le hξβ.le
    (by rwa [div_le_iff₀' hβ0] at hr₁') (by rwa [div_le_iff₀' hβ0] at h12)
    (by have : (3 : ℝ) ≤ Fintype.card V := by
          have : 0 < 12 / β := by positivity
          have : 0 < 1 / ρ := by positivity
          linarith
        exact_mod_cast this)
    (fun w => degree_small_sdiff_le hH hRG r₁ hρ0.le (by linarith) hξ0.le
      (by rwa [div_le_iff₀' hρ0] at h1ρ) (fun w => (hbounds w).1) w)
    (fun w => (hbounds w).2)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
