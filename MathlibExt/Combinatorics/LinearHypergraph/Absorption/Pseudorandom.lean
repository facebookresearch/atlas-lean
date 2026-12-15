/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Absorption.Basic
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption

/-!
# Absorption for pseudorandom matchings

Lemma 7.6 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698): edge-disjoint
matchings $N_1, \dots, N_k$ that are absorbable by pseudorandomness extend, through edges of the
absorber $R$, to matchings with perfect coverage of $U$ when $|U| \le n/100$.

Each $N_i$ is extended by a matching of $R$ between $U \setminus V(N_i)$ and
$V \setminus (U \cup V(N_i))$, avoiding the edges already used (Observation 7.8 through
`exists_matching_covering_of_isAbsorber`).

## Main results

* `lemma_7_6_of_le`: Lemma 7.6 with explicit constants.
* `lemma_7_6`: Lemma 7.6, the statement `Lemma76Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Topology

/-- **Absorption when $U$ is small, with explicit constants** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma
7.6). Let $\rho, \varepsilon, \gamma, \kappa, \xi$ be real numbers with $0 < \rho \le 1$,
$\varepsilon \le 1/100$ (no lower bound on $\varepsilon$ is assumed), $0 < \gamma \le \rho/1000$,
$0 \le \kappa \le \gamma\rho/1000$ and $0 \le \xi \le \kappa$. Let $V$ be a finite vertex set with
$n = |V|$ and let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on $V$: an indexed family of
vertex sets over a finite index set $s$ with $|E_i \cap E_j| \le 1$ for all distinct $i, j \in s$.
Let $G = H^{(2)}$ be the graph of the edges $E_i$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Assume
$n \ge 1$. Let $R \subseteq G$, let $k$ be a natural number with $k \le \kappa n$, and let
$N_1, \dots, N_k$ be edge-disjoint matchings such that each $(H, N_i, R, \emptyset)$ is $(\rho,
\varepsilon, \gamma, \kappa, \xi)$-absorbable by pseudorandomness. If $|U| \le n/100$, then there
are edge-disjoint matchings $N_1', \dots, N_k'$ with $N_i \subseteq N_i'$ and $E_j \in R$ for every
$j \in N_i' \setminus N_i$, having perfect coverage of $U$.

Matchings are sets of indices: $N \subseteq s$ is a matching when the edges $E_j$, $j \in N$, are
pairwise disjoint, and $V(N) = \bigcup_{j \in N} E_j$; matchings $N_1, \dots, N_k$ are edge-disjoint
when each is a matching contained in $s$ and they are pairwise disjoint as sets of indices. A
$(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$ (Definition
7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and
upper $(\rho, \xi, G')$-regular (Definition 7.1). $(H, N, R, S)$ is $(\rho, \varepsilon, \gamma,
\kappa, \xi)$-absorbable by pseudorandomness (Definition 7.5) when $S \subseteq U$, $R \subseteq G$,
$N \subseteq s$ is a matching with $E_j \notin R$ for every $j \in N$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$ such that $\bigl||X \setminus V(N)| - \gamma |X|\bigr| \le
\kappa n$ for every $X$ in $\mathcal F(R) \cup \{U, S\}$, where $\mathcal F(R) = \{N_R(u) \cap U : u
\in U\} \cup \{N_R(u) \setminus U : u \in U\}$. The family $(N_i')$ has perfect coverage of $U$ when
$U \subseteq V(N_i')$ for every $i$.

The paper states the lemma for a hierarchy of constants; this version fixes explicit constants.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 7.6. -/
theorem lemma_7_6_of_le {ρ ε γ κ ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε1 : ε ≤ 1 / 100)
    (hγ : 0 < γ) (hγρ : γ ≤ ρ / 1000) (hκ : 0 ≤ κ) (hκγ : κ ≤ γ * ρ / 1000) (hξ : 0 ≤ ξ)
    (hξκ : ξ ≤ κ) {V : Type*} [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    {ι : Type*} [DecidableEq ι] (E : ι → Finset V) (s : Finset ι) (hlin : IsLinearFam E s)
    (R : Finset (Finset V)) (hR : R ⊆ twoEdges E s) (k : ℕ)
    (hk : (k : ℝ) ≤ κ * Fintype.card V) (N : Fin k → Finset ι) (hN : IsMatchingSystem E s N)
    (habs : ∀ i, AbsorbableByPseudorandomness E s (N i) R ∅ ρ ε γ κ ξ)
    (hU : ((nearFullVerts E s ε).card : ℝ) ≤ Fintype.card V / 100) :
    ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
      (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
      PerfectCoverage E N' (nearFullVerts E s ε) := by
  classical
  have hnr : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by linarith
  have hNR : ∀ i, ∀ j ∈ N i, E j ∉ R := fun i => by
    obtain ⟨𝒱, hb, -⟩ := habs i
    exact hb.2.2.2.2.2.2.2
  obtain ⟨N', hN', hsub, hcov⟩ := exists_extension_of_step hlin hR hN hNR
    (nearFullVerts E s ε) (fun _ => ∅) (by
    intro i F hF
    obtain ⟨𝒱, hb, hpr⟩ := habs i
    have habsR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε := hb.2.2.2.2.2.2.1
    have hU𝒱 : nearFullVerts E s ε ∈ 𝒱 := hb.2.2.2.2.1
    have hξρ : ξ ≤ ρ := by
      have : γ * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      linarith
    have hγρn : 0 < γ * ρ * Fintype.card V := mul_pos (mul_pos hγ hρ) (by linarith)
    have hκn : κ * Fintype.card V ≤ γ * ρ / 1000 * Fintype.card V :=
      mul_le_mul_of_nonneg_right hκγ hn0
    have hD : ∀ a ∈ nearFullVerts E s ε \ covered E (N i), γ * ρ * Fintype.card V / 2 ≤
        ((nbr R a ∩ ((univ \ nearFullVerts E s ε) \ covered E (N i))).filter
          fun b => ({b, a} : Finset V) ∉ F).card := by
      intro a ha
      have haU : a ∈ nearFullVerts E s ε := (Finset.mem_sdiff.1 ha).1
      have e1 := card_nbr_inter_sub_degree_le habsR.card_eq_two F a
        ((univ \ nearFullVerts E s ε) \ covered E (N i))
      have e2 : (degree F a : ℝ) ≤ κ * Fintype.card V := le_trans (by exact_mod_cast hF a) hk
      have hBeq : nbr R a ∩ ((univ \ nearFullVerts E s ε) \ covered E (N i)) =
          (nbr R a \ nearFullVerts E s ε) \ covered E (N i) := by
        ext x
        simp only [mem_inter, Finset.mem_sdiff, mem_univ, true_and]
        tauto
      have e3 := (hpr.bounds (nbr_sdiff_mem_family ∅ haU)).1
      have e4 := habsR.le_card_nbr_sdiff hU𝒱 haU
      have e5 := sub_le_card_sdiff (le_card_nbr_twoEdges haU) (nearFullVerts E s ε)
      rw [hBeq] at e1 ⊢
      have f0 : ε * Fintype.card V ≤ 1 / 100 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hε1 hn0
      have f1 : (98 / 100 : ℝ) * Fintype.card V ≤
          (nbr (twoEdges E s) a \ nearFullVerts E s ε).card := by linarith
      have f2 := mul_le_mul_of_nonneg_left f1 hρ.le
      have f3 : 10 * γ * Fintype.card V ≤ ρ / 100 * Fintype.card V :=
        mul_le_mul_of_nonneg_right (by linarith) hn0
      have f4 : (97 / 100 : ℝ) * ρ * Fintype.card V ≤ (nbr R a \ nearFullVerts E s ε).card := by
        linarith
      have f5 := mul_le_mul_of_nonneg_left f4 hγ.le
      linarith
    have hA := (hpr.bounds (mem_insert_self _ _)).2
    obtain ⟨M, hMR, hMF, hMm, hAcov, hMsub⟩ := exists_matching_covering_of_isAbsorber habsR
      hρ.le hξ F (A := nearFullVerts E s ε \ covered E (N i))
      (B := (univ \ nearFullVerts E s ε) \ covered E (N i)) sdiff_subset
      (disjoint_left.2 fun x hx hxU => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).2 hxU) hD (by
        have : ξ * Fintype.card V ≤ γ * ρ / 1000 * Fintype.card V :=
          mul_le_mul_of_nonneg_right (by linarith) hn0
        linarith) (by
        have g1 : (ρ + ξ) * ((nearFullVerts E s ε \ covered E (N i)).card : ℝ) ≤
            (2 * ρ) * (nearFullVerts E s ε \ covered E (N i)).card :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have g2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * ρ by linarith)
        have g3 : ρ * (γ * (nearFullVerts E s ε).card) ≤ ρ * (γ * (Fintype.card V / 100)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hγ.le) hρ.le
        have g4 : ρ * (κ * Fintype.card V) ≤ 1 * (κ * Fintype.card V) :=
          mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hκ hn0)
        linarith)
    refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
    · refine disjoint_left.2 fun x hx hxW => ?_
      rcases mem_union.1 (hMsub hx) with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxW
      · exact (Finset.mem_sdiff.1 h).2 hxW
    · intro x hx
      rw [Finset.mem_sdiff, mem_union, not_or] at hx
      exact absurd (hAcov (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩)) hx.2.2)
  exact ⟨N', hN', hsub, perfectCoverage_of_sdiff_eq_empty hcov⟩

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.6.** Absorption when $U$ is small. The constants
follow the paper's hierarchy $0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$:
the statement holds for all sufficiently small $\rho, \varepsilon > 0$, then all sufficiently small
$\gamma > 0$ (the threshold depending on $\rho, \varepsilon$), then all sufficiently small
$\kappa > 0$ (depending on $\rho, \varepsilon, \gamma$), then all sufficiently small $\xi > 0$
(depending on $\rho, \varepsilon, \gamma, \kappa$), and all sufficiently large $n$ (depending on all
five). Let $V$ be a finite vertex set with $n = |V|$ and let $H = (E_i)_{i \in s}$ be a linear
multi-hypergraph on $V$: an indexed family of vertex sets over a finite index set $s$ with
$|E_i \cap E_j| \le 1$ for all distinct $i, j \in s$. Let $G = H^{(2)}$ be the graph of the edges
$E_i$ with exactly two vertices, $U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of
edges of $G$ that meet $U$. Let $R \subseteq G$, let $k$ be a natural number with $k \le \kappa n$,
and let $N_1, \dots, N_k$ be edge-disjoint matchings such that each $(H, N_i, R, \emptyset)$ is
$(\rho, \varepsilon, \gamma, \kappa, \xi)$-absorbable by pseudorandomness. If $|U| \le n/100$, then
there are edge-disjoint matchings $N_1', \dots, N_k'$ with $N_i \subseteq N_i'$ and $E_j \in R$ for
every $j \in N_i' \setminus N_i$, having perfect coverage of $U$.

Matchings are sets of indices: $N \subseteq s$ is a matching when the edges $E_j$, $j \in N$, are
pairwise disjoint, and $V(N) = \bigcup_{j \in N} E_j$; matchings $N_1, \dots, N_k$ are edge-disjoint
when each is a matching contained in $s$ and they are pairwise disjoint as sets of indices. A
$(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$ (Definition
7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and
upper $(\rho, \xi, G')$-regular (Definition 7.1). $(H, N, R, S)$ is $(\rho, \varepsilon, \gamma,
\kappa, \xi)$-absorbable by pseudorandomness (Definition 7.5) when $S \subseteq U$, $R \subseteq G$,
$N \subseteq s$ is a matching with $E_j \notin R$ for every $j \in N$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$ such that $\bigl||X \setminus V(N)| - \gamma |X|\bigr| \le
\kappa n$ for every $X$ in $\mathcal F(R) \cup \{U, S\}$, where $\mathcal F(R) = \{N_R(u) \cap U : u
\in U\} \cup \{N_R(u) \setminus U : u \in U\}$. The family $(N_i')$ has perfect coverage of $U$ when
$U \subseteq V(N_i')$ for every $i$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 7.6. -/
theorem lemma_7_6 : Lemma76Statement := by
  have h1 : ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ρε ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 100) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [h1] with ρε hρε
  rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo] at hρε
  obtain ⟨⟨hρ0, hρ1⟩, -, hε1⟩ := hρε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρε.1 / 1000 by positivity)] with γ hγ
  have hγ0 : 0 < γ := hγ.1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < γ * ρε.1 / 1000 by positivity)] with κ hκ
  filter_upwards [Ioo_mem_nhdsGT hκ.1] with ξ hξ
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  intro V _ _ hV ι _ E s hlin R hR k hk N hN habs hU
  subst hV
  exact lemma_7_6_of_le hρ0 hρ1.le hε1.le hγ0 hγ.2.le hκ.1.le hκ.2.le hξ.1.le hξ.2.le hn E s
    hlin R hR k hk N hN habs hU

/-- **Absorption when $U$ is large, with explicit constants** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma
7.7). Let $\rho, \varepsilon, \gamma, \kappa, \xi$ be real numbers with $0 < \rho \le 1$,
$0 < \varepsilon \le 10^{-4}$, $0 < \gamma \le \rho\varepsilon/20$, $0 \le \kappa \le
\min(\gamma^2/4, \gamma\rho\varepsilon/10)$ and $0 < \xi \le \gamma\rho/4800$. Let $V$ be a finite
vertex set with $n = |V|$ and let $H = (E_i)_{i \in s}$ be a linear multi-hypergraph on $V$: an
indexed family of vertex sets over a finite index set $s$ with $|E_i \cap E_j| \le 1$ for all
distinct $i, j \in s$. Let $G = H^{(2)}$ be the graph of the edges $E_i$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Assume
$\rho^2 \gamma n \ge 10^5$. Let $R \subseteq G$, let $S \subseteq U$ with $|S| \ge \gamma n$ if
$|U| > (1 - 2\varepsilon) n$, let $k$ be a natural number with $k \le \kappa n$, and let
$N_1, \dots, N_k$ be edge-disjoint matchings such that each $(H, N_i, R, S)$ is $(\rho, \varepsilon,
\gamma, \kappa, \xi)$-absorbable by pseudorandomness. If $|U| \ge n/100$, then there are
edge-disjoint matchings $N_1', \dots, N_k'$ with $N_i \subseteq N_i'$ and $E_j \in R$ for every
$j \in N_i' \setminus N_i$, having perfect coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$, and
nearly-perfect coverage of $U$ with defects in $S$ if $|U| > (1 - 2\varepsilon) n$.

Matchings are sets of indices: $N \subseteq s$ is a matching when the edges $E_j$, $j \in N$, are
pairwise disjoint, and $V(N) = \bigcup_{j \in N} E_j$; matchings $N_1, \dots, N_k$ are edge-disjoint
when each is a matching contained in $s$ and they are pairwise disjoint as sets of indices. A
$(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$ (Definition
7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and
upper $(\rho, \xi, G')$-regular (Definition 7.1). $(H, N, R, S)$ is $(\rho, \varepsilon, \gamma,
\kappa, \xi)$-absorbable by pseudorandomness (Definition 7.5) when $S \subseteq U$, $R \subseteq G$,
$N \subseteq s$ is a matching with $E_j \notin R$ for every $j \in N$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$ such that $\bigl||X \setminus V(N)| - \gamma |X|\bigr| \le
\kappa n$ for every $X$ in $\mathcal F(R) \cup \{U, S\}$, where $\mathcal F(R) = \{N_R(u) \cap U : u
\in U\} \cup \{N_R(u) \setminus U : u \in U\}$. The family $(N_i')$ has perfect coverage of $U$ when
$U \subseteq V(N_i')$ for every $i$, and nearly-perfect coverage of $U$ with defects in $S$
(Definition 2.1) when every $u \in U$ lies outside $V(N_i')$ for at most one $i$, and for every $i$
at most one vertex of $U$ lies outside $V(N_i')$, that vertex lying in $S$.

The paper states the lemma for a hierarchy of constants; this version fixes explicit constants.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 7.7. -/
theorem lemma_7_7_of_le {ρ ε γ κ ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10000) (hγ : 0 < γ) (hγρ : γ ≤ ρ * ε / 20) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ γ ^ 2 / 4) (hκ2 : κ ≤ γ * ρ * ε / 10) (hξ : 0 < ξ) (hξ1 : ξ ≤ γ * ρ / 4800)
    {V : Type*} [Fintype V] [DecidableEq V] (hn : 100000 ≤ ρ ^ 2 * γ * Fintype.card V)
    {ι : Type*} [DecidableEq ι] (E : ι → Finset V) (s : Finset ι) (hlin : IsLinearFam E s)
    (R : Finset (Finset V)) (hR : R ⊆ twoEdges E s) (S : Finset V)
    (hSU : S ⊆ nearFullVerts E s ε)
    (hS : (1 - 2 * ε) * Fintype.card V < (nearFullVerts E s ε).card →
      γ * Fintype.card V ≤ (S.card : ℝ)) (k : ℕ)
    (hk : (k : ℝ) ≤ κ * Fintype.card V) (N : Fin k → Finset ι) (hN : IsMatchingSystem E s N)
    (habs : ∀ i, AbsorbableByPseudorandomness E s (N i) R S ρ ε γ κ ξ)
    (hU : (Fintype.card V : ℝ) / 100 ≤ (nearFullVerts E s ε).card) :
    ∃ N' : Fin k → Finset ι, IsMatchingSystem E s N' ∧
      (∀ i, N i ⊆ N' i ∧ ∀ j ∈ N' i \ N i, E j ∈ R) ∧
      (((nearFullVerts E s ε).card : ℝ) ≤ (1 - 2 * ε) * Fintype.card V →
        PerfectCoverage E N' (nearFullVerts E s ε)) ∧
      ((1 - 2 * ε) * Fintype.card V < (nearFullVerts E s ε).card →
        NearlyPerfectCoverage E N' (nearFullVerts E s ε) S) := by
  classical
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hγ1 : γ ≤ 1 := by
    have : ρ * ε ≤ 1 * 1 := mul_le_mul hρ1 (by linarith) hε.le zero_le_one
    linarith
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hγn : 100000 ≤ γ * Fintype.card V := by
    have : ρ ^ 2 * (γ * Fintype.card V) ≤ 1 * (γ * Fintype.card V) :=
      mul_le_mul_of_nonneg_right hρ2 (mul_nonneg hγ.le hn0)
    linarith
  have hnpos : (0 : ℝ) < Fintype.card V :=
    lt_of_mul_lt_mul_left (show γ * 0 < γ * Fintype.card V by linarith) hγ.le
  have hγρn0 : 0 ≤ γ * ρ * Fintype.card V := mul_nonneg (mul_nonneg hγ.le hρ.le) hn0
  have hγ2n : 0 ≤ γ ^ 2 * Fintype.card V := mul_nonneg (sq_nonneg γ) hn0
  have hγρn : 100000 ≤ γ * ρ * Fintype.card V := by
    have : ρ * (γ * ρ * Fintype.card V) ≤ 1 * (γ * ρ * Fintype.card V) :=
      mul_le_mul_of_nonneg_right hρ1 (mul_nonneg (mul_nonneg hγ.le hρ.le) hn0)
    linarith
  have hγρ' : γ ≤ ρ / 200000 := by
    have : ρ * ε ≤ ρ * (1 / 10000) := mul_le_mul_of_nonneg_left hε1 hρ.le
    linarith
  have hκ3 : κ * Fintype.card V ≤ γ * ρ * Fintype.card V / 100000 := by
    have h1 : γ * ρ * ε ≤ γ * ρ * (1 / 10000) :=
      mul_le_mul_of_nonneg_left hε1 (mul_nonneg hγ.le hρ.le)
    have h2 : κ * Fintype.card V ≤ γ * ρ / 100000 * Fintype.card V :=
      mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith
  have hκ4 : κ * Fintype.card V ≤ γ * Fintype.card V / 100000 := by
    have : γ * ρ * Fintype.card V ≤ γ * 1 * Fintype.card V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ1 hγ.le) hn0
    linarith
  have hNR : ∀ i, ∀ j ∈ N i, E j ∉ R := fun i => by
    obtain ⟨𝒱, hb, -⟩ := habs i
    exact hb.2.2.2.2.2.2.2
  have hdegF : ∀ (F : Finset (Finset V)), (∀ v, degree F v ≤ k) → ∀ v,
      (degree F v : ℝ) ≤ κ * Fintype.card V := fun F hF v =>
    le_trans (by exact_mod_cast hF v) hk
  -- size of `U \ V(N_i)`
  have hUi : ∀ i, γ * Fintype.card V / 100 - γ * Fintype.card V / 100000 ≤
      ((nearFullVerts E s ε \ covered E (N i)).card : ℝ) ∧
      ((nearFullVerts E s ε \ covered E (N i)).card : ℝ) ≤
        γ * (nearFullVerts E s ε).card + κ * Fintype.card V := by
    intro i
    obtain ⟨𝒱, -, hpr⟩ := habs i
    have h := hpr.bounds (mem_insert_self _ _)
    have h1 : γ * (Fintype.card V / 100) ≤ γ * (nearFullVerts E s ε).card :=
      mul_le_mul_of_nonneg_left hU hγ.le
    exact ⟨by linarith [h.1], h.2⟩
  -- perfect matchings on large subsets of `U \ V(N_i)`
  have claimPM : ∀ i (F : Finset (Finset V)), (∀ v, degree F v ≤ k) →
      ∀ X ⊆ nearFullVerts E s ε \ covered E (N i), Even X.card →
      (nearFullVerts E s ε \ covered E (N i)).card ≤ X.card + 1 →
      ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ covered id M = X := by
    intro i F hF X hX heven hXc
    obtain ⟨𝒱, hb, hpr⟩ := habs i
    have habsR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε := hb.2.2.2.2.2.2.1
    have hU𝒱 : nearFullVerts E s ε ∈ 𝒱 := hb.2.2.2.2.1
    obtain ⟨hUi1, hUi2⟩ := hUi i
    have hXr : ((nearFullVerts E s ε \ covered E (N i)).card : ℝ) ≤ X.card + 1 := by
      exact_mod_cast hXc
    have hXle : (X.card : ℝ) ≤ (nearFullVerts E s ε \ covered E (N i)).card := by
      exact_mod_cast card_le_card hX
    have c1 : γ * Fintype.card V / 200 ≤ X.card := by linarith
    have hX0 : 0 < X.card := by
      have : (0 : ℝ) < X.card := by linarith
      exact_mod_cast this
    have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX0
    refine exists_perfect_matching_of_isAbsorber habsR hρ.le hξ F hX0 ?_ ?_ heven ?_
    · have e1 : 12 * (ξ * Fintype.card V / X.card) = 12 * ξ * Fintype.card V / X.card := by
        ring
      rw [e1, div_le_iff₀ hXpos]
      have e2 := mul_le_mul_of_nonneg_left c1 hρ.le
      have e3 : ξ * Fintype.card V ≤ γ * ρ / 4800 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hξ1 hn0
      linarith
    · have e2 := mul_le_mul_of_nonneg_left c1 (sq_nonneg ρ)
      linarith
    · intro x hx
      have hxU : x ∈ nearFullVerts E s ε := (Finset.mem_sdiff.1 (hX hx)).1
      have d1 := card_nbr_inter_sub_degree_le habsR.card_eq_two F x X
      have d2 := card_inter_le_card_inter_add (nbr R x) (X := X)
        (Y := nearFullVerts E s ε \ covered E (N i))
      have d3 : ((nearFullVerts E s ε \ covered E (N i)) \ X).card ≤ 1 := by
        have := card_sdiff_add_card_eq_card hX
        omega
      have d4 : nbr R x ∩ (nearFullVerts E s ε \ covered E (N i)) =
          (nbr R x ∩ nearFullVerts E s ε) \ covered E (N i) := by
        ext y
        simp only [mem_inter, Finset.mem_sdiff]
        tauto
      rw [d4] at d2
      have d5 := (hpr.bounds (nbr_inter_mem_family S hxU)).1
      have d6 := habsR.le_card_nbr_inter hU𝒱 hxU
      have d7 := sub_le_card_inter (le_card_nbr_twoEdges hxU) (nearFullVerts E s ε)
      have d8 := hdegF F hF x
      have d2r : (((nbr R x ∩ nearFullVerts E s ε) \ covered E (N i)).card : ℝ) ≤
          (nbr R x ∩ X).card + 1 := by
        have : (((nbr R x ∩ nearFullVerts E s ε) \ covered E (N i)).card : ℝ) ≤
            (nbr R x ∩ X).card + ((nearFullVerts E s ε \ covered E (N i)) \ X).card := by
          exact_mod_cast d2
        have h3 : (((nearFullVerts E s ε \ covered E (N i)) \ X).card : ℝ) ≤ 1 := by
          exact_mod_cast d3
        linarith
      have g0 : ε * Fintype.card V ≤ 1 / 10000 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hε1 hn0
      have g1 : 99 / 100 * ((nearFullVerts E s ε).card : ℝ) ≤
          (nbr (twoEdges E s) x ∩ nearFullVerts E s ε).card := by linarith
      have g2 := mul_le_mul_of_nonneg_left g1 hρ.le
      have g3 : γ * Fintype.card V ≤ ρ / 200000 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hγρ' hn0
      have g3' : ρ * Fintype.card V ≤ ρ * (100 * (nearFullVerts E s ε).card) :=
        mul_le_mul_of_nonneg_left (by linarith) hρ.le
      have g4 : 98 / 100 * ρ * ((nearFullVerts E s ε).card : ℝ) ≤
          (nbr R x ∩ nearFullVerts E s ε).card := by linarith
      have g5 := mul_le_mul_of_nonneg_left g4 hγ.le
      have g6 := mul_le_mul_of_nonneg_left (hXle.trans hUi2) hρ.le
      have g7 : ρ * (κ * Fintype.card V) ≤ 1 * (κ * Fintype.card V) :=
        mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hκ hn0)
      have g8 : γ * ρ * (Fintype.card V / 100) ≤ γ * ρ * (nearFullVerts E s ε).card :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg hγ.le hρ.le)
      linarith
  by_cases hreg : ((nearFullVerts E s ε).card : ℝ) ≤ (1 - 2 * ε) * Fintype.card V
  · -- perfect coverage
    obtain ⟨N', hN', hsub, hcov⟩ := exists_extension_of_step hlin hR hN hNR
      (nearFullVerts E s ε) (fun _ => ∅) (by
      intro i F hF
      obtain ⟨hUi1, -⟩ := hUi i
      by_cases he : Even (nearFullVerts E s ε \ covered E (N i)).card
      · obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF _ subset_rfl he (by omega)
        refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
        · rw [hMc]
          exact sdiff_disjoint
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, hMc] at hx
          exact absurd (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩) hx.2.2
      · obtain ⟨w, hw⟩ : (nearFullVerts E s ε \ covered E (N i)).Nonempty := by
          rw [← card_pos]
          have : (0 : ℝ) < (nearFullVerts E s ε \ covered E (N i)).card := by linarith
          exact_mod_cast this
        have hwU : w ∈ nearFullVerts E s ε := (Finset.mem_sdiff.1 hw).1
        obtain ⟨𝒱, hb, hpr⟩ := habs i
        have habsR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε := hb.2.2.2.2.2.2.1
        have hU𝒱 : nearFullVerts E s ε ∈ 𝒱 := hb.2.2.2.2.1
        -- a neighbour of `w` outside `U ∪ V(N_i)`
        have hpos : 0 < ((nbr R w ∩ ((univ \ nearFullVerts E s ε) \ covered E (N i))).filter
            fun b => ({b, w} : Finset V) ∉ F).card := by
          have q1 := card_nbr_inter_sub_degree_le habsR.card_eq_two F w
            ((univ \ nearFullVerts E s ε) \ covered E (N i))
          have q2 : nbr R w ∩ ((univ \ nearFullVerts E s ε) \ covered E (N i)) =
              (nbr R w \ nearFullVerts E s ε) \ covered E (N i) := by
            ext x
            simp only [mem_inter, Finset.mem_sdiff, mem_univ, true_and]
            tauto
          rw [q2] at q1 ⊢
          have q3 := (hpr.bounds (nbr_sdiff_mem_family S hwU)).1
          have q4 := habsR.le_card_nbr_sdiff hU𝒱 hwU
          have q5 := sub_le_card_sdiff (le_card_nbr_twoEdges hwU) (nearFullVerts E s ε)
          have q6 := hdegF F hF w
          have r1 : ε * Fintype.card V ≤ (nbr (twoEdges E s) w \ nearFullVerts E s ε).card := by
            linarith
          have r2 := mul_le_mul_of_nonneg_left r1 hρ.le
          have r3 : 10 * γ * Fintype.card V ≤ ρ * ε / 2 * Fintype.card V :=
            mul_le_mul_of_nonneg_right (by linarith) hn0
          have r4 : ρ * ε / 2 * Fintype.card V ≤ (nbr R w \ nearFullVerts E s ε).card := by
            linarith
          have r5 := mul_le_mul_of_nonneg_left r4 hγ.le
          have r6 : κ * Fintype.card V ≤ γ * ρ * ε / 10 * Fintype.card V :=
            mul_le_mul_of_nonneg_right hκ2 hn0
          have r7 : 0 < γ * ρ * ε * Fintype.card V :=
            mul_pos (mul_pos (mul_pos hγ hρ) hε) hnpos
          have : (0 : ℝ) < ((((nbr R w \ nearFullVerts E s ε) \ covered E (N i))).filter
              fun b => ({b, w} : Finset V) ∉ F).card := by linarith
          exact_mod_cast this
        obtain ⟨v, hv⟩ := card_pos.1 hpos
        rw [mem_filter, mem_inter, mem_nbr, Finset.mem_sdiff, Finset.mem_sdiff] at hv
        obtain ⟨⟨hvR, ⟨-, hvU⟩, hvW⟩, hvF⟩ := hv
        obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF _ (erase_subset _ _)
          (even_card_erase_of_not_even hw he) (by rw [card_erase_of_mem hw]; omega)
        have hdisj : Disjoint ({v, w} : Finset V) (covered id M) := by
          rw [hMc, disjoint_left]
          intro x hx hxM
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hvU (Finset.mem_sdiff.1 (mem_of_mem_erase hxM)).1
          · exact (notMem_erase x _) hxM
        refine ⟨insert {v, w} M, insert_subset hvR hMR, disjoint_insert_left.2 ⟨hvF, hMF⟩,
          hMm.insert_of_disjoint hdisj, ?_, ?_⟩
        · rw [covered_id_insert, disjoint_left]
          intro x hx hxW
          rcases mem_union.1 hx with hx | hx
          · simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvW hxW
            · exact (Finset.mem_sdiff.1 hw).2 hxW
          · rw [hMc] at hx
            exact (Finset.mem_sdiff.1 (mem_of_mem_erase hx)).2 hxW
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, covered_id_insert, mem_union, not_or,
            hMc] at hx
          obtain ⟨hxU, hxW, hxe, hxM⟩ := hx
          by_cases hxw : x = w
          · exact absurd (by rw [hxw]; simp) hxe
          · exact absurd (mem_erase.2 ⟨hxw, Finset.mem_sdiff.2 ⟨hxU, hxW⟩⟩) hxM)
    exact ⟨N', hN', hsub, fun _ => perfectCoverage_of_sdiff_eq_empty hcov,
      fun h => absurd hreg (not_le.2 h)⟩
  · -- nearly-perfect coverage
    have hreg' := lt_of_not_ge hreg
    have hSn := hS hreg'
    have hT : ∀ i, k ≤ (S \ covered E (N i)).card := by
      intro i
      obtain ⟨𝒱, -, hpr⟩ := habs i
      have h := (hpr.bounds (mem_insert_of_mem (mem_insert_self _ _))).1
      have h1 := mul_le_mul_of_nonneg_left hSn hγ.le
      have h2 : κ * Fintype.card V ≤ γ ^ 2 / 4 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hκ1 hn0
      have : (k : ℝ) ≤ (S \ covered E (N i)).card := by linarith
      exact_mod_cast this
    obtain ⟨u, hu, huT⟩ := exists_injective_mem_of_le_card _ hT
    obtain ⟨N', hN', hsub, hcov⟩ := exists_extension_of_step hlin hR hN hNR
      (nearFullVerts E s ε) (fun i => {u i}) (by
      intro i F hF
      have hui : u i ∈ nearFullVerts E s ε \ covered E (N i) := by
        have := Finset.mem_sdiff.1 (huT i)
        exact Finset.mem_sdiff.2 ⟨hSU this.1, this.2⟩
      by_cases he : Even (nearFullVerts E s ε \ covered E (N i)).card
      · obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF _ subset_rfl he (by omega)
        refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
        · rw [hMc]
          exact sdiff_disjoint
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, hMc] at hx
          exact absurd (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩) hx.2.2
      · obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF _ (erase_subset _ _)
          (even_card_erase_of_not_even hui he) (by rw [card_erase_of_mem hui]; omega)
        refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
        · rw [hMc]
          exact (sdiff_disjoint).mono_left (erase_subset _ _)
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, hMc] at hx
          by_contra hxu
          exact hx.2.2 (mem_erase.2 ⟨fun h => hxu (mem_singleton.2 h),
            Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩⟩))
    exact ⟨N', hN', hsub, fun h => absurd h hreg, fun _ =>
      nearlyPerfectCoverage_of_sdiff_subset u hu (fun i => (Finset.mem_sdiff.1 (huT i)).1) hcov⟩

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.7.** Absorption when $U$ is large. The constants
follow the paper's hierarchy $0 < 1/n_0 \ll \xi \ll \kappa \ll \gamma \ll \rho, \varepsilon \ll 1$:
the statement holds for all sufficiently small $\rho, \varepsilon > 0$, then all sufficiently small
$\gamma > 0$ (the threshold depending on $\rho, \varepsilon$), then all sufficiently small
$\kappa > 0$ (depending on $\rho, \varepsilon, \gamma$), then all sufficiently small $\xi > 0$
(depending on $\rho, \varepsilon, \gamma, \kappa$), and all sufficiently large $n$ (depending on all
five). Let $V$ be a finite vertex set with $n = |V|$ and let $H = (E_i)_{i \in s}$ be a linear
multi-hypergraph on $V$: an indexed family of vertex sets over a finite index set $s$ with
$|E_i \cap E_j| \le 1$ for all distinct $i, j \in s$. Let $G = H^{(2)}$ be the graph of the edges
$E_i$ with exactly two vertices, $U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of
edges of $G$ that meet $U$. Let $R \subseteq G$, let $S \subseteq U$ with $|S| \ge \gamma n$ if
$|U| > (1 - 2\varepsilon) n$, let $k$ be a natural number with $k \le \kappa n$, and let
$N_1, \dots, N_k$ be edge-disjoint matchings such that each $(H, N_i, R, S)$ is $(\rho, \varepsilon,
\gamma, \kappa, \xi)$-absorbable by pseudorandomness. If $|U| \ge n/100$, then there are
edge-disjoint matchings $N_1', \dots, N_k'$ with $N_i \subseteq N_i'$ and $E_j \in R$ for every
$j \in N_i' \setminus N_i$, having perfect coverage of $U$ if $|U| \le (1 - 2\varepsilon) n$, and
nearly-perfect coverage of $U$ with defects in $S$ if $|U| > (1 - 2\varepsilon) n$.

Matchings are sets of indices: $N \subseteq s$ is a matching when the edges $E_j$, $j \in N$, are
pairwise disjoint, and $V(N) = \bigcup_{j \in N} E_j$; matchings $N_1, \dots, N_k$ are edge-disjoint
when each is a matching contained in $s$ and they are pairwise disjoint as sets of indices. A
$(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of subsets of $V$ (Definition
7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and
upper $(\rho, \xi, G')$-regular (Definition 7.1). $(H, N, R, S)$ is $(\rho, \varepsilon, \gamma,
\kappa, \xi)$-absorbable by pseudorandomness (Definition 7.5) when $S \subseteq U$, $R \subseteq G$,
$N \subseteq s$ is a matching with $E_j \notin R$ for every $j \in N$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$ such that $\bigl||X \setminus V(N)| - \gamma |X|\bigr| \le
\kappa n$ for every $X$ in $\mathcal F(R) \cup \{U, S\}$, where $\mathcal F(R) = \{N_R(u) \cap U : u
\in U\} \cup \{N_R(u) \setminus U : u \in U\}$. The family $(N_i')$ has perfect coverage of $U$ when
$U \subseteq V(N_i')$ for every $i$, and nearly-perfect coverage of $U$ with defects in $S$
(Definition 2.1) when every $u \in U$ lies outside $V(N_i')$ for at most one $i$, and for every $i$
at most one vertex of $U$ lies outside $V(N_i')$, that vertex lying in $S$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 7.7. -/
theorem lemma_7_7 : Lemma77Statement := by
  have h1 : ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ρε ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 10000) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [h1] with ρε hρε
  rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo] at hρε
  obtain ⟨⟨hρ0, hρ1⟩, hε0, hε1⟩ := hρε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρε.1 * ρε.2 / 20 by positivity)] with γ hγ
  have hγ0 : 0 < γ := hγ.1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (γ ^ 2 / 4) (γ * ρε.1 * ρε.2 / 10) by
    positivity)] with κ hκ
  obtain ⟨hκa, hκb⟩ := lt_min_iff.1 hκ.2
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < γ * ρε.1 / 4800 by positivity)] with ξ hξ
  have hc : (0 : ℝ) < ρε.1 ^ 2 * γ := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (100000 / (ρε.1 ^ 2 * γ))] with n hn
  intro V _ _ hV ι _ E s hlin R hR S hSU hS k hk N hN habs hU
  subst hV
  have hn' : 100000 ≤ ρε.1 ^ 2 * γ * Fintype.card V := by
    rw [div_le_iff₀ hc] at hn
    linarith
  exact lemma_7_7_of_le hρ0 hρ1.le hε0 hε1.le hγ0 hγ.2.le hκ.1.le hκa.le hκb.le hξ.1 hξ.2.le hn'
    E s hlin R hR S hSU hS k hk N hN habs hU

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
