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
# Absorption for small matchings and huge edges

Lemma 7.11 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698):
edge-disjoint matchings $N_1, \dots, N_k$, each absorbable by smallness, or by typicality of the
absorber $R$ and not difficult, extend through edges of $R$ to matchings with perfect coverage
of $U$ when $|U| \le (1 - 10\varepsilon) n$, and nearly-perfect coverage otherwise.

A matching $N_i$ with $|U \setminus V(N_i)| \le n/100$ is extended by a matching of $R$ between
$U \setminus V(N_i)$ and $V \setminus (U \cup V(N_i))$ (Observation 7.8); otherwise by a perfect
matching of $R$ on $U \setminus V(N_i)$, less one vertex if needed for parity (Observation 7.9).
The degree bounds come from typicality of $R$ with respect to $U$ (for small $N_i$) or to
$U \cup V(N_i)$ and $U \setminus V(N_i)$ (for $N_i$ absorbable by typicality); a matching that
is not difficult leaves at least a quarter of $V \setminus U$ uncovered.

## Main results

* `lemma_7_11_of_le`: Lemma 7.11 with explicit constants.
* `lemma_7_11`: Lemma 7.11, the statement `Lemma711Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}

/-- **Size of $V \setminus U$.** $|V \setminus U| + |U| = n$. -/
private theorem card_univ_sdiff_add (U : Finset V) :
    ((univ \ U).card : ℝ) + U.card = Fintype.card V := by
  have := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ] at this
  exact_mod_cast this

/-- **Matchings that are not difficult.** If $M$ is not difficult and $|V \setminus U| \ge 2$,
then $M$ leaves at least a quarter of $V \setminus U$ uncovered:
$|V \setminus U| \le 4 |V \setminus (U \cup V(M))|$. -/
private theorem card_le_four_mul_of_not_isDifficult {E : ι → Finset V} {s M : Finset ι} {ε : ℝ}
    (h : ¬ IsDifficult E s ε M) (h2 : 2 ≤ (univ \ nearFullVerts E s ε).card) :
    (univ \ nearFullVerts E s ε).card ≤
      4 * ((univ \ nearFullVerts E s ε) \ covered E M).card := by
  unfold IsDifficult at h
  have h3 : ¬ 3 * (univ \ nearFullVerts E s ε).card ≤
      4 * ((univ \ nearFullVerts E s ε) ∩ covered E M).card := fun h' => h ⟨h2, h'⟩
  have := card_sdiff_add_card_inter (univ \ nearFullVerts E s ε) (covered E M)
  omega

/-- The neighbours of $a$ in $R$ outside $U \cup V(M)$. -/
private theorem nbr_inter_sdiff_eq (R : Finset (Finset V)) (a : V) (U W : Finset V) :
    nbr R a ∩ ((univ \ U) \ W) = (nbr R a \ U) \ W := by
  ext x
  simp only [mem_inter, Finset.mem_sdiff, mem_univ, true_and]
  tauto

/-- The neighbours of $a$ in $R$ outside $U \cup W$, as an intersection. -/
private theorem nbr_inter_sdiff_eq' (R : Finset (Finset V)) (a : V) (U W : Finset V) :
    nbr R a ∩ ((univ \ U) \ W) = nbr R a \ (U ∪ W) := by
  ext x
  simp only [mem_inter, Finset.mem_sdiff, mem_univ, true_and, mem_union]
  tauto

/-- **Neighbours outside $U \cup V(M)$, absorbable by smallness.** Let $R$ be a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V \ni U$, $|V(M)| \le \gamma n$,
$d_F \le \gamma n$, $u \in U$, and $c \le |N_G(u) \setminus U|$. Then at least
$\rho c - 12 \gamma n$ neighbours $b \notin U \cup V(M)$ of $u$ have $ub \in R \setminus F$. -/
private theorem le_card_avail_of_small {E : ι → Finset V} {s M : Finset ι}
    {𝒱 R F : Finset (Finset V)}
    {ρ γ ξ ε c : ℝ} (hR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε) (hρ : 0 ≤ ρ)
    (hU𝒱 : nearFullVerts E s ε ∈ 𝒱) (hW : ((covered E M).card : ℝ) ≤ γ * Fintype.card V)
    (hF : ∀ v, (degree F v : ℝ) ≤ γ * Fintype.card V) {u : V}
    (hu : u ∈ nearFullVerts E s ε)
    (hc : c ≤ (nbr (twoEdges E s) u \ nearFullVerts E s ε).card) :
    ρ * c - 12 * γ * Fintype.card V ≤
      ((nbr R u ∩ ((univ \ nearFullVerts E s ε) \ covered E M)).filter
        fun b => ({b, u} : Finset V) ∉ F).card := by
  have e1 := card_nbr_inter_sub_degree_le hR.card_eq_two F u
    ((univ \ nearFullVerts E s ε) \ covered E M)
  rw [nbr_inter_sdiff_eq] at e1 ⊢
  have e2 := sub_le_card_sdiff (le_refl ((nbr R u \ nearFullVerts E s ε).card : ℝ))
    (covered E M)
  have e3 := hR.le_card_nbr_sdiff hU𝒱 hu
  have e4 := mul_le_mul_of_nonneg_left hc hρ
  linarith [hF u]

/-- **Neighbours outside $U \cup V(M)$, absorbable by typicality.** Let $R$ be a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for $\mathcal V \ni U \cup V(M)$, $d_F \le \gamma n$,
$u \in U$. Then at least $\rho (|V \setminus (U \cup V(M))| - \varepsilon n) - 11 \gamma n$
neighbours $b \notin U \cup V(M)$ of $u$ have $ub \in R \setminus F$. -/
private theorem le_card_avail_of_typ {E : ι → Finset V} {s M : Finset ι} {𝒱 R F : Finset (Finset V)}
    {ρ γ ξ ε : ℝ} (hR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε) (hρ : 0 ≤ ρ)
    (hX : nearFullVerts E s ε ∪ covered E M ∈ 𝒱)
    (hF : ∀ v, (degree F v : ℝ) ≤ γ * Fintype.card V) {u : V}
    (hu : u ∈ nearFullVerts E s ε) :
    ρ * (((univ \ nearFullVerts E s ε) \ covered E M).card - ε * Fintype.card V) -
        11 * γ * Fintype.card V ≤
      ((nbr R u ∩ ((univ \ nearFullVerts E s ε) \ covered E M)).filter
        fun b => ({b, u} : Finset V) ∉ F).card := by
  have e1 := card_nbr_inter_sub_degree_le hR.card_eq_two F u
    ((univ \ nearFullVerts E s ε) \ covered E M)
  rw [nbr_inter_sdiff_eq'] at e1 ⊢
  have e3 := hR.le_card_nbr_sdiff hX hu
  have e4 := sub_le_card_inter (le_card_nbr_twoEdges hu)
    ((univ \ nearFullVerts E s ε) \ covered E M)
  rw [nbr_inter_sdiff_eq'] at e4
  have e5 := mul_le_mul_of_nonneg_left e4 hρ
  nlinarith [hF u]

/-- **Neighbours inside $U \setminus V(M)$.** Let $R$ be a $(\rho, 10\gamma, \xi,
\varepsilon)$-absorber for $\mathcal V$ and $x \in U$. If $U \setminus V(M) \in \mathcal V$, or
$U \in \mathcal V$ and $|V(M)| \le \gamma n$, then
$|N_R(x) \cap (U \setminus V(M))| \ge \rho (|U \setminus V(M)| - \varepsilon n) - 11 \gamma n$. -/
private theorem le_card_nbr_inter_sdiff {E : ι → Finset V} {s M : Finset ι}
    {𝒱 R : Finset (Finset V)}
    {ρ γ ξ ε : ℝ} (hR : IsAbsorber E s 𝒱 R ρ (10 * γ) ξ ε) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (h : nearFullVerts E s ε \ covered E M ∈ 𝒱 ∨
      (nearFullVerts E s ε ∈ 𝒱 ∧ ((covered E M).card : ℝ) ≤ γ * Fintype.card V))
    {x : V} (hx : x ∈ nearFullVerts E s ε) :
    ρ * ((nearFullVerts E s ε \ covered E M).card - ε * Fintype.card V) -
        11 * γ * Fintype.card V ≤ (nbr R x ∩ (nearFullVerts E s ε \ covered E M)).card := by
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hγn : 0 ≤ γ * Fintype.card V := mul_nonneg hγ hn0
  rcases h with h | ⟨h, hW⟩
  · have e1 := hR.le_card_nbr_inter h hx
    have e2 := sub_le_card_inter (le_card_nbr_twoEdges hx) (nearFullVerts E s ε \ covered E M)
    have e3 := mul_le_mul_of_nonneg_left e2 hρ
    nlinarith
  · have e1 := hR.le_card_nbr_inter h hx
    have e2 := sub_le_card_inter (le_card_nbr_twoEdges hx) (nearFullVerts E s ε)
    have e3 := mul_le_mul_of_nonneg_left e2 hρ
    have e4 : nbr R x ∩ (nearFullVerts E s ε \ covered E M) =
        (nbr R x ∩ nearFullVerts E s ε) \ covered E M := by
      ext y
      simp only [mem_inter, Finset.mem_sdiff]
      tauto
    rw [e4]
    have e5 := sub_le_card_sdiff (le_refl ((nbr R x ∩ nearFullVerts E s ε).card : ℝ))
      (covered E M)
    have e6 : ((nearFullVerts E s ε \ covered E M).card : ℝ) ≤ (nearFullVerts E s ε).card := by
      exact_mod_cast card_le_card sdiff_subset
    have e7 := mul_le_mul_of_nonneg_left e6 hρ
    nlinarith

/-- **Absorption for small matchings and huge edges, with explicit constants**
(Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.11). Let $\rho, \varepsilon, \gamma, \xi$ be real numbers
with $0 < \rho \le 1$, $0 < \varepsilon \le 1/1000$, $0 < \gamma \le \rho\varepsilon/100$ and
$0 < \xi \le \rho/2400$. Let $V$ be a finite vertex set with $n = |V|$ and let $H$ be a linear
hypergraph on $V$: a set of subsets of $V$ (the edges), any two distinct ones sharing at most one
vertex. Let $G = H^{(2)}$ be the set of edges of $H$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Assume
$\rho^2 \varepsilon n \ge 10^5$. Let $R \subseteq G$, let $S \subseteq U$ with
$|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$, let $k$ be a natural number with
$k \le \gamma n$, and let $N_1, \dots, N_k$ be edge-disjoint matchings such that each
$(H, N_i, R, S)$ is $(\rho, \varepsilon, \gamma, \xi)$-absorbable by smallness, or is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by typicality with $N_i$ not difficult. Then there are
edge-disjoint matchings $N_1', \dots, N_k'$ with $N_i \subseteq N_i'$ and
$N_i' \setminus N_i \subseteq R$, having perfect coverage of $U$ if $|U| \le (1 - 10\varepsilon) n$,
and nearly-perfect coverage of $U$ with defects in $S$ if $|U| > (1 - 10\varepsilon) n$.

A matching is a set $N \subseteq H$ of pairwise disjoint edges, with vertex set
$V(N) = \bigcup_{e \in N} e$; matchings $N_1, \dots, N_k$ are edge-disjoint when they are pairwise
disjoint as sets of edges. A $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$
of subsets of $V$ (Definition 7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical
with respect to $\mathcal V$ and upper $(\rho, \xi, G')$-regular (Definition 7.1). $(H, N, R, S)$ is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by smallness (Definition 7.5) when $S \subseteq U$,
$R \subseteq G$, $N \subseteq H$ is a matching with no edge in $R$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$, and $|V(N)| \le \gamma n$. $(H, N, R, S)$ is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by typicality (Definition 7.5) when $S \subseteq U$,
$R \subseteq G$, $N \subseteq H$ is a matching with no edge in $R$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$ that also contains $U \cup V(N)$ and $U \setminus V(N)$,
and $|V(N) \cap U| \le \varepsilon n$. A matching $N$ is difficult (Definition 7.10) when
$|V \setminus U| \ge 2$ and $3 |V \setminus U| \le 4 |(V \setminus U) \cap V(N)|$. The family
$(N_i')$ has perfect coverage of $U$ when $U \subseteq V(N_i')$ for every $i$, and nearly-perfect
coverage of $U$ with defects in $S$ (Definition 2.1) when every $u \in U$ lies outside $V(N_i')$ for
at most one $i$, and for every $i$ at most one vertex of $U$ lies outside $V(N_i')$, that vertex
lying in $S$.

The paper states the lemma for a hierarchy of constants (which also lists a constant $\kappa$ that
these two kinds of absorbability do not involve); this version fixes explicit constants.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 7.11. -/
theorem lemma_7_11_of_le {ρ ε γ ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) (hγ : 0 < γ) (hγ1 : γ ≤ ρ * ε / 100) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ ρ / 2400) (hn : 100000 ≤ ρ ^ 2 * ε * Fintype.card V)
    (H : Finset (Finset V)) (hH : IsLinear H) (R : Finset (Finset V))
    (hR : R ⊆ twoEdges id H) (S : Finset V) (hSU : S ⊆ nearFullVerts id H ε)
    (hS : (1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
      (γ + ε) * Fintype.card V < (S.card : ℝ)) (k : ℕ)
    (hk : (k : ℝ) ≤ γ * Fintype.card V) (N : Fin k → Finset (Finset V))
    (hN : IsMatchingSystem id H N)
    (habs : ∀ i, AbsorbableBySmallness id H (N i) R S ρ ε γ ξ ∨
      (AbsorbableByTypicality id H (N i) R S ρ ε γ ξ ∧ ¬ IsDifficult id H ε (N i))) :
    ∃ N' : Fin k → Finset (Finset V), IsMatchingSystem id H N' ∧
      (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
      (((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * Fintype.card V →
        PerfectCoverage id N' (nearFullVerts id H ε)) ∧
      ((1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
        NearlyPerfectCoverage id N' (nearFullVerts id H ε) S) := by
  classical
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hρε : ρ * ε ≤ ε := by
    have := mul_le_mul_of_nonneg_right hρ1 hε.le
    linarith
  have hγε : γ ≤ ε := by linarith
  have hγρ : γ ≤ ρ / 100000 := by
    have : ρ * ε ≤ ρ * (1 / 1000) := mul_le_mul_of_nonneg_left hε1 hρ.le
    linarith
  have hεn : 100000 ≤ ε * Fintype.card V := by
    have : ρ ^ 2 * (ε * Fintype.card V) ≤ 1 * (ε * Fintype.card V) :=
      mul_le_mul_of_nonneg_right hρ2 (mul_nonneg hε.le hn0)
    linarith
  have hρ2n : 100000 ≤ ρ ^ 2 * Fintype.card V := by
    have : ρ ^ 2 * Fintype.card V * ε ≤ ρ ^ 2 * Fintype.card V * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg ρ) hn0)
    linarith
  have hρn : 100000 ≤ ρ * Fintype.card V := by
    have : ρ * (ρ * Fintype.card V) ≤ 1 * (ρ * Fintype.card V) :=
      mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hρ.le hn0)
    linarith
  have hnbig : 100000 ≤ (Fintype.card V : ℝ) := by
    have : ρ * Fintype.card V ≤ 1 * Fintype.card V := mul_le_mul_of_nonneg_right hρ1 hn0
    linarith
  have hεn' : ρ * Fintype.card V * ε ≤ ρ * Fintype.card V * (1 / 1000) :=
    mul_le_mul_of_nonneg_left hε1 (mul_nonneg hρ.le hn0)
  have hγn : γ * Fintype.card V ≤ ρ / 100000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hγρ hn0
  have hγn' : γ * Fintype.card V ≤ ρ * ε / 100 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hγ1 hn0
  have hγn0 : 0 ≤ γ * Fintype.card V := mul_nonneg hγ.le hn0
  have hγεn : γ * Fintype.card V ≤ ε * Fintype.card V := mul_le_mul_of_nonneg_right hγε hn0
  have hεn1 : ε * Fintype.card V ≤ 1 / 1000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hε1 hn0
  have hρεn : 0 < ρ * ε * Fintype.card V := mul_pos (mul_pos hρ hε) (by linarith)
  have hdegF : ∀ (F : Finset (Finset V)), (∀ v, degree F v ≤ k) → ∀ v,
      (degree F v : ℝ) ≤ γ * Fintype.card V := fun F hF v =>
    le_trans (by exact_mod_cast hF v) hk
  have hNR : ∀ i, ∀ j ∈ N i, id j ∉ R := fun i => by
    rcases habs i with ⟨𝒱, hb, -⟩ | ⟨⟨𝒱, hb, -⟩, -⟩ <;> exact hb.2.2.2.2.2.2.2
  have hUsplit : ∀ i, ((nearFullVerts id H ε).card : ℝ) =
      (nearFullVerts id H ε \ covered id (N i)).card +
        (nearFullVerts id H ε ∩ covered id (N i)).card := by
    intro i
    have := card_sdiff_add_card_inter (nearFullVerts id H ε) (covered id (N i))
    exact_mod_cast this.symm
  -- the facts each matching provides
  have common : ∀ i, ∃ 𝒱, IsAbsorber id H 𝒱 R ρ (10 * γ) ξ ε ∧
      ((nearFullVerts id H ε ∩ covered id (N i)).card : ℝ) ≤ ε * Fintype.card V ∧
      (∀ x ∈ nearFullVerts id H ε,
        ρ * ((nearFullVerts id H ε \ covered id (N i)).card - ε * Fintype.card V) -
          11 * γ * Fintype.card V ≤
            (nbr R x ∩ (nearFullVerts id H ε \ covered id (N i))).card) ∧
      (∀ F : Finset (Finset V), (∀ v, (degree F v : ℝ) ≤ γ * Fintype.card V) →
        ((nearFullVerts id H ε \ covered id (N i)).card : ℝ) ≤ Fintype.card V / 100 →
        ∀ a ∈ nearFullVerts id H ε, ρ * Fintype.card V / 7 ≤
          ((nbr R a ∩ ((univ \ nearFullVerts id H ε) \ covered id (N i))).filter
            fun b => ({b, a} : Finset V) ∉ F).card) ∧
      (∀ F : Finset (Finset V), (∀ v, (degree F v : ℝ) ≤ γ * Fintype.card V) →
        ((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * Fintype.card V →
        ∀ a ∈ nearFullVerts id H ε, (0 : ℝ) <
          ((nbr R a ∩ ((univ \ nearFullVerts id H ε) \ covered id (N i))).filter
            fun b => ({b, a} : Finset V) ∉ F).card) := by
    intro i
    have hUi := hUsplit i
    rcases habs i with ⟨𝒱, hb, hsmall⟩ | ⟨⟨𝒱, hb, hcap, hX1, hX2⟩, hnd⟩
    · have habsR : IsAbsorber id H 𝒱 R ρ (10 * γ) ξ ε := hb.2.2.2.2.2.2.1
      have hU𝒱 : nearFullVerts id H ε ∈ 𝒱 := hb.2.2.2.2.1
      have hcapW : ((nearFullVerts id H ε ∩ covered id (N i)).card : ℝ) ≤
          (covered id (N i)).card := by exact_mod_cast card_le_card inter_subset_right
      refine ⟨𝒱, habsR, by linarith, fun x hx => le_card_nbr_inter_sdiff habsR hρ.le hγ.le
        (Or.inr ⟨hU𝒱, hsmall⟩) hx, ?_, ?_⟩
      · intro F hF hsm a ha
        have hc := sub_le_card_sdiff (le_card_nbr_twoEdges ha) (nearFullVerts id H ε)
        have h1 := le_card_avail_of_small habsR hρ.le hU𝒱 hsmall hF ha hc
        have h2 : (1 - ε) * Fintype.card V - (nearFullVerts id H ε).card ≥
            (988 / 1000) * Fintype.card V := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2.le hρ.le
        linarith
      · intro F hF hreg a ha
        have hc := sub_le_card_sdiff (le_card_nbr_twoEdges ha) (nearFullVerts id H ε)
        have h1 := le_card_avail_of_small habsR hρ.le hU𝒱 hsmall hF ha hc
        have h2 : 9 * ε * Fintype.card V ≤
            (1 - ε) * Fintype.card V - (nearFullVerts id H ε).card := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hρ.le
        linarith
    · have habsR : IsAbsorber id H 𝒱 R ρ (10 * γ) ξ ε := hb.2.2.2.2.2.2.1
      have hcap' : ((nearFullVerts id H ε ∩ covered id (N i)).card : ℝ) ≤
          ε * Fintype.card V := by rw [inter_comm]; exact hcap
      have hVU := card_univ_sdiff_add (nearFullVerts id H ε)
      have hquarter : 2 ≤ (univ \ nearFullVerts id H ε).card →
          ((univ \ nearFullVerts id H ε).card : ℝ) ≤
            4 * ((univ \ nearFullVerts id H ε) \ covered id (N i)).card := by
        intro h2
        exact_mod_cast card_le_four_mul_of_not_isDifficult hnd h2
      refine ⟨𝒱, habsR, hcap', fun x hx => le_card_nbr_inter_sdiff habsR hρ.le hγ.le
        (Or.inl hX2) hx, ?_, ?_⟩
      · intro F hF hsm a ha
        have h1 := le_card_avail_of_typ habsR hρ.le hX1 hF ha
        have h2r : (2 : ℝ) ≤ (univ \ nearFullVerts id H ε).card := by linarith
        have h2 : 2 ≤ (univ \ nearFullVerts id H ε).card := by exact_mod_cast h2r
        have h3 := hquarter h2
        have h4 : (246 / 1000) * Fintype.card V ≤
            ((univ \ nearFullVerts id H ε) \ covered id (N i)).card - ε * Fintype.card V := by
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hρ.le
        linarith
      · intro F hF hreg a ha
        have h1 := le_card_avail_of_typ habsR hρ.le hX1 hF ha
        have h2r : (2 : ℝ) ≤ (univ \ nearFullVerts id H ε).card := by linarith
        have h2 : 2 ≤ (univ \ nearFullVerts id H ε).card := by exact_mod_cast h2r
        have h3 := hquarter h2
        have h4 : (3 / 2) * ε * Fintype.card V ≤
            ((univ \ nearFullVerts id H ε) \ covered id (N i)).card - ε * Fintype.card V := by
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hρ.le
        linarith
  -- step A: `U \ V(N_i)` is small
  have stepA : ∀ i (F : Finset (Finset V)), (∀ v, degree F v ≤ k) →
      ((nearFullVerts id H ε \ covered id (N i)).card : ℝ) ≤ Fintype.card V / 100 →
      ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ Disjoint (covered id M) (covered id (N i)) ∧
        nearFullVerts id H ε \ (covered id (N i) ∪ covered id M) ⊆ ∅ := by
    intro i F hF hsm
    obtain ⟨𝒱, habsR, -, -, hA, -⟩ := common i
    obtain ⟨M, hMR, hMF, hMm, hAcov, hMsub⟩ := exists_matching_covering_of_isAbsorber habsR
      hρ.le hξ.le F (A := nearFullVerts id H ε \ covered id (N i))
      (B := (univ \ nearFullVerts id H ε) \ covered id (N i)) sdiff_subset
      (disjoint_left.2 fun x hx hxU => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).2 hxU)
      (fun a ha => hA F (hdegF F hF) hsm a (Finset.mem_sdiff.1 ha).1) (by
        have : ξ * Fintype.card V ≤ ρ / 2400 * Fintype.card V :=
          mul_le_mul_of_nonneg_right hξ1 hn0
        linarith) (by
        have g1 : (ρ + ξ) * ((nearFullVerts id H ε \ covered id (N i)).card : ℝ) ≤
            (2 * ρ) * (nearFullVerts id H ε \ covered id (N i)).card :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have g2 := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 2 * ρ by linarith)
        linarith)
    refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
    · refine disjoint_left.2 fun x hx hxW => ?_
      rcases mem_union.1 (hMsub hx) with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxW
      · exact (Finset.mem_sdiff.1 h).2 hxW
    · intro x hx
      rw [Finset.mem_sdiff, mem_union, not_or] at hx
      exact absurd (hAcov (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩)) hx.2.2
  -- step B: perfect matchings on large subsets of `U \ V(N_i)`
  have claimPM : ∀ i (F : Finset (Finset V)), (∀ v, degree F v ≤ k) →
      (Fintype.card V : ℝ) / 100 < (nearFullVerts id H ε \ covered id (N i)).card →
      ∀ X ⊆ nearFullVerts id H ε \ covered id (N i), Even X.card →
      (nearFullVerts id H ε \ covered id (N i)).card ≤ X.card + 1 →
      ∃ M ⊆ R, Disjoint M F ∧ IsMatchingFam id M ∧ covered id M = X := by
    intro i F hF hbig X hX heven hXc
    obtain ⟨𝒱, habsR, -, hL, -, -⟩ := common i
    have hXr : ((nearFullVerts id H ε \ covered id (N i)).card : ℝ) ≤ X.card + 1 := by
      exact_mod_cast hXc
    have hXle : (X.card : ℝ) ≤ (nearFullVerts id H ε \ covered id (N i)).card := by
      exact_mod_cast card_le_card hX
    have c1 : (Fintype.card V : ℝ) / 200 ≤ X.card := by linarith
    have hX0 : 0 < X.card := by
      have : (0 : ℝ) < X.card := by linarith
      exact_mod_cast this
    have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX0
    refine exists_perfect_matching_of_isAbsorber habsR hρ.le hξ F hX0 ?_ ?_ heven ?_
    · have e1 : 12 * (ξ * Fintype.card V / X.card) = 12 * ξ * Fintype.card V / X.card := by
        ring
      rw [e1, div_le_iff₀ hXpos]
      have e2 := mul_le_mul_of_nonneg_left c1 hρ.le
      have e3 : ξ * Fintype.card V ≤ ρ / 2400 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hξ1 hn0
      linarith
    · have e2 := mul_le_mul_of_nonneg_left c1 (sq_nonneg ρ)
      linarith
    · intro x hx
      have hxU : x ∈ nearFullVerts id H ε := (Finset.mem_sdiff.1 (hX hx)).1
      have d1 := card_nbr_inter_sub_degree_le habsR.card_eq_two F x X
      have d2 := card_inter_le_card_inter_add (nbr R x) (X := X)
        (Y := nearFullVerts id H ε \ covered id (N i))
      have d3 : ((nearFullVerts id H ε \ covered id (N i)) \ X).card ≤ 1 := by
        have := card_sdiff_add_card_eq_card hX
        omega
      have d2r : ((nbr R x ∩ (nearFullVerts id H ε \ covered id (N i))).card : ℝ) ≤
          (nbr R x ∩ X).card + 1 := by
        have : ((nbr R x ∩ (nearFullVerts id H ε \ covered id (N i))).card : ℝ) ≤
            (nbr R x ∩ X).card + ((nearFullVerts id H ε \ covered id (N i)) \ X).card := by
          exact_mod_cast d2
        have h3 : (((nearFullVerts id H ε \ covered id (N i)) \ X).card : ℝ) ≤ 1 := by
          exact_mod_cast d3
        linarith
      have d4 := hL x hxU
      have d5 := hdegF F hF x
      have g6 := mul_le_mul_of_nonneg_left hXle hρ.le
      have g8 := mul_le_mul_of_nonneg_left hbig.le hρ.le
      linarith
  by_cases hreg : ((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * Fintype.card V
  · -- perfect coverage
    obtain ⟨N', hN', hsub, hcov⟩ := exists_extension_of_step hH hR hN hNR
      (nearFullVerts id H ε) (fun _ => ∅) (by
      intro i F hF
      by_cases hsm : ((nearFullVerts id H ε \ covered id (N i)).card : ℝ) ≤ Fintype.card V / 100
      · exact stepA i F hF hsm
      have hbig := lt_of_not_ge hsm
      by_cases he : Even (nearFullVerts id H ε \ covered id (N i)).card
      · obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF hbig _ subset_rfl he (by omega)
        refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
        · rw [hMc]
          exact sdiff_disjoint
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, hMc] at hx
          exact absurd (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩) hx.2.2
      · obtain ⟨w, hw⟩ : (nearFullVerts id H ε \ covered id (N i)).Nonempty := by
          rw [← card_pos]
          have : (0 : ℝ) < (nearFullVerts id H ε \ covered id (N i)).card := by linarith
          exact_mod_cast this
        have hwU : w ∈ nearFullVerts id H ε := (Finset.mem_sdiff.1 hw).1
        obtain ⟨𝒱, -, -, -, -, hV⟩ := common i
        have hpos := hV F (hdegF F hF) hreg w hwU
        have hpos' : 0 < ((nbr R w ∩ ((univ \ nearFullVerts id H ε) \ covered id (N i))).filter
            fun b => ({b, w} : Finset V) ∉ F).card := by exact_mod_cast hpos
        obtain ⟨v, hv⟩ := card_pos.1 hpos'
        rw [mem_filter, mem_inter, mem_nbr, Finset.mem_sdiff, Finset.mem_sdiff] at hv
        obtain ⟨⟨hvR, ⟨-, hvU⟩, hvW⟩, hvF⟩ := hv
        obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF hbig _ (erase_subset _ _)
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
    exact ⟨N', hN', fun i => ⟨(hsub i).1, fun j hj => (hsub i).2 j hj⟩,
      fun _ => perfectCoverage_of_sdiff_eq_empty hcov, fun h => absurd hreg (not_le.2 h)⟩
  · -- nearly-perfect coverage
    have hreg' := lt_of_not_ge hreg
    have hSn := hS hreg'
    have hT : ∀ i, k ≤ (S \ covered id (N i)).card := by
      intro i
      obtain ⟨𝒱, -, hcap, -, -, -⟩ := common i
      have h1 := card_sdiff_add_card_inter S (covered id (N i))
      have h2 : (S ∩ covered id (N i)).card ≤ (nearFullVerts id H ε ∩ covered id (N i)).card :=
        card_le_card (inter_subset_inter_right hSU)
      have h1r : ((S \ covered id (N i)).card : ℝ) + (S ∩ covered id (N i)).card = S.card := by
        exact_mod_cast h1
      have h2r : ((S ∩ covered id (N i)).card : ℝ) ≤
          (nearFullVerts id H ε ∩ covered id (N i)).card := by exact_mod_cast h2
      have : (k : ℝ) ≤ (S \ covered id (N i)).card := by linarith
      exact_mod_cast this
    obtain ⟨u, hu, huT⟩ := exists_injective_mem_of_le_card _ hT
    obtain ⟨N', hN', hsub, hcov⟩ := exists_extension_of_step hH hR hN hNR
      (nearFullVerts id H ε) (fun i => {u i}) (by
      intro i F hF
      by_cases hsm : ((nearFullVerts id H ε \ covered id (N i)).card : ℝ) ≤ Fintype.card V / 100
      · obtain ⟨M, hMR, hMF, hMm, hMd, hMD⟩ := stepA i F hF hsm
        exact ⟨M, hMR, hMF, hMm, hMd, hMD.trans (empty_subset _)⟩
      have hbig := lt_of_not_ge hsm
      have hui : u i ∈ nearFullVerts id H ε \ covered id (N i) := by
        have := Finset.mem_sdiff.1 (huT i)
        exact Finset.mem_sdiff.2 ⟨hSU this.1, this.2⟩
      by_cases he : Even (nearFullVerts id H ε \ covered id (N i)).card
      · obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF hbig _ subset_rfl he (by omega)
        refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
        · rw [hMc]
          exact sdiff_disjoint
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, hMc] at hx
          exact absurd (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩) hx.2.2
      · obtain ⟨M, hMR, hMF, hMm, hMc⟩ := claimPM i F hF hbig _ (erase_subset _ _)
          (even_card_erase_of_not_even hui he) (by rw [card_erase_of_mem hui]; omega)
        refine ⟨M, hMR, hMF, hMm, ?_, ?_⟩
        · rw [hMc]
          exact (sdiff_disjoint).mono_left (erase_subset _ _)
        · intro x hx
          rw [Finset.mem_sdiff, mem_union, not_or, hMc] at hx
          by_contra hxu
          exact hx.2.2 (mem_erase.2 ⟨fun h => hxu (mem_singleton.2 h),
            Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩⟩))
    exact ⟨N', hN', fun i => ⟨(hsub i).1, fun j hj => (hsub i).2 j hj⟩, fun h => absurd h hreg,
      fun _ => nearlyPerfectCoverage_of_sdiff_subset u hu
        (fun i => (Finset.mem_sdiff.1 (huT i)).1) hcov⟩

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 7.11.** Absorption for small matchings and huge edges.
The constants follow the paper's hierarchy $0 < 1/n_0 \ll \xi \ll \gamma \ll \rho, \varepsilon \ll
1$: the statement holds for all sufficiently small $\rho, \varepsilon > 0$, then all sufficiently
small $\gamma > 0$ (the threshold depending on $\rho, \varepsilon$), then all sufficiently small
$\xi > 0$ (depending on $\rho, \varepsilon, \gamma$), and all sufficiently large $n$ (depending on
all four). Let $V$ be a finite vertex set with $n = |V|$ and let $H$ be a linear hypergraph on $V$:
a set of subsets of $V$ (the edges), any two distinct ones sharing at most one vertex. Let
$G = H^{(2)}$ be the set of edges of $H$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Let
$R \subseteq G$, let $S \subseteq U$ with $|S| > (\gamma + \varepsilon) n$ if
$|U| > (1 - 10\varepsilon) n$, let $k$ be a natural number with $k \le \gamma n$, and let
$N_1, \dots, N_k$ be edge-disjoint matchings such that each $(H, N_i, R, S)$ is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by smallness, or is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by typicality with $N_i$ not difficult. Then there are
edge-disjoint matchings $N_1', \dots, N_k'$ with $N_i \subseteq N_i'$ and
$N_i' \setminus N_i \subseteq R$, having perfect coverage of $U$ if $|U| \le (1 - 10\varepsilon) n$,
and nearly-perfect coverage of $U$ with defects in $S$ if $|U| > (1 - 10\varepsilon) n$.

A matching is a set $N \subseteq H$ of pairwise disjoint edges, with vertex set
$V(N) = \bigcup_{e \in N} e$; matchings $N_1, \dots, N_k$ are edge-disjoint when they are pairwise
disjoint as sets of edges. A $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$
of subsets of $V$ (Definition 7.2) is a set $R \subseteq G'$ that is $(\rho, \gamma, G')$-typical
with respect to $\mathcal V$ and upper $(\rho, \xi, G')$-regular (Definition 7.1). $(H, N, R, S)$ is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by smallness (Definition 7.5) when $S \subseteq U$,
$R \subseteq G$, $N \subseteq H$ is a matching with no edge in $R$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$, and $|V(N)| \le \gamma n$. $(H, N, R, S)$ is
$(\rho, \varepsilon, \gamma, \xi)$-absorbable by typicality (Definition 7.5) when $S \subseteq U$,
$R \subseteq G$, $N \subseteq H$ is a matching with no edge in $R$, and $R$ is a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber for some family $\mathcal V$ of subsets of $V$ with
$U \in \mathcal V$ and $V \in \mathcal V$ that also contains $U \cup V(N)$ and $U \setminus V(N)$,
and $|V(N) \cap U| \le \varepsilon n$. A matching $N$ is difficult (Definition 7.10) when
$|V \setminus U| \ge 2$ and $3 |V \setminus U| \le 4 |(V \setminus U) \cap V(N)|$. The family
$(N_i')$ has perfect coverage of $U$ when $U \subseteq V(N_i')$ for every $i$, and nearly-perfect
coverage of $U$ with defects in $S$ (Definition 2.1) when every $u \in U$ lies outside $V(N_i')$ for
at most one $i$, and for every $i$ at most one vertex of $U$ lies outside $V(N_i')$, that vertex
lying in $S$.

The paper's hierarchy also lists a constant $\kappa$, which these two kinds of absorbability do not
involve; it is omitted.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), Lemma 7.11. -/
theorem lemma_7_11 : Lemma711Statement := by
  have h1 : ∀ᶠ ρε : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ρε ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 1000) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [h1] with ρε hρε
  rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo] at hρε
  obtain ⟨⟨hρ0, hρ1⟩, hε0, hε1⟩ := hρε
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρε.1 * ρε.2 / 100 by positivity)] with γ hγ
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρε.1 / 2400 by positivity)] with ξ hξ
  have hc : (0 : ℝ) < ρε.1 ^ 2 * ρε.2 := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (100000 / (ρε.1 ^ 2 * ρε.2))] with n hn
  intro V _ _ hV H hH R hR S hSU hS k hk N hN habs
  subst hV
  have hn' : 100000 ≤ ρε.1 ^ 2 * ρε.2 * Fintype.card V := by
    rw [div_le_iff₀ hc] at hn
    linarith
  exact lemma_7_11_of_le hρ0 hρ1.le hε0 hε1.le hγ.1 hγ.2.le hξ.1 hξ.2.le hn' H hH R hR S hSU hS
    k hk N hN habs

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
