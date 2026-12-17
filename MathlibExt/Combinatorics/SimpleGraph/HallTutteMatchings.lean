/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Basic.Real.Basic
import MathlibExt.GraphTheory.TutteDeficiency
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Matchings from Hall's and Tutte's theorems

Matching criteria used in the proof of the Erdős–Faber–Lovász theorem by D. Y. Kang, T. Kelly,
D. Kühn, A. Methuku and D. Osthus (*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math.
198 (2023), 537–618; arXiv:2101.04698). The paper states them as Observations 7.8, 7.9 and 9.1
and says they follow from Hall's theorem; Observation 7.9 needs Tutte's theorem instead.

A bipartite graph with parts `A : Finset α` and `B : Finset β` is a relation `r : α → β → Prop`;
a matching covering `A` is an injective map `f : A → β` with `f a ∈ B` and `r a (f a)`. The number
of edges between `S ⊆ A` and `T ⊆ B` is `(Rel.interedges r S T).card`.

## Main results

* `exists_injective_of_card_le_card_biUnion`: Hall's theorem (Mathlib's
  `Finset.all_card_le_biUnion_card_iff_exists_injective`) restated for a relation between two
  finite sets.
* `exists_injective_of_le_add_minDegree`: a bipartite graph with `|A| ≤ |B|` and
  `δ_A + δ_B ≥ |A|` has a matching covering `A` (Observation 9.1 of the paper).
* `exists_injective_of_upperDensity`: a bipartite graph whose left degrees are at least `D` and
  whose large pairs `(S, T)` span at most `λ |S| |T|` edges, with `λ |A| < D`, has a matching
  covering `A`.
* `exists_injective_of_isUpperRegular`: Observation 7.8 of the paper, with the explicit
  hypotheses `0 ≤ ξ < ρ`.
* `ncard_add_two_le_of_isTutteViolator`: on an even number of vertices, a Tutte violator `u`
  leaves at least `|u| + 2` odd components.
* `exists_isPerfectMatching_of_isUpperRegular`: Observation 7.9 of the paper, with the explicit
  hypotheses `0 < ξ`, `12 ξ ≤ ρ` and `64 ≤ ρ² m`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching

open Finset

section Bipartite

variable {α β : Type*} (r : α → β → Prop) [∀ a b, Decidable (r a b)]

-- **Edges between two finite sets.** The number of pairs $(a, b) \in S \times T$ with
-- $r(a, b)$ is $\sum_{a \in S} |\{b \in T : r(a, b)\}|$.
private theorem card_interedges_eq_sum (S : Finset α) (T : Finset β) :
    (Rel.interedges r S T).card = ∑ a ∈ S, (T.filter (r a)).card := by
  unfold Rel.interedges
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

/-- **Hall's condition gives a matching of a relation between finite sets.** Let $\alpha$ and
$\beta$ be types, let $r \subseteq \alpha \times \beta$ be a relation, and let $A \subseteq \alpha$
and $B \subseteq \beta$ be finite sets. If every $S \subseteq A$ satisfies
$|S| \le |\{b \in B : \exists a \in S,\ r(a, b)\}|$, then there is an injective map
$f : A \to \beta$ with $f(a) \in B$ and $r(a, f(a))$ for every $a \in A$. This restates Mathlib's
form of Hall's marriage theorem for a relation between two finite sets.

Source: [P. Hall, *On representatives of subsets*][hall1935representatives]
(not read; unverified). -/
theorem exists_injective_of_card_le_card_biUnion [DecidableEq β] (A : Finset α) (B : Finset β)
    (hall : ∀ S ⊆ A, S.card ≤ (S.biUnion fun a => B.filter (r a)).card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a, f a ∈ B ∧ r a (f a) := by
  classical
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun a : A => B.filter (r a))).1 (by
      intro s
      have hsub : s.map (Function.Embedding.subtype _) ⊆ A := by
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.2
      have h := hall _ hsub
      rw [Finset.card_map] at h
      refine h.trans (Finset.card_le_card ?_)
      intro b hb
      obtain ⟨x, hx, hbx⟩ := Finset.mem_biUnion.1 hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_biUnion.2 ⟨y, hy, hbx⟩)
  exact ⟨f, hf, fun a => Finset.mem_filter.1 (hfm a)⟩

/-- **Matchings from a minimum-degree sum** (Observation 9.1 of Kang–Kelly–Kühn–Methuku–Osthus). Let
$A \subseteq \alpha$ and $B \subseteq \beta$ be finite sets and $r \subseteq \alpha \times \beta$ a
relation, viewed as the bipartite graph $G$ with parts $A, B$ and an edge $ab$ whenever $r(a, b)$.
Let $\delta_A, \delta_B$ be natural numbers such that every $a \in A$ has at least $\delta_A$
neighbours in $B$ and every $b \in B$ has at least $\delta_B$ neighbours in $A$. If $|A| \le |B|$
and $|A| \le \delta_A + \delta_B$, then $G$ has a matching covering $A$: an injective map
$f : A \to \beta$ with $f(a) \in B$ and $r(a, f(a))$ for every $a \in A$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.1)][kang2023efl]. -/
theorem exists_injective_of_le_add_minDegree (A : Finset α) (B : Finset β) (δA δB : ℕ)
    (hA : ∀ a ∈ A, δA ≤ (B.filter (r a)).card)
    (hB : ∀ b ∈ B, δB ≤ (A.filter fun a => r a b).card)
    (hcard : A.card ≤ B.card) (hδ : A.card ≤ δA + δB) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a, f a ∈ B ∧ r a (f a) := by
  classical
  refine exists_injective_of_card_le_card_biUnion r A B fun S hS => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  by_cases hSA : S.card ≤ δA
  · calc S.card ≤ δA := hSA
      _ ≤ (B.filter (r a)).card := hA a (hS ha)
      _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun a => B.filter (r a)) ha)
  · push Not at hSA
    have hBsub : B ⊆ S.biUnion fun a => B.filter (r a) := by
      intro b hb
      by_contra hnot
      have hdisj : A.filter (fun a => r a b) ⊆ A \ S := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_sdiff]
        refine ⟨hx.1, fun hxS => hnot ?_⟩
        exact Finset.mem_biUnion.2 ⟨x, hxS, Finset.mem_filter.2 ⟨hb, hx.2⟩⟩
      have h1 := Finset.card_le_card hdisj
      have h3 := Finset.card_sdiff_add_card_eq_card hS
      have h2 := hB b hb
      omega
    calc S.card ≤ A.card := Finset.card_le_card hS
      _ ≤ B.card := hcard
      _ ≤ _ := Finset.card_le_card hBsub

/-- **Matchings from upper edge density.** Let $A \subseteq \alpha$ and $B \subseteq \beta$ be
finite sets and $r \subseteq \alpha \times \beta$ a relation, viewed as the bipartite graph $G$
with parts $A, B$ and an edge $ab$ whenever $r(a, b)$. Let $D, t, \lambda$ be real numbers with
$t \le D$, $\lambda \ge 0$ and $\lambda |A| < D$. Suppose every $a \in A$ has at least $D$
neighbours in $B$, and all $S \subseteq A$ and $T \subseteq B$ with $|S|, |T| \ge t$ satisfy
$e_G(S, T) \le \lambda |S| |T|$, where $e_G(S, T)$ is the number of pairs
$(a, b) \in S \times T$ with $r(a, b)$. Then $G$ has a matching covering $A$: an injective map
$f : A \to \beta$ with $f(a) \in B$ and $r(a, f(a))$ for every $a \in A$.

This is derived here from Hall's theorem; `exists_injective_of_isUpperRegular` deduces
Observation 7.8 of Kang, Kelly, Kühn, Methuku and Osthus from it. -/
theorem exists_injective_of_upperDensity (A : Finset α) (B : Finset β) (D t lam : ℝ)
    (hdeg : ∀ a ∈ A, D ≤ (B.filter (r a)).card) (ht : t ≤ D) (hlam0 : 0 ≤ lam)
    (hlam : lam * A.card < D)
    (hreg : ∀ S ⊆ A, ∀ T ⊆ B, t ≤ S.card → t ≤ T.card →
      ((Rel.interedges r S T).card : ℝ) ≤ lam * S.card * T.card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a, f a ∈ B ∧ r a (f a) := by
  classical
  refine exists_injective_of_card_le_card_biUnion r A B fun S hS => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  set T := S.biUnion fun a => B.filter (r a) with hT
  by_contra hlt
  push Not at hlt
  have hsubT : ∀ x ∈ S, B.filter (r x) ⊆ T.filter (r x) := by
    intro x hx b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 hb⟩, hb.2⟩
  have hTD : D ≤ T.card := (hdeg a (hS ha)).trans
    (by exact_mod_cast Finset.card_le_card (Finset.subset_biUnion_of_mem
      (fun a => B.filter (r a)) ha))
  have hltR : (T.card : ℝ) < S.card := by exact_mod_cast hlt
  by_cases hSt : (S.card : ℝ) < t
  · linarith
  push Not at hSt
  have hTsubB : T ⊆ B := by
    intro b hb
    obtain ⟨x, -, hbx⟩ := Finset.mem_biUnion.1 hb
    exact (Finset.mem_filter.1 hbx).1
  have hup := hreg S hS T hTsubB hSt (ht.trans hTD)
  have hlow : (S.card : ℝ) * D ≤ (Rel.interedges r S T).card := by
    rw [card_interedges_eq_sum, Nat.cast_sum]
    calc (S.card : ℝ) * D = ∑ _x ∈ S, D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx => (hdeg x (hS hx)).trans
        (by exact_mod_cast Finset.card_le_card (hsubT x hx))
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩
  have hDT : D ≤ lam * T.card := by
    have h : (S.card : ℝ) * D ≤ S.card * (lam * T.card) := by
      calc (S.card : ℝ) * D ≤ (Rel.interedges r S T).card := hlow
        _ ≤ lam * S.card * T.card := hup
        _ = S.card * (lam * T.card) := by ring
    exact le_of_mul_le_mul_left h hSpos
  have hTA : (T.card : ℝ) ≤ A.card := by
    have : S.card ≤ A.card := Finset.card_le_card hS
    have : (S.card : ℝ) ≤ A.card := by exact_mod_cast this
    linarith
  have := mul_le_mul_of_nonneg_left hTA hlam0
  linarith

/-- **Matchings in upper-regular bipartite graphs** (Observation 7.8 of
Kang–Kelly–Kühn–Methuku–Osthus). Let $\rho, \xi$ be real numbers with $0 \le \xi < \rho$. Let
$A \subseteq \alpha$ and $B \subseteq \beta$ be finite sets and $r \subseteq \alpha \times \beta$
a relation, viewed as the bipartite graph $G$ with parts $A, B$ and an edge $ab$ whenever
$r(a, b)$; write $v(G) = |A| + |B|$ and suppose $\xi\, v(G) \le \rho |A|$. Suppose $G$ is upper
$(\rho, \xi)$-regular between its parts: all $S \subseteq A$ and $T \subseteq B$ with
$|S|, |T| \ge \xi\, v(G)$ satisfy $e_G(S, T) \le (\rho + \xi)|S||T|$, where $e_G(S, T)$ is the
number of pairs $(a, b) \in S \times T$ with $r(a, b)$. If every $a \in A$ has at least
$2 \rho |A|$ neighbours in $B$, then $G$ has a matching covering $A$: an injective map
$f : A \to \beta$ with $f(a) \in B$ and $r(a, f(a))$ for every $a \in A$.

The paper assumes $0 < \xi \ll \rho \le 1$ and upper regularity for all disjoint pairs of vertex
sets; the hypotheses here are weaker.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.8)][kang2023efl]. -/
theorem exists_injective_of_isUpperRegular (A : Finset α) (B : Finset β) (ρ ξ : ℝ)
    (hξ : 0 ≤ ξ) (hξρ : ξ < ρ) (hsize : ξ * (A.card + B.card) ≤ ρ * A.card)
    (hdeg : ∀ a ∈ A, 2 * ρ * A.card ≤ (B.filter (r a)).card)
    (hreg : ∀ S ⊆ A, ∀ T ⊆ B, ξ * (A.card + B.card) ≤ S.card →
      ξ * (A.card + B.card) ≤ T.card →
      ((Rel.interedges r S T).card : ℝ) ≤ (ρ + ξ) * S.card * T.card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a, f a ∈ B ∧ r a (f a) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨fun a => (Finset.notMem_empty _ a.2).elim, fun a => (Finset.notMem_empty _ a.2).elim,
      fun a => (Finset.notMem_empty _ a.2).elim⟩
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hρ : 0 < ρ := by linarith
  have hρA : 0 ≤ ρ * A.card := by positivity
  refine exists_injective_of_upperDensity r A B (2 * ρ * A.card) (ξ * (A.card + B.card))
    (ρ + ξ) hdeg (by linarith) (by linarith) ?_ hreg
  have := mul_lt_mul_of_pos_right (show ρ + ξ < 2 * ρ by linarith) hApos
  linarith

end Bipartite

section Tutte

/-- **Parity in Tutte's condition.** Let $G$ be a simple graph on a finite vertex set $V$ with
$|V|$ even, and let $u \subseteq V$. If $G - u$ has more than $|u|$ odd components (components
with an odd number of vertices), then it has at least $|u| + 2$ odd components. The proof uses
that the number of odd components of $G - u$ has the parity of $|V| - |u|$.

Source: [W. T. Tutte, *The factorization of linear graphs*][tutte1947factorization]
(not read; unverified). -/
theorem ncard_add_two_le_of_isTutteViolator {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : Set V} (hev : Even (Nat.card V)) (h : G.IsTutteViolator u) :
    u.ncard + 2 ≤ ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard := by
  have hmod := (MathlibExt.GraphTheory.TutteDeficiencyWanted.tutte_deficiency_properties G).2.2 u
  simp only [MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency] at hmod
  rw [SimpleGraph.IsTutteViolator] at h
  obtain ⟨k, hk⟩ := hev
  rw [Int.ModEq] at hmod
  omega

/-- **Tutte's theorem with parity.** Let $G$ be a simple graph on a finite vertex set $V$ with
$|V|$ even. If $G$ has no perfect matching, then there is a vertex set $u \subseteq V$ such that
$G - u$ has at least $|u| + 2$ odd components (components with an odd number of vertices). This
combines Mathlib's form of Tutte's theorem with the parity of the number of odd components.

Source: [W. T. Tutte, *The factorization of linear graphs*][tutte1947factorization]
(not read; unverified). -/
theorem exists_ncard_add_two_le_of_not_exists_isPerfectMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} (hev : Even (Nat.card V))
    (h : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ u : Set V, u.ncard + 2 ≤ ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard := by
  obtain ⟨u, hu⟩ := SimpleGraph.exists_isTutteViolator (fun M hM => h ⟨M, hM⟩) hev
  exact ⟨u, ncard_add_two_le_of_isTutteViolator hev hu⟩

end Tutte

section UpperRegular

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adding a vertex to the left side of a cut. -/
private lemma sum_insert_left [DecidableEq V] (P Q : Finset V) {v : V} (hv : v ∉ P) :
    ∑ x ∈ insert v P, (Q.filter (G.Adj x)).card =
      ∑ x ∈ P, (Q.filter (G.Adj x)).card + (Q.filter (G.Adj v)).card := by
  rw [Finset.sum_insert hv, add_comm]

/-- Adding a vertex to the right side of a cut. -/
private lemma sum_insert_right [DecidableEq V] (P Q : Finset V) {v : V} (hv : v ∉ Q) :
    ∑ x ∈ P, ((insert v Q).filter (G.Adj x)).card =
      ∑ x ∈ P, (Q.filter (G.Adj x)).card + (P.filter (G.Adj v)).card := by
  rw [Finset.card_filter (G.Adj v) P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.filter_insert]
  by_cases hxv : G.Adj x v
  · have hvf : v ∉ Q.filter (G.Adj x) := fun h => hv (Finset.mem_filter.1 h).1
    simp [hxv, hxv.symm, Finset.card_insert_of_notMem hvf]
  · simp [hxv, G.adj_comm v x]

/-- **Local optimality of a maximum cut.** If `P ⊆ C` maximises the number of edges between `P`
and `C \ P`, then every vertex of `C` has at most half of its neighbours in `C` on its own side:
`|N(v) ∩ C| ≤ 2 |N(v) ∩ (other side)|`. -/
private lemma maxCut_local [DecidableEq V] (C P : Finset V) (hPC : P ⊆ C)
    (hmax : ∀ P' ∈ C.powerset, ∑ x ∈ P', ((C \ P').filter (G.Adj x)).card ≤
      ∑ x ∈ P, ((C \ P).filter (G.Adj x)).card) :
    (∀ v ∈ P, (C.filter (G.Adj v)).card ≤ 2 * ((C \ P).filter (G.Adj v)).card) ∧
    (∀ v ∈ C \ P, (C.filter (G.Adj v)).card ≤ 2 * (P.filter (G.Adj v)).card) := by
  constructor
  · intro v hv
    have hvC := hPC hv
    have hvP' : v ∉ P.erase v := Finset.notMem_erase v P
    have hvQ : v ∉ C \ P := fun h => (Finset.mem_sdiff.1 h).2 hv
    have h1 := hmax (P.erase v) (Finset.mem_powerset.2 ((Finset.erase_subset v P).trans hPC))
    rw [Finset.sdiff_erase hvC, sum_insert_right G _ _ hvQ] at h1
    have hR : ∑ x ∈ P, ((C \ P).filter (G.Adj x)).card = ((C \ P).filter (G.Adj v)).card +
        ∑ x ∈ P.erase v, ((C \ P).filter (G.Adj x)).card :=
      (Finset.add_sum_erase P (fun x => ((C \ P).filter (G.Adj x)).card) hv).symm
    have hsplit : C.filter (G.Adj v) ⊆
        (P.erase v).filter (G.Adj v) ∪ (C \ P).filter (G.Adj v) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_sdiff]
      by_cases hyP : y ∈ P
      · exact Or.inl ⟨⟨(G.ne_of_adj hy.2).symm, hyP⟩, hy.2⟩
      · exact Or.inr ⟨⟨hy.1, hyP⟩, hy.2⟩
    have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    omega
  · intro v hv
    have hvP : v ∉ P := (Finset.mem_sdiff.1 hv).2
    have hvC : v ∈ C := (Finset.mem_sdiff.1 hv).1
    have hvQ' : v ∉ (C \ P).erase v := Finset.notMem_erase v _
    have h1 := hmax (insert v P) (Finset.mem_powerset.2 (Finset.insert_subset hvC hPC))
    rw [Finset.sdiff_insert, sum_insert_left G _ _ hvP] at h1
    have hR := sum_insert_right G P ((C \ P).erase v) hvQ'
    rw [Finset.insert_erase hv] at hR
    have hsplit : C.filter (G.Adj v) ⊆
        P.filter (G.Adj v) ∪ ((C \ P).erase v).filter (G.Adj v) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_sdiff]
      by_cases hyP : y ∈ P
      · exact Or.inl ⟨hyP, hy.2⟩
      · exact Or.inr ⟨⟨(G.ne_of_adj hy.2).symm, hy.1, hyP⟩, hy.2⟩
    have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    omega

/-- The edges from `P` to `T` number at least `|P| · d` when every vertex of `P` has at least `d`
neighbours in `T`. -/
private lemma mul_le_card_interedges (P T : Finset V) (d : ℝ)
    (h : ∀ v ∈ P, d ≤ (T.filter (G.Adj v)).card) :
    (P.card : ℝ) * d ≤ (G.interedges P T).card := by
  classical
  rw [SimpleGraph.interedges, card_interedges_eq_sum, Nat.cast_sum]
  calc (P.card : ℝ) * d = ∑ _x ∈ P, d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

variable [Fintype V]

/-- The degree of a vertex whose neighbours all lie in `S ∪ C` is at most the number of its
neighbours in `S` plus the number in `C`. -/
private lemma degree_le_card_filter_add (v : V) (S C : Finset V)
    (h : ∀ w, G.Adj v w → w ∈ S ∨ w ∈ C) :
    G.degree v ≤ (S.filter (G.Adj v)).card + (C.filter (G.Adj v)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro w hw
  rw [Finset.mem_filter] at hw
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases h w hw.2 with h | h
  · exact Or.inl ⟨h, hw.2⟩
  · exact Or.inr ⟨h, hw.2⟩

/-- **No Tutte obstruction in a dense upper-regular graph.** Under the hypotheses of
`exists_isPerfectMatching_of_isUpperRegular`, there is no vertex set `S` together with
`|S| + 2` pairwise disjoint nonempty vertex sets avoiding `S` that are closed under adjacency
outside `S` (such as the components of `G - S`). -/
private lemma not_tutte_obstruction (ρ ξ : ℝ) (hξ0 : 0 < ξ) (hξ : 12 * ξ ≤ ρ)
    (hm : 64 ≤ ρ ^ 2 * Fintype.card V)
    (hdeg : ∀ v, 3 * ρ * Fintype.card V / 4 ≤ G.degree v)
    (hreg : ∀ S T : Finset V, Disjoint S T → ξ * Fintype.card V ≤ S.card →
      ξ * Fintype.card V ≤ T.card →
      ((G.interedges S T).card : ℝ) ≤ (ρ + ξ) * S.card * T.card)
    {ι : Type*} (I : Finset ι) (K : ι → Finset V) (S : Finset V)
    (hne : ∀ i ∈ I, (K i).Nonempty)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hS : ∀ i ∈ I, Disjoint (K i) S)
    (hclosed : ∀ i ∈ I, ∀ v ∈ K i, ∀ w, G.Adj v w → w ∈ S ∨ w ∈ K i)
    (hcard : S.card + 2 ≤ I.card) : False := by
  classical
  set n := Fintype.card V with hn
  have hρ : 0 < ρ := by linarith
  have hnR : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    have : ρ ^ 2 * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  -- the sets `K i` and `S` fit into the vertex set
  have hpd : (I : Set ι).PairwiseDisjoint K := fun i hi j hj hij => hdisj i hi j hj hij
  have hsumK : ∀ J ⊆ I, ∑ i ∈ J, (K i).card ≤ n := by
    intro J hJ
    rw [← Finset.card_biUnion (hpd.subset hJ)]
    exact Finset.card_le_univ _
  have hsumKS : ∑ i ∈ I, (K i).card + S.card ≤ n := by
    rw [← Finset.card_biUnion hpd]
    have hd : Disjoint (I.biUnion K) S := by
      rw [Finset.disjoint_biUnion_left]
      exact hS
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  have hcardJ : ∀ J ⊆ I, J.card ≤ ∑ i ∈ J, (K i).card := by
    intro J hJ
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Finset.card_pos.2 (hne i (hJ hi))
  have hSn : 2 * S.card + 2 ≤ n := by
    have := hcardJ I subset_rfl
    omega
  -- degrees into `S` and into the own set
  have hdegK : ∀ i ∈ I, ∀ v ∈ K i,
      (G.degree v : ℝ) ≤ (S.filter (G.Adj v)).card + ((K i).filter (G.Adj v)).card := by
    intro i hi v hv
    exact_mod_cast degree_le_card_filter_add G v S (K i) (hclosed i hi v hv)
  set Ism := I.filter fun i => ((K i).card : ℝ) ≤ ρ * n / 8 with hIsm
  set X := Ism.biUnion K with hX
  have hIsmI : Ism ⊆ I := Finset.filter_subset _ _
  by_cases hXbig : ξ * n ≤ X.card
  · -- many vertices in small sets: they send many edges to `S`
    have hXS : Disjoint X S := by
      rw [hX, Finset.disjoint_biUnion_left]
      exact fun i hi => hS i (hIsmI hi)
    have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hXbig
    have hdegS : ∀ v ∈ X, 5 * ρ * n / 8 ≤ (S.filter (G.Adj v)).card := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 hv
      have hiI := hIsmI hi
      have hsmall : ((K i).card : ℝ) ≤ ρ * n / 8 := (Finset.mem_filter.1 hi).2
      have h1 := hdegK i hiI v hvi
      have h2 : (((K i).filter (G.Adj v)).card : ℝ) ≤ (K i).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h3 := hdeg v
      linarith
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (by exact_mod_cast hXpos)
    have hSbig : ξ * n ≤ S.card := by
      have h1 := hdegS v₀ hv₀
      have h2 : ((S.filter (G.Adj v₀)).card : ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h3 : ξ * n ≤ 5 * ρ * n / 8 := by nlinarith
      linarith
    have hlow := mul_le_card_interedges G X S (5 * ρ * n / 8) hdegS
    have hup := hreg X S hXS hXbig hSbig
    have hkey : 5 * ρ * n / 8 ≤ (ρ + ξ) * S.card := by
      have h : (X.card : ℝ) * (5 * ρ * n / 8) ≤ X.card * ((ρ + ξ) * S.card) := by
        calc (X.card : ℝ) * (5 * ρ * n / 8) ≤ (G.interedges X S).card := hlow
          _ ≤ (ρ + ξ) * X.card * S.card := hup
          _ = X.card * ((ρ + ξ) * S.card) := by ring
      exact le_of_mul_le_mul_left h hXpos
    have hSnR : 2 * (S.card : ℝ) + 2 ≤ n := by exact_mod_cast hSn
    have hS0 : (0 : ℝ) ≤ S.card := by positivity
    nlinarith
  · -- few vertices in small sets: some set is large and spans a dense max cut
    push Not at hXbig
    set Ilg := I.filter fun i => ¬ ((K i).card : ℝ) ≤ ρ * n / 8 with hIlg
    have hIlgI : Ilg ⊆ I := Finset.filter_subset _ _
    have hIcard : Ism.card + Ilg.card = I.card := Finset.card_filter_add_card_filter_not _
    have hIsmX : Ism.card ≤ X.card := by
      rw [hX, Finset.card_biUnion (hpd.subset hIsmI)]
      exact hcardJ Ism hIsmI
    have hIlgρ : (Ilg.card : ℝ) * ρ ≤ 8 := by
      have h1 : (Ilg.card : ℝ) * (ρ * n / 8) ≤ ∑ i ∈ Ilg, ((K i).card : ℝ) := by
        calc (Ilg.card : ℝ) * (ρ * n / 8) = ∑ _i ∈ Ilg, ρ * n / 8 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun i hi => le_of_lt (by
              have := (Finset.mem_filter.1 hi).2
              push Not at this
              exact this)
      have h2 : ∑ i ∈ Ilg, ((K i).card : ℝ) ≤ n := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.2 (hsumK Ilg hIlgI)
      have h3 : (Ilg.card : ℝ) * (ρ * n / 8) = (Ilg.card * ρ) * n / 8 := by ring
      have h4 : (Ilg.card * ρ) * (n : ℝ) ≤ 8 * n := by linarith
      exact le_of_mul_le_mul_right h4 hnR
    have hSlt : (S.card : ℝ) < ξ * n + Ilg.card := by
      have : (S.card : ℝ) + 2 ≤ X.card + Ilg.card := by
        have : S.card + 2 ≤ X.card + Ilg.card := by omega
        exact_mod_cast this
      linarith
    have hSρ : (S.card : ℝ) * ρ < ξ * n * ρ + 8 := by
      have := mul_lt_mul_of_pos_right hSlt hρ
      nlinarith
    -- a set of at most half the vertices
    obtain ⟨c, hcI, hc2⟩ : ∃ c ∈ I, 2 * (K c).card ≤ n := by
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < I.card)
      have hu : (K i).card + (K j).card ≤ n := by
        rw [← Finset.card_union_of_disjoint (hdisj i hi j hj hij)]
        exact Finset.card_le_univ _
      by_cases hle : (K i).card ≤ (K j).card
      · exact ⟨i, hi, by omega⟩
      · exact ⟨j, hj, by omega⟩
    set C := K c with hC
    set d : ℝ := 3 * ρ * n / 4 - S.card with hd
    have hdC : ∀ v ∈ C, d ≤ (C.filter (G.Adj v)).card := by
      intro v hv
      have h1 := hdegK c hcI v hv
      have h2 : ((S.filter (G.Adj v)).card : ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h3 := hdeg v
      linarith
    have hd2 : 2 * ξ * n ≤ d := by
      have h1 : ξ * n * ρ ≤ ρ ^ 2 * n / 12 := by nlinarith
      have h2 : 0 < ρ * (d - 2 * ξ * n) := by nlinarith
      have := (pos_of_mul_pos_right h2 hρ.le)
      linarith
    -- a maximum cut of `C`
    obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image C.powerset
      (fun P => ∑ x ∈ P, ((C \ P).filter (G.Adj x)).card) ⟨∅, Finset.empty_mem_powerset C⟩
    have hPC : P ⊆ C := Finset.mem_powerset.1 hPmem
    obtain ⟨hPloc, hQloc⟩ := maxCut_local G C P hPC hPmax
    set Q := C \ P with hQ
    have hdP : ∀ v ∈ P, d / 2 ≤ (Q.filter (G.Adj v)).card := by
      intro v hv
      have h1 := hdC v (hPC hv)
      have h2 : ((C.filter (G.Adj v)).card : ℝ) ≤ 2 * (Q.filter (G.Adj v)).card := by
        exact_mod_cast hPloc v hv
      linarith
    have hdQ : ∀ v ∈ Q, d / 2 ≤ (P.filter (G.Adj v)).card := by
      intro v hv
      have h1 := hdC v (Finset.mem_sdiff.1 hv).1
      have h2 : ((C.filter (G.Adj v)).card : ℝ) ≤ 2 * (P.filter (G.Adj v)).card := by
        exact_mod_cast hQloc v hv
      linarith
    have hCne : C.Nonempty := hne c hcI
    have hdpos : 0 < d := by nlinarith
    -- both sides of the cut are large
    have hPbig : d / 2 ≤ P.card ∧ d / 2 ≤ Q.card := by
      have hPQ : ∀ v ∈ P, d / 2 ≤ Q.card := fun v hv => (hdP v hv).trans
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
      have hQP : ∀ v ∈ Q, d / 2 ≤ P.card := fun v hv => (hdQ v hv).trans
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
      obtain ⟨v, hv⟩ := hCne
      by_cases hvP : v ∈ P
      · have h1 := hPQ v hvP
        have hQne : (0 : ℝ) < Q.card := by linarith
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by exact_mod_cast hQne)
        exact ⟨hQP w hw, h1⟩
      · have hvQ : v ∈ Q := Finset.mem_sdiff.2 ⟨hv, hvP⟩
        have h1 := hQP v hvQ
        have hPne : (0 : ℝ) < P.card := by linarith
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by exact_mod_cast hPne)
        exact ⟨h1, hPQ w hw⟩
    have hPξ : ξ * n ≤ P.card := by linarith [hPbig.1]
    have hQξ : ξ * n ≤ Q.card := by linarith [hPbig.2]
    have hPpos : (0 : ℝ) < P.card := by linarith
    have hQpos : (0 : ℝ) < Q.card := by linarith
    have hdisjPQ : Disjoint P Q := Finset.disjoint_sdiff
    have hQ1 : d / 2 ≤ (ρ + ξ) * Q.card := by
      have hlow := mul_le_card_interedges G P Q (d / 2) hdP
      have hup := hreg P Q hdisjPQ hPξ hQξ
      have h : (P.card : ℝ) * (d / 2) ≤ P.card * ((ρ + ξ) * Q.card) := by
        calc (P.card : ℝ) * (d / 2) ≤ (G.interedges P Q).card := hlow
          _ ≤ (ρ + ξ) * P.card * Q.card := hup
          _ = P.card * ((ρ + ξ) * Q.card) := by ring
      exact le_of_mul_le_mul_left h hPpos
    have hP1 : d / 2 ≤ (ρ + ξ) * P.card := by
      have hlow := mul_le_card_interedges G Q P (d / 2) hdQ
      have hup := hreg Q P hdisjPQ.symm hQξ hPξ
      have h : (Q.card : ℝ) * (d / 2) ≤ Q.card * ((ρ + ξ) * P.card) := by
        calc (Q.card : ℝ) * (d / 2) ≤ (G.interedges Q P).card := hlow
          _ ≤ (ρ + ξ) * Q.card * P.card := hup
          _ = Q.card * ((ρ + ξ) * P.card) := by ring
      exact le_of_mul_le_mul_left h hQpos
    have hCcard : (Q.card : ℝ) + P.card = C.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hPC
    have hCn : 2 * (C.card : ℝ) ≤ n := by exact_mod_cast hc2
    have hdle : d ≤ (ρ + ξ) * C.card := by nlinarith
    have hdle2 : d ≤ (ρ + ξ) * n / 2 := by nlinarith
    have h1 : ρ * n / 4 - ξ * n / 2 ≤ S.card := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hρ.le
    nlinarith

/-- **Perfect matchings in upper-regular graphs** (Observation 7.9 of
Kang–Kelly–Kühn–Methuku–Osthus). Let $G$ be a simple graph on a finite vertex set of size $m$, $m$
even, and let $\rho, \xi$ be real numbers with $0 < \xi$, $12 \xi \le \rho$ and $64 \le \rho^2 m$.
Suppose $G$ is upper $(\rho, \xi)$-regular, that is $e_G(S, T) \le (\rho + \xi)|S||T|$ for all
disjoint vertex sets $S, T$ with $|S|, |T| \ge \xi m$, where $e_G(S, T)$ is the number of pairs
$(s, t) \in S \times T$ with $st$ an edge, and every vertex has degree at least $3 \rho m / 4$. Then
$G$ has a perfect matching.

The paper's hierarchy $0 < 1/m \ll \xi \ll \rho \le 1$ is made explicit as $12 \xi \le \rho$ and
$64 \le \rho^2 m$; the hypothesis $\rho \le 1$ is not needed. The proof applies Tutte's theorem:
otherwise some vertex set $S$ leaves at least $|S| + 2$ odd components; if their small members cover
at least $\xi m$ vertices, these vertices send too many edges to $S$, and otherwise a component with
at most $m / 2$ vertices has a maximum cut that is too dense.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 7.9)][kang2023efl]. -/
theorem exists_isPerfectMatching_of_isUpperRegular (ρ ξ : ℝ) (hξ0 : 0 < ξ) (hξ : 12 * ξ ≤ ρ)
    (hm : 64 ≤ ρ ^ 2 * Fintype.card V) (heven : Even (Fintype.card V))
    (hdeg : ∀ v, 3 * ρ * Fintype.card V / 4 ≤ G.degree v)
    (hreg : ∀ S T : Finset V, Disjoint S T → ξ * Fintype.card V ≤ S.card →
      ξ * Fintype.card V ≤ T.card →
      ((G.interedges S T).card : ℝ) ≤ (ρ + ξ) * S.card * T.card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  by_contra hno
  obtain ⟨u, hu⟩ := exists_ncard_add_two_le_of_not_exists_isPerfectMatching
    (by rwa [Nat.card_eq_fintype_card]) hno
  set H := ((⊤ : G.Subgraph).deleteVerts u).coe with hH
  have hmemV : ∀ v, v ∈ ((⊤ : G.Subgraph).deleteVerts u).verts ↔ v ∉ u := by
    intro v
    simp
  let K : H.ConnectedComponent → Finset V := fun c =>
    univ.filter fun v => ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts u).verts,
      H.connectedComponentMk ⟨v, h⟩ = c
  have hmemK : ∀ c v, v ∈ K c ↔ ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts u).verts,
      H.connectedComponentMk ⟨v, h⟩ = c := by
    intro c v
    simp [K]
  have hfin : H.oddComponents.Finite := Set.toFinite _
  set I := hfin.toFinset with hI
  set S := univ.filter fun v => v ∈ u with hS
  have hSu : (S : Set V) = u := by
    ext v
    simp [S]
  refine not_tutte_obstruction G ρ ξ hξ0 hξ hm hdeg hreg I K S ?_ ?_ ?_ ?_ ?_
  · intro c _
    obtain ⟨⟨v, hv⟩, hvc⟩ := c.exists_rep
    exact ⟨v, (hmemK c v).2 ⟨hv, hvc⟩⟩
  · intro c _ c' _ hcc'
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨h, rfl⟩ := (hmemK c v).1 hv
    obtain ⟨h', hc'⟩ := (hmemK c' v).1 hv'
    exact hcc' hc'
  · intro c _
    rw [Finset.disjoint_left]
    intro v hv hvS
    obtain ⟨h, -⟩ := (hmemK c v).1 hv
    exact (hmemV v).1 h (by simpa [S] using hvS)
  · intro c _ v hv w hadj
    by_cases hwu : w ∈ u
    · exact Or.inl (by simpa [S] using hwu)
    · right
      obtain ⟨h, hc⟩ := (hmemK c v).1 hv
      have hw : w ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := (hmemV w).2 hwu
      have hadj' : H.Adj ⟨v, h⟩ ⟨w, hw⟩ :=
        SimpleGraph.Subgraph.deleteVerts_adj.2
          ⟨Set.mem_univ _, (hmemV v).1 h, Set.mem_univ _, hwu, by simpa using hadj⟩
      exact (hmemK c w).2 ⟨hw, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        hadj').symm.trans hc⟩
  · have h1 : u.ncard = S.card := by rw [← hSu, Set.ncard_coe_finset]
    have h2 : H.oddComponents.ncard = I.card := Set.ncard_eq_toFinset_card _ hfin
    rw [← h1, ← h2]
    exact hu

end UpperRegular

end MathlibExt.Combinatorics.Matching
