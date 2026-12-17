/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import MathlibExt.Combinatorics.SimpleGraph.VizingFewMaxDegree

/-!
# Vizing's theorems for graphs given by their edge sets (Theorem 4.5)

A finite graph on `V` whose edges are two-element vertex sets is a `Finset (Finset V)`. This file
transfers Vizing's theorem `vizing` and its sharpening
`vizing_of_card_filter_degree_eq_le_two` (namespace
`MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted`) from Mathlib's `SimpleGraph` to that
encoding, giving Theorem 4.5 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618.

## Main results

* `toSimpleGraph G`: the simple graph whose adjacent pairs are the edges of `G`.
* `ErdosFaberLovasz.thm_4_5`: Theorem 4.5 in the form `Thm45Statement` (the second part assumes
  `D > 0`, since `EdgeColorable ∅ 0` fails: no map `Finset V → Fin 0` exists).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/- **Simple graph of a family of vertex sets.** For a finite family $G$ of subsets of $V$,
this is the simple graph on $V$ in which $u$ and $v$ are adjacent exactly when $u \ne v$ and
$\{u, v\} \in G$. -/
def toSimpleGraph (G : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ G
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : Finset (Finset V)) : DecidableRel (toSimpleGraph G).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ({u, v} : Finset V) ∈ G))

/- **Adjacency in the simple graph of a family of vertex sets.** In the simple graph of $G$,
$u$ and $v$ are adjacent if and only if $u \ne v$ and $\{u, v\} \in G$. -/
@[simp]
theorem toSimpleGraph_adj {G : Finset (Finset V)} {u v : V} :
    (toSimpleGraph G).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ G :=
  Iff.rfl

/-- **Two-element sets through a given vertex.** If $|e| = 2$ and $v \in e$, then
$e = \{v, a\}$ for some $a \ne v$. -/
private theorem exists_eq_pair_of_card_eq_two_of_mem {e : Finset V} {v : V} (he : e.card = 2)
    (hv : v ∈ e) :
    ∃ a, v ≠ a ∧ e = {v, a} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨y, hxy, rfl⟩
  · rw [Finset.mem_singleton] at hv
    subst hv
    exact ⟨x, hxy.symm, Finset.pair_comm _ _⟩

/-- **Degrees of the simple graph of an edge set.** If every edge of $G$ has exactly two
vertices, then the degree of $v$ in the simple graph of $G$ equals the number $d_G(v)$ of edges of
$G$ containing $v$. -/
private theorem degree_toSimpleGraph [Fintype V] {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    (v : V) : (toSimpleGraph G).degree v = degree G v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, degree]
  refine Finset.card_bij (fun w _ => ({v, w} : Finset V)) (fun w hw => ?_)
    (fun w₁ hw₁ w₂ _ h => ?_) (fun e he => ?_)
  · rw [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj] at hw
    exact mem_filter.2 ⟨hw.2, mem_insert_self v _⟩
  · rw [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj] at hw₁
    have hw : w₁ ∈ ({v, w₂} : Finset V) := by
      rw [← h]
      exact mem_insert_of_mem (mem_singleton_self w₁)
    rcases mem_insert.1 hw with hv | hw
    · exact absurd hv.symm hw₁.1
    · exact mem_singleton.1 hw
  · obtain ⟨heG, hve⟩ := mem_filter.1 he
    obtain ⟨a, hva, rfl⟩ := exists_eq_pair_of_card_eq_two_of_mem (hG e heG) hve
    exact ⟨a, by rw [SimpleGraph.mem_neighborFinset, toSimpleGraph_adj]; exact ⟨hva, heG⟩, rfl⟩

/-- **Maximum degree of the simple graph of an edge set.** If every edge of $G$ has exactly two
vertices and $d_G(v) \le D$ for every vertex $v$, then the simple graph of $G$ has maximum degree
at most $D$. -/
private theorem maxDegree_toSimpleGraph_le [Fintype V] {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2) {D : ℕ} (hD : ∀ v, degree G v ≤ D) :
    (toSimpleGraph G).maxDegree ≤ D := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  rw [degree_toSimpleGraph hG v]
  exact hD v

/-- **Edge colourings of the simple graph of an edge set.** Let every edge of $G$ have exactly
two vertices and let $k > 0$. If the simple graph of $G$ admits a proper edge colouring with colours
in $\{0, \dots, k - 1\}$, then $G$ is $k$-edge-colourable. -/
private theorem edgeColorable_of_edgeLabeling {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    {k : ℕ} (hk : 0 < k) (C : (toSimpleGraph G).EdgeLabeling (Fin k))
    (hC : SimpleGraph.EdgeColoringWanted.IsProperEdgeColoring C) : EdgeColorable G k := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Finset V → Fin k, ∀ {v a : V} (hva : v ≠ a)
      (hG' : ({v, a} : Finset V) ∈ G),
      c {v, a} = C ⟨s(v, a), (toSimpleGraph G).mem_edgeSet.2 ⟨hva, hG'⟩⟩ := by
    refine ⟨fun e => if h : ∃ x : (toSimpleGraph G).edgeSet, ∀ w, w ∈ (x : Sym2 V) ↔ w ∈ e
      then C h.choose else ⟨0, hk⟩, fun {v a} hva hG' => ?_⟩
    have hex : ∃ x : (toSimpleGraph G).edgeSet, ∀ w, w ∈ (x : Sym2 V) ↔
        w ∈ ({v, a} : Finset V) :=
      ⟨⟨s(v, a), (toSimpleGraph G).mem_edgeSet.2 ⟨hva, hG'⟩⟩, fun w => by simp [Sym2.mem_iff]⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    congr 1
    apply Subtype.ext
    apply Sym2.ext
    intro w
    rw [hex.choose_spec w]
    simp [Sym2.mem_iff]
  refine ⟨c, fun e he f hf hef hint => ?_⟩
  obtain ⟨v, hv⟩ := hint
  rw [mem_inter] at hv
  obtain ⟨a, hva, rfl⟩ := exists_eq_pair_of_card_eq_two_of_mem (hG e he) hv.1
  obtain ⟨b, hvb, rfl⟩ := exists_eq_pair_of_card_eq_two_of_mem (hG f hf) hv.2
  have hab : a ≠ b := by
    rintro rfl
    exact hef rfl
  rw [hc hva he, hc hvb hf]
  exact hC (v := v) (w₁ := a) (w₂ := b) ⟨hva, he⟩ ⟨hvb, hf⟩ hab

end MathlibExt.Combinatorics.LinearHypergraph

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

/-- **Vizing's theorem for edge sets.** If every edge of the finite graph $G$ has exactly two
vertices and $d_G(v) \le D$ for every vertex $v$, then $G$ is $(D + 1)$-edge-colourable.

This restates `MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.vizing` for edge sets.

Sources:
- [V. G. Vizing, *On an estimate of the chromatic class of a p-graph*][vizing1964estimate]
  (not read; unverified).
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.5, first part)][kang2023efl]. -/
private theorem edgeColorable_succ_of_degree_le {V : Type*} [Finite V] [DecidableEq V]
    {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {D : ℕ} (hD : ∀ v, degree G v ≤ D) :
    EdgeColorable G (D + 1) := by
  have := Fintype.ofFinite V
  obtain ⟨C, hC⟩ := SimpleGraph.EdgeColoringWanted.vizing (toSimpleGraph G)
  have hmax := maxDegree_toSimpleGraph_le hG hD
  exact (edgeColorable_of_edgeLabeling hG (Nat.succ_pos _) C hC).of_le (by omega)

/-- **Vizing's theorem for edge sets with few vertices of maximum degree.** Let $D > 0$, let every
edge of the finite graph $G$ have exactly two vertices, and let $d_G(v) \le D$ for every vertex
$v$. If at most two vertices $v$ have $d_G(v) = D$, then $G$ is $D$-edge-colourable. This
restates
`MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.vizing_of_card_filter_degree_eq_le_two`
for edge sets.

Sources:
- [V. G. Vizing, *The chromatic class of a multigraph*][vizing1965chromatic] (not read; unverified).
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.5, second part)][kang2023efl], with $D > 0$. -/
private theorem edgeColorable_of_card_filter_degree_eq_le_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {D : ℕ}
    (hD : ∀ v, degree G v ≤ D) (hpos : 0 < D)
    (hcard : (univ.filter fun v => degree G v = D).card ≤ 2) :
    EdgeColorable G D := by
  obtain ⟨C, hC⟩ :=
    SimpleGraph.EdgeColoringWanted.vizing_of_card_filter_degree_eq_le_two (toSimpleGraph G) D
    (maxDegree_toSimpleGraph_le hG hD)
    ((congrArg Finset.card (Finset.filter_congr fun v _ => by
      rw [degree_toSimpleGraph hG v])).trans_le hcard)
  exact edgeColorable_of_edgeLabeling hG hpos C hC

/-- **Vizing's theorem** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 4.5). Let $G$ be a graph on a
finite vertex set $V$, given as a set of two-element subsets of $V$, and let $D \in \mathbb N$ with
$d_G(v) \le D$ for every vertex $v$. Then $G$ admits a proper edge colouring with colours in $[D +
1] = \{0, \dots, D\}$ (distinct edges sharing a vertex get distinct colours). If moreover $D > 0$
and at most two vertices $v$ have $d_G(v) = D$, then $G$ admits a proper edge colouring with colours
in $[D] = \{0, \dots, D - 1\}$.

The paper states the second part without $D > 0$. A colouring here assigns a colour to every
subset of $V$, so none takes values in $[0] = \emptyset$; the paper applies the second part only
with $D > 0$.

Sources:
- [V. G. Vizing, *On an estimate of the chromatic class of a p-graph*][vizing1964estimate]
  (not read; unverified).
- [V. G. Vizing, *The chromatic class of a multigraph*][vizing1965chromatic] (not read; unverified).
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 4.5)][kang2023efl]. -/
theorem thm_4_5_of_pos :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)), (∀ e ∈ G, e.card = 2) →
    ∀ D : ℕ, (∀ v, degree G v ≤ D) →
      EdgeColorable G (D + 1) ∧ (0 < D → (univ.filter fun v => degree G v = D).card ≤ 2 →
        EdgeColorable G D) :=
  fun _ _ _ _ hG _ hD => ⟨edgeColorable_succ_of_degree_le hG hD,
    fun hpos hcard => edgeColorable_of_card_filter_degree_eq_le_two hG hD hpos hcard⟩

/-- **Vizing's theorem** (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 4.5). Let $G$ be a graph on a
finite vertex set $V$, given as a set of two-element subsets of $V$, and let $D \in \mathbb N$ with
$d_G(v) \le D$ for every vertex $v$. Then $G$ admits a proper edge colouring with colours in $[D +
1] = \{0, \dots, D\}$ (distinct edges sharing a vertex get distinct colours). If moreover $D > 0$
and at most two vertices $v$ have $d_G(v) = D$, then $G$ admits a proper edge colouring with colours
in $[D] = \{0, \dots, D - 1\}$.

The paper states the second part without $D > 0$. A colouring here assigns a colour to every
subset of $V$, so none takes values in $[0] = \emptyset$; the paper applies the second part only
with $D > 0$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 4.5)][kang2023efl]. -/
theorem thm_4_5 : Thm45Statement := thm_4_5_of_pos

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
