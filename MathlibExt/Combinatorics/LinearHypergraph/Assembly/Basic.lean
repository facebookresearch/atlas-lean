/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import MathlibExt.Combinatorics.SimpleGraph.Vizing
import MathlibExt.Combinatorics.LinearHypergraph.Counting
public import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph

/-!
# Elementary facts for the final assembly of the Erdős–Faber–Lovász proof

Facts used by the proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698). A graph is a finite set of two-element vertex sets.

## Main results

* `edgeColorable_of_degree_le`: Vizing's theorem restated for graphs given as sets of pairs.
* `IsLinear.degree_twoEdges_add_card_le`: $d_G(w) + |e| \le n$ for $w \in e$, $|e| \ge 3$.
* `twoEdges_regEdge_regIndex`: $H_{\mathrm{reg}}$ and $H$ have the same graph part, so the same
  set $U$, graph $G'$ and absorbers.
* `IsAbsorber.mono_family`: an absorber for $\mathcal V$ is one for every
  $\mathcal V' \subseteq \mathcal V$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Vizing's theorem for graphs given as sets of pairs -/

omit [DecidableEq V] in
/-- Two presentations of the same two-element set give the same unordered pair. -/
theorem sym2_eq_of_pair_eq [DecidableEq V] {a b x y : V} (hab : a ≠ b)
    (h : ({a, b} : Finset V) = {x, y}) : s(a, b) = s(x, y) := by
  have ha : a = x ∨ a = y := by
    have : a ∈ ({x, y} : Finset V) := by rw [← h]; simp
    simpa using this
  have hb : b = x ∨ b = y := by
    have : b ∈ ({x, y} : Finset V) := by rw [← h]; simp
    simpa using this
  have hx : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Finset V) := by rw [h]; simp
    simpa using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hab

/-- The simple graph whose edges are the two-element sets of `G`. -/
def pairGraph (G : Finset (Finset V)) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u, v} : Finset V) ∈ G
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- **Edge colourings of sets of pairs from Vizing's theorem.** If every element of `G` has two
vertices and every vertex lies in at most $D$ of them, then `G` has a proper edge colouring with
$D + 1$ colours. This restates Vizing's theorem (V. G. Vizing, Diskret. Analiz 3 (1964), 25–30),
`MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.vizing`, for sets of pairs. -/
theorem edgeColorable_of_degree_le [Finite V] (G : Finset (Finset V))
    (hG : ∀ e ∈ G, e.card = 2) (D : ℕ) (hΔ : ∀ v, degree G v ≤ D) :
    EdgeColorable G (D + 1) := by
  classical
  have := Fintype.ofFinite V
  set SG := pairGraph G
  have hdeg : ∀ v, SG.degree v ≤ D := by
    intro v
    refine le_trans ?_ (hΔ v)
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, degree]
    refine Finset.card_le_card_of_injOn (fun u => ({v, u} : Finset V)) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, _root_.SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.2 ⟨hu.2, by simp⟩
    · intro u hu u' hu' heq
      rw [Finset.mem_coe, _root_.SimpleGraph.mem_neighborFinset] at hu hu'
      have heq' : ({v, u} : Finset V) = {v, u'} := heq
      have : u ∈ ({v, u'} : Finset V) := by rw [← heq']; simp
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd h.symm hu.1
      · exact Finset.mem_singleton.1 h
  have hmax : SG.maxDegree ≤ D := _root_.SimpleGraph.maxDegree_le_of_forall_degree_le SG D hdeg
  obtain ⟨C, hC⟩ := MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.vizing SG
  let col : Sym2 V → Fin (D + 1) := fun z =>
    if h : z ∈ SG.edgeSet then Fin.castLE (by omega) (C ⟨z, h⟩) else 0
  have hpair : ∀ e ∈ G, ∃ x y, x ≠ y ∧ e = {x, y} := fun e he => Finset.card_eq_two.1 (hG e he)
  let c : Finset V → Fin (D + 1) := fun e =>
    if h : ∃ x y, x ≠ y ∧ e = {x, y} then col s(h.choose, h.choose_spec.choose) else 0
  refine ⟨c, ?_⟩
  -- the colour of an edge containing `w`, read from the other endpoint
  have hcol : ∀ e ∈ G, ∀ w ∈ e, ∃ x, w ≠ x ∧ e = {w, x} ∧ c e = col s(w, x) := by
    intro e he w hw
    have h := hpair e he
    obtain ⟨hne, heq⟩ := h.choose_spec.choose_spec
    set a := h.choose
    set b := h.choose_spec.choose
    have hc : c e = col s(a, b) := by simp only [c, dite_eq_left h]; rfl
    rw [heq] at hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨b, hne, heq, hc⟩
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact ⟨a, hne.symm, heq.trans (Finset.pair_comm _ _), hc.trans (by rw [Sym2.eq_swap])⟩
  intro e he f hf hef ⟨w, hw⟩
  rw [Finset.mem_inter] at hw
  obtain ⟨x, hwx, rfl, hx⟩ := hcol e he w hw.1
  obtain ⟨y, hwy, rfl, hy⟩ := hcol f hf w hw.2
  have hxy : x ≠ y := fun h => hef (by rw [h])
  have hadjx : SG.Adj w x := ⟨hwx, he⟩
  have hadjy : SG.Adj w y := ⟨hwy, hf⟩
  rw [hx, hy]
  simp only [col, dite_eq_left (SG.mem_edgeSet.2 hadjx), dite_eq_left (SG.mem_edgeSet.2 hadjy)]
  intro hcast
  exact hC hadjx hadjy hxy (Fin.castLE_injective _ hcast)

/-! ### Degrees in graphs -/

/-- Every element of the graph part has two vertices. -/
theorem card_of_mem_twoEdges {ι : Type*} {E : ι → Finset V} {s : Finset ι} :
    ∀ e ∈ twoEdges E s, e.card = 2 := fun _ he => card_eq_two_of_mem_twoEdges he

/-- **(C4).** In a linear hypergraph on $n$ vertices, if $w \in e$ and $|e| \ge 3$, then
$d_G(w) + |e| \le n$ for the graph part $G = H^{(2)}$: no neighbour of $w$ in $G$ lies in $e$. -/
theorem IsLinear.degree_twoEdges_add_card_le [Fintype V] {H : Finset (Finset V)}
    (hH : IsLinear H) {e : Finset V} (he : e ∈ H) {w : V} (hw : w ∈ e) (h3 : 3 ≤ e.card) :
    degree (twoEdges id H) w + e.card ≤ Fintype.card V := by
  classical
  rw [degree_eq_card_nbr card_of_mem_twoEdges]
  have hdisj : Disjoint (nbr (twoEdges id H) w) e := by
    rw [Finset.disjoint_left]
    intro u hu hue
    rw [mem_nbr, twoEdges_id, Finset.mem_filter] at hu
    have hne : ({u, w} : Finset V) ≠ e := by
      intro h
      rw [← h, hu.2] at h3
      omega
    have hsub : ({u, w} : Finset V) ⊆ ({u, w} : Finset V) ∩ e := by
      intro x hx
      refine Finset.mem_inter.2 ⟨hx, ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hue
      · rw [Finset.mem_singleton] at hx
        exact hx ▸ hw
    have := (Finset.card_le_card hsub).trans (hH _ hu.1 e he hne)
    rw [hu.2] at this
    omega
  calc (nbr (twoEdges id H) w).card + e.card = (nbr (twoEdges id H) w ∪ e).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-! ### The regularised multi-hypergraph has the same graph part -/

/-- $H_{\mathrm{reg}}^{(2)} = H^{(2)}$: the added singletons have one vertex. -/
theorem twoEdges_regEdge_regIndex [Fintype V] (H : Finset (Finset V)) :
    twoEdges regEdge (regIndex H) = twoEdges id H := by
  ext e
  simp only [mem_twoEdges, regIndex]
  constructor
  · rintro ⟨i, hi, h2, rfl⟩
    rcases i with f | p
    · exact ⟨f, Finset.inl_mem_disjSum.1 hi, h2, rfl⟩
    · simp at h2
  · rintro ⟨f, hf, h2, rfl⟩
    exact ⟨Sum.inl f, Finset.inl_mem_disjSum.2 hf, h2, rfl⟩

/-- $U$ is the same for $H_{\mathrm{reg}}$ and $H$. -/
theorem nearFullVerts_regEdge_regIndex [Fintype V] (H : Finset (Finset V)) (ε : ℝ) :
    nearFullVerts regEdge (regIndex H) ε = nearFullVerts id H ε := by
  simp only [nearFullVerts, twoEdges_regEdge_regIndex]

/-- $G'$ is the same for $H_{\mathrm{reg}}$ and $H$. -/
theorem nearFullGraph_regEdge_regIndex [Fintype V] (H : Finset (Finset V)) (ε : ℝ) :
    nearFullGraph regEdge (regIndex H) ε = nearFullGraph id H ε := by
  simp only [nearFullGraph, nearFullVerts_regEdge_regIndex, twoEdges_regEdge_regIndex]

/-- An absorber for $H$ is an absorber for $H_{\mathrm{reg}}$. -/
theorem isAbsorber_regEdge_regIndex_iff [Fintype V] {H 𝒱 R : Finset (Finset V)}
    {ρ γ ξ ε : ℝ} :
    IsAbsorber regEdge (regIndex H) 𝒱 R ρ γ ξ ε ↔ IsAbsorber id H 𝒱 R ρ γ ξ ε := by
  simp only [IsAbsorber, nearFullGraph_regEdge_regIndex]

/-! ### Monotonicity of absorbers -/

/-- Typicality with respect to $\mathcal V$ gives typicality with respect to every
$\mathcal V' \subseteq \mathcal V$. -/
theorem IsTypical.mono_family [Fintype V] {R G 𝒱 𝒱' : Finset (Finset V)} {ρ γ : ℝ}
    (h : IsTypical R G 𝒱 ρ γ) (h𝒱 : 𝒱' ⊆ 𝒱) : IsTypical R G 𝒱' ρ γ :=
  fun X hX v => h X (h𝒱 hX) v

/-- An absorber for $\mathcal V$ is an absorber for every $\mathcal V' \subseteq \mathcal V$. -/
theorem IsAbsorber.mono_family [Fintype V] {ι : Type*} {E : ι → Finset V} {s : Finset ι}
    {𝒱 𝒱' R : Finset (Finset V)} {ρ γ ξ ε : ℝ} (h : IsAbsorber E s 𝒱 R ρ γ ξ ε)
    (h𝒱 : 𝒱' ⊆ 𝒱) : IsAbsorber E s 𝒱' R ρ γ ξ ε :=
  ⟨h.1, h.2.1.mono_family h𝒱, h.2.2⟩

end MathlibExt.Combinatorics.LinearHypergraph
