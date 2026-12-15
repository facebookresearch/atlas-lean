/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Absorption.Basic

/-!
# Families of matchings indexed by colours

In the proof of Theorem 1.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698), the colour classes are grown into matchings $M_c$, one colour set at a time,
and the lemmas doing this index their matchings by `Fin k` or by a finite type. This file
moves such families to a set $I$ of colours and back, and counts degrees after removing the
matchings.

## Main definitions

* `pullFam I e N`: the family $c \mapsto N_{e(c)}$ on $c \in I$ (empty outside $I$), for an
  equivalence $e : I \simeq \iota'$.
* `PerfectCoverageOn`, `NearlyPerfectCoverageOn`: Definition 2.1 for the matchings $M_c$,
  $c \in I$.

## Main results

* `degree_sdiff_biUnion_add_card`: $d_{H \setminus \bigcup_{c \in I} M_c}(w) +
  |\{c \in I : w \in V(M_c)\}| = d_H(w)$ for edge-disjoint matchings $M_c \subseteq H$.
* `edgeColorable_of_colourMatchings`: matchings $M_c$, $c \in I$, together with a proper
  colouring of the remaining edges avoiding $I$, give a proper edge colouring of $H$ with $n$
  colours.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V] {κ : Type*} [DecidableEq κ] {ι : Type*}

/-! ### Degrees after removing matchings -/

-- **A matching at a vertex.** A matching has exactly one edge at each vertex it covers and
-- none at the others.
theorem IsMatchingFam.degree_eq {M : Finset (Finset V)} (hM : IsMatchingFam id M) (w : V) :
    degree M w = if w ∈ covered id M then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm (hM.degree_le_one w) ?_
    obtain ⟨e, he, hw⟩ := mem_covered.1 h
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hw⟩⟩
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hw => h ?_)
    exact mem_covered.2 ⟨e, he, hw⟩

omit [DecidableEq κ] in
-- **Degrees after removing edge-disjoint matchings.** If $M_c \subseteq H$, $c \in I$, are
-- pairwise edge-disjoint matchings, then
-- $d_{H \setminus \bigcup_{c \in I} M_c}(w) + |\{c \in I : w \in V(M_c)\}| = d_H(w)$.
theorem degree_sdiff_biUnion_add_card {H : Finset (Finset V)} (I : Finset κ)
    (M : κ → Finset (Finset V)) (hsub : ∀ c ∈ I, M c ⊆ H) (hm : ∀ c ∈ I, IsMatchingFam id (M c))
    (hd : ∀ c ∈ I, ∀ d ∈ I, c ≠ d → Disjoint (M c) (M d)) (w : V) :
    degree (H \ I.biUnion M) w + (I.filter fun c => w ∈ covered id (M c)).card = degree H w := by
  have hU : I.biUnion M ⊆ H := Finset.biUnion_subset.2 hsub
  have hsplit : degree H w = degree (H \ I.biUnion M) w + degree (I.biUnion M) w := by
    unfold degree
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint),
      ← Finset.filter_union, Finset.sdiff_union_of_subset hU]
  have hsum : degree (I.biUnion M) w = ∑ c ∈ I, degree (M c) w := by
    unfold degree
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    intro c hc d hd' hcd
    exact Finset.disjoint_filter_filter (hd c hc d hd' hcd)
  have hsum' : ∑ c ∈ I, degree (M c) w = (I.filter fun c => w ∈ covered id (M c)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun c hc => (hm c hc).degree_eq w
  omega

/-! ### Colouring from matchings -/

-- **Colouring from matchings and a colouring of the rest.** Let $H$ be a hypergraph on $n$
-- vertices, $I$ a set of colours and $M_c \subseteq H$, $c \in I$, matchings. If $\chi$ is a
-- proper colouring of $H \setminus \bigcup_{c \in I} M_c$ with colours outside $I$, then $H$ has
-- a proper edge colouring with $n$ colours: colour the edges of $M_c$ by $c$ and the rest by
-- $\chi$.
theorem edgeColorable_of_colourMatchings [Fintype V] (H : Finset (Finset V))
    (I : Finset (Fin (Fintype.card V))) (M : Fin (Fintype.card V) → Finset (Finset V))
    (hm : ∀ c ∈ I, IsMatchingFam id (M c)) (χ : Finset V → Fin (Fintype.card V))
    (hχ : IsProperEdgeColoring (H \ I.biUnion M) χ) (hχI : ∀ e ∈ H \ I.biUnion M, χ e ∉ I) :
    EdgeColorable H (Fintype.card V) := by
  classical
  let col : Finset V → Fin (Fintype.card V) := fun e =>
    if h : ∃ c ∈ I, e ∈ M c then h.choose else χ e
  have hin : ∀ e, (h : ∃ c ∈ I, e ∈ M c) → col e ∈ I ∧ e ∈ M (col e) := by
    intro e h
    simp only [col, dite_eq_left h]
    exact h.choose_spec
  have hout : ∀ e, ¬ (∃ c ∈ I, e ∈ M c) → col e = χ e := by
    intro e h
    simp only [col, h, ↓reduceDIte]
  have hrest : ∀ e ∈ H, ¬ (∃ c ∈ I, e ∈ M c) → e ∈ H \ I.biUnion M := by
    intro e he h
    refine Finset.mem_sdiff.2 ⟨he, fun h' => h ?_⟩
    obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 h'
    exact ⟨c, hc, hec⟩
  refine ⟨col, fun e he f hf hef hint => ?_⟩
  by_cases hE : ∃ c ∈ I, e ∈ M c <;> by_cases hF : ∃ c ∈ I, f ∈ M c
  · obtain ⟨hcI, hce⟩ := hin e hE
    obtain ⟨hdI, hdf⟩ := hin f hF
    intro hcol
    rw [hcol] at hce
    have := hm _ hdI (Finset.mem_coe.2 hce) (Finset.mem_coe.2 hdf) hef
    obtain ⟨w, hw⟩ := hint
    rw [Finset.mem_inter] at hw
    exact Finset.disjoint_left.1 this hw.1 hw.2
  · rw [hout f hF]
    intro h
    exact hχI f (hrest f hf hF) (h ▸ (hin e hE).1)
  · rw [hout e hE]
    intro h
    exact hχI e (hrest e he hE) (h.symm ▸ (hin f hF).1)
  · rw [hout e hE, hout f hF]
    exact hχ e (hrest e he hE) f (hrest f hf hF) hef hint

/-! ### Moving families between index types -/

-- **A family moved to a set of colours.** For an equivalence $e : I \simeq \iota'$ and a family
-- $(N_j)_{j \in \iota'}$, the family $c \mapsto N_{e(c)}$ for $c \in I$, and $\emptyset$ for
-- $c \notin I$.
def pullFam {ι' β : Type*} (I : Finset κ) (e : ↥I ≃ ι') (N : ι' → Finset β) (c : κ) :
    Finset β :=
  if h : c ∈ I then N (e ⟨c, h⟩) else ∅

theorem pullFam_of_mem {ι' β : Type*} {I : Finset κ} (e : ↥I ≃ ι') (N : ι' → Finset β) {c : κ}
    (h : c ∈ I) : pullFam I e N c = N (e ⟨c, h⟩) := by
  simp only [pullFam, dite_eq_left h]

/-- Moving a family to $I$ and back recovers it on $I$. -/
private theorem pullFam_symm {ι' β : Type*} {I : Finset κ} (e : ↥I ≃ ι') (M : κ → Finset β) {c : κ}
    (h : c ∈ I) : pullFam I e (fun j => M (e.symm j).1) c = M c := by
  rw [pullFam_of_mem e _ h, Equiv.symm_apply_apply]

-- **Perfect coverage on a set of colours.** Every $M_c$, $c \in I$, covers $U$.
def PerfectCoverageOn (E : ι → Finset V) (I : Finset κ) (M : κ → Finset ι) (U : Finset V) :
    Prop :=
  ∀ c ∈ I, U ⊆ covered E (M c)

-- **Nearly-perfect coverage on a set of colours, with defects in $S$.** Every $u \in U$ is
-- missed by at most one $M_c$, $c \in I$, and every $M_c$, $c \in I$, misses at most one vertex
-- of $U$, which lies in $S$.
def NearlyPerfectCoverageOn (E : ι → Finset V) (I : Finset κ) (M : κ → Finset ι)
    (U S : Finset V) : Prop :=
  (∀ u ∈ U, (I.filter fun c => u ∉ covered E (M c)).card ≤ 1) ∧
    ∀ c ∈ I, (U \ covered E (M c)).card ≤ 1 ∧ U \ covered E (M c) ⊆ S

omit [DecidableEq κ] in
theorem PerfectCoverageOn.nearlyPerfectCoverageOn {E : ι → Finset V} {I : Finset κ}
    {M : κ → Finset ι} {U : Finset V} (h : PerfectCoverageOn E I M U) (S : Finset V) :
    NearlyPerfectCoverageOn E I M U S := by
  refine ⟨fun u hu => ?_, fun c hc => ?_⟩
  · rw [Finset.card_le_one]
    intro a ha
    exact absurd (h a (Finset.mem_filter.1 ha).1 hu) (Finset.mem_filter.1 ha).2
  · rw [Finset.sdiff_eq_empty_iff_subset.2 (h c hc)]
    exact ⟨by simp, Finset.empty_subset _⟩

-- Perfect coverage moves along an equivalence.
theorem PerfectCoverage.pullFam {ι' : Type*} {E : ι → Finset V} {I : Finset κ} (e : ↥I ≃ ι')
    {N : ι' → Finset ι} {U : Finset V} (h : PerfectCoverage E N U) :
    PerfectCoverageOn E I (pullFam I e N) U := fun c hc => by
  rw [pullFam_of_mem e N hc]
  exact h _

-- Nearly-perfect coverage moves along an equivalence.
theorem NearlyPerfectCoverage.pullFam {ι' : Type*} [Fintype ι'] {E : ι → Finset V}
    {I : Finset κ} (e : ↥I ≃ ι') {N : ι' → Finset ι} {U S : Finset V}
    (h : NearlyPerfectCoverage E N U S) : NearlyPerfectCoverageOn E I (pullFam I e N) U S := by
  classical
  refine ⟨fun u hu => ?_, fun c hc => ?_⟩
  · refine le_trans ?_ (h.1 u hu)
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun x => e ⟨x.1, (Finset.mem_filter.1 x.2).1⟩)
      (fun x _ => ?_) (fun x _ y _ hxy => ?_)
    · have hx := (Finset.mem_filter.1 x.2).2
      rw [pullFam_of_mem e N (Finset.mem_filter.1 x.2).1] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    · have := congrArg Subtype.val (e.injective hxy)
      exact Subtype.ext this
  · rw [pullFam_of_mem e N hc]
    exact h.2 _

end MathlibExt.Combinatorics.LinearHypergraph
