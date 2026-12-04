/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MajorityDynamics.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# A minority can reach half the vertices in non-forbidden graphs

The proof uses a minimum cut among subsets of a prescribed size. The odd- and even-order
arguments use this cut to find an initial profile whose opinion 1 spreads by asynchronous
updates to at least half the vertices and then stabilizes.

Promoted from this repository's FormalizedPapers formalization of Auletta, Caragiannis,
Ferraioli, Galdi, and Persiano, *Minority Becomes Majority in Social Networks*
(arXiv:1402.4050v4, Theorem 2).
-/

open Finset
-- The copied proof uses classical finite-set operations in its private signatures.
attribute [local instance] Classical.propDecidable Classical.decEq

namespace SimpleGraph.MajorityDynamics

private noncomputable def neighborSum {V : Type*} (G : SimpleGraph V)
    (s : Finset V) (v : V) : ℤ := by
  classical
  exact ∑ w ∈ s, if G.Adj v w then 1 else 0

private abbrev CliqueOn {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsClique (s : Set V)

private theorem cliqueOn_univ_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    CliqueOn G univ ↔ G.IsClique (Set.univ : Set V) := by
  simp [CliqueOn, SimpleGraph.IsClique, Set.Pairwise]

private theorem cliqueOn_erase_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    CliqueOn G (univ.erase u) ↔ G.IsClique ({u}ᶜ : Set V) := by
  simp [CliqueOn, SimpleGraph.IsClique, Set.Pairwise]

private noncomputable def edge {V : Type*} (G : SimpleGraph V) (x y : V) : ℤ := by
  classical
  exact if G.Adj x y then 1 else 0

private noncomputable def bal {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x : V) : ℤ :=
  2 * neighborSum G s x - neighborSum G univ x

private def Protected {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) : Prop := ∀ x ∈ s, 0 ≤ bal G s x

private noncomputable def cut {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) : ℤ :=
  ∑ x ∈ s, neighborSum G sᶜ x

private def Minimum {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ t : Finset V, t.card = s.card → cut G s ≤ cut G t

private lemma edge_symm {V : Type*} (G : SimpleGraph V) (x y : V) : edge G x y = edge G y x := by
  classical
  simp only [edge, G.adj_comm]

@[simp] private lemma edge_self {V : Type*} (G : SimpleGraph V) (x : V) : edge G x x = 0 := by
  classical
  simp [edge]

private lemma edge_bounds {V : Type*} (G : SimpleGraph V) (x y : V) : 0 ≤ edge G x y ∧ edge G x y ≤ 1 := by
  classical
  unfold edge
  split_ifs <;> omega

private lemma edge_cases {V : Type*} (G : SimpleGraph V) (x y : V) : edge G x y = 0 ∨ edge G x y = 1 := by
  classical
  unfold edge
  split_ifs <;> simp

private lemma edge_eq_one {V : Type*} (G : SimpleGraph V) {x y : V} : edge G x y = 1 ↔ G.Adj x y := by
  classical
  simp [edge]

private lemma edge_eq_zero {V : Type*} (G : SimpleGraph V) {x y : V} : edge G x y = 0 ↔ ¬ G.Adj x y := by
  classical
  simp [edge]

private lemma count_eq {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G s x = ∑ y ∈ s, edge G x y := rfl

private lemma count_nonneg {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) : 0 ≤ neighborSum G s x := by
  exact sum_nonneg fun y _ => (edge_bounds G x y).1

private lemma count_le_card {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G s x ≤ s.card := by
  calc
    neighborSum G s x ≤ ∑ _y ∈ s, (1 : ℤ) :=
      sum_le_sum fun y _ => (edge_bounds G x y).2
    _ = s.card := by simp

private lemma count_mono {V : Type*} (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (x : V) :
    neighborSum G s x ≤ neighborSum G t x :=
  sum_le_sum_of_subset_of_nonneg h (fun y _ _ => (edge_bounds G x y).1)

private lemma count_insert {V : Type*} (G : SimpleGraph V) (s : Finset V) (x y : V) (h : y ∉ s) :
    neighborSum G (insert y s) x = neighborSum G s x + edge G x y := by
  rw [count_eq, sum_insert h, ← count_eq]
  omega

private lemma count_erase {V : Type*} (G : SimpleGraph V) (s : Finset V) (x y : V) (h : y ∈ s) :
    neighborSum G (s.erase y) x = neighborSum G s x - edge G x y := by
  have := sum_erase_add s (fun z => edge G x z) h
  change neighborSum G (s.erase y) x + edge G x y = neighborSum G s x at this
  omega

@[simp] private lemma count_insert_self {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G (insert x s) x = neighborSum G s x := by
  by_cases h : x ∈ s
  · rw [insert_eq_of_mem h]
  · rw [count_insert G s x x h, edge_self, add_zero]

@[simp] private lemma count_erase_self {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G (s.erase x) x = neighborSum G s x := by
  by_cases h : x ∈ s
  · rw [count_erase G s x x h, edge_self, sub_zero]
  · rw [erase_eq_of_notMem h]

private lemma count_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G sᶜ x = neighborSum G univ x - neighborSum G s x := by
  have := sum_add_sum_compl s (fun y => edge G x y)
  change neighborSum G s x + neighborSum G sᶜ x = neighborSum G univ x at this
  omega

private lemma count_le_card_sub_one {V : Type*} (G : SimpleGraph V) {s : Finset V} {x : V} (h : x ∈ s) :
    neighborSum G s x ≤ (s.card : ℤ) - 1 := by
  have := count_le_card G (s.erase x) x
  rw [count_erase_self, card_erase_of_mem h] at this
  have := card_pos.mpr ⟨x, h⟩
  omega

private lemma degree_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    0 ≤ neighborSum G univ x ∧ neighborSum G univ x ≤ (Fintype.card V : ℤ) - 1 := by
  constructor
  · exact count_nonneg G _ _
  · simpa using count_le_card_sub_one G (mem_univ x)

private lemma bal_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Finset V) (x : V) : bal G sᶜ x = -bal G s x := by
  unfold bal
  rw [count_compl]
  omega

private lemma bal_insert {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x y : V) (h : y ∉ s) :
    bal G (insert y s) x = bal G s x + 2 * edge G x y := by
  unfold bal
  rw [count_insert G s x y h]
  ring

private lemma bal_erase {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x y : V) (h : y ∈ s) :
    bal G (s.erase y) x = bal G s x - 2 * edge G x y := by
  unfold bal
  rw [count_erase G s x y h]
  ring

@[simp] private lemma bal_insert_self {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x : V) :
    bal G (insert x s) x = bal G s x := by simp [bal]

@[simp] private lemma bal_erase_self {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x : V) :
    bal G (s.erase x) x = bal G s x := by simp [bal]

private lemma bal_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (x : V) :
    bal G s x ≤ bal G t x := by
  have := count_mono G h x
  unfold bal
  omega

private lemma count_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (x : V) :
    neighborSum G s x = ((s.filter (G.Adj x)).card : ℤ) := by
  classical
  rw [neighborSum]
  trans ∑ w ∈ s, if G.Adj x w then (1 : ℤ) else 0
  · apply sum_congr rfl
    intro w _
    by_cases h : G.Adj x w <;> simp [h]
  · exact sum_boole (G.Adj x) s

private lemma count_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : neighborSum G univ x = G.degree x := by
  rw [count_filter, ← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

private abbrev ForbiddenBySum {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∀ v w, ¬ G.Adj v w) ∨
    (Fintype.card V % 2 = 1 ∧ G.IsClique Set.univ) ∨
    (Fintype.card V % 2 = 0 ∧ ∀ v, (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ v) ∨
    (Fintype.card V % 2 = 0 ∧ ∃ u, G.IsClique {u}ᶜ ∧ neighborSum G univ u ≤ 2) ∨
    (Fintype.card V % 2 = 0 ∧ ∃ u, (∀ v, v ≠ u → neighborSum G univ v = (Fintype.card V : ℤ) - 2) ∧
      ¬ G.IsClique {u}ᶜ ∧ neighborSum G univ u ≤ 4)

private lemma forbidden_iff_neighborSum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Forbidden G ↔ ForbiddenBySum G := by
  simpa only [ForbiddenBySum, count_degree] using (forbidden_iff G)

private lemma count_eq_card_iff {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G s x = s.card ↔ ∀ y ∈ s, G.Adj x y := by
  have hb : ∀ y ∈ s, edge G x y ≤ (1 : ℤ) := fun y _ => (edge_bounds G x y).2
  rw [count_eq]
  constructor
  · intro h y hy
    have he : (∑ z ∈ s, edge G x z) = ∑ _z ∈ s, (1 : ℤ) := by simpa using h
    exact (edge_eq_one G).mp ((sum_eq_sum_iff_of_le hb).mp he y hy)
  · intro h
    calc
      (∑ z ∈ s, edge G x z) = ∑ _z ∈ s, (1 : ℤ) :=
        sum_congr rfl fun z hz => (edge_eq_one G).mpr (h z hz)
      _ = s.card := by simp

private lemma clique_count {V : Type*} (G : SimpleGraph V) {s : Finset V} (h : CliqueOn G s) {x : V} (hx : x ∈ s) :
    neighborSum G s x = (s.card : ℤ) - 1 := by
  have he := (count_eq_card_iff G (s.erase x) x).mpr
    (fun y hy => h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)
  rw [count_erase_self, card_erase_of_mem hx] at he
  have := card_pos.mpr ⟨x, hx⟩
  omega

private lemma card_bound {V : Type*} [Fintype V] (s : Finset V) : s.card ≤ Fintype.card V := by
  simpa using card_le_card (subset_univ s)

private lemma card_compl_add {V : Type*} [Fintype V] (s : Finset V) : sᶜ.card + s.card = Fintype.card V := by
  simp [card_compl, card_bound s, Nat.sub_add_cancel]

private lemma protected_insert {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} {x : V}
    (hp : Protected G s) (hx : 0 ≤ bal G s x) : Protected G (insert x s) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · simpa using hx
  · exact le_trans (hp y hy) (bal_mono G (subset_insert x s) y)

private lemma update_insert {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} {x : V}
    (hx : x ∉ s) (hb : 0 < bal G s x) : Update G s (insert x s) := by
  apply (update_iff G _ _).mpr
  refine Or.inl ⟨x, hx, ?_, rfl⟩
  unfold bal at hb
  rw [count_filter, count_degree] at hb
  omega

private lemma stabilize {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (hp : Protected G s) :
    ∃ t, s ⊆ t ∧ Relation.ReflTransGen (Update G) s t ∧ Stable G t := by
  classical
  let candidates := univ.filter (fun t : Finset V =>
    s ⊆ t ∧ Relation.ReflTransGen (Update G) s t ∧ Protected G t)
  have hc : s ∈ candidates := by
    simp only [candidates, mem_filter, mem_univ, true_and]
    exact ⟨Subset.rfl, Relation.ReflTransGen.refl, hp⟩
  obtain ⟨t, ht, hm⟩ := exists_max_image candidates (fun t => t.card) ⟨s, hc⟩
  have ht' := (mem_filter.mp ht).2
  refine ⟨t, ht'.1, ht'.2.1, (stable_iff G t).mpr ⟨?_, ?_⟩⟩
  · intro x hx
    have := ht'.2.2 x hx
    unfold bal at this
    rw [count_filter, count_degree] at this
    omega
  · intro x hx
    by_contra hb
    have hb' : 0 < bal G t x := by
      unfold bal
      rw [count_filter, count_degree]
      omega
    have hi : insert x t ∈ candidates := by
      simp only [candidates, mem_filter, mem_univ, true_and]
      exact ⟨ht'.1.trans (subset_insert x t),
        ht'.2.1.tail (update_insert G hx hb'), protected_insert G ht'.2.2 (le_of_lt hb')⟩
    have hmax := hm _ hi
    rw [card_insert_of_notMem hx] at hmax
    omega

private lemma mbm_of_reach {V : Type*} [Fintype V] (G : SimpleGraph V) {s t : Finset V}
    (hs : 2 * (s.card : ℤ) < Fintype.card V)
    (hr : Relation.ReflTransGen (Update G) s t)
    (hp : Protected G t) (ht : (Fintype.card V : ℤ) ≤ 2 * t.card) : MinorityBecomesMajority G := by
  obtain ⟨u, htu, hu, hst⟩ := stabilize G t hp
  refine (minorityBecomesMajority_iff G).mpr ⟨s, u, by omega, hr.trans hu, hst, ?_⟩
  have := card_le_card htu
  omega

private lemma one_gain {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V}
    (hs : (Fintype.card V : ℤ) ≤ 2 * s.card) (hs' : 2 * (s.card : ℤ) ≤ (Fintype.card V : ℤ) + 1)
    (hp : Protected G s) {x : V} (hx : x ∈ s) (hb : 0 < bal G s x) :
    MinorityBecomesMajority G := by
  have hc := card_pos.mpr ⟨x, hx⟩
  apply mbm_of_reach G (s := s.erase x) (t := s) _ _ hp hs
  · rw [card_erase_of_mem hx]
    omega
  · have hu := update_insert G (notMem_erase x s)
      (show 0 < bal G (s.erase x) x by simpa using hb)
    rw [insert_erase hx] at hu
    exact Relation.ReflTransGen.single hu

private lemma two_gain {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V}
    (hs : (Fintype.card V : ℤ) ≤ 2 * s.card) (hs' : 2 * (s.card : ℤ) < (Fintype.card V : ℤ) + 4)
    (hp : Protected G s) {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hb : 0 < bal G s x - 2 * edge G x y) (hb' : 0 < bal G s y) :
    MinorityBecomesMajority G := by
  have hx' : x ∈ s.erase y := mem_erase.mpr ⟨hxy, hx⟩
  have hc := card_pos.mpr ⟨x, hx'⟩
  have hc' := card_pos.mpr ⟨y, hy⟩
  have h1 := update_insert G (notMem_erase x (s.erase y))
    (show 0 < bal G ((s.erase y).erase x) x by
      rw [bal_erase_self, bal_erase G s x y hy]; exact hb)
  rw [insert_erase hx'] at h1
  have h2 := update_insert G (notMem_erase y s)
    (show 0 < bal G (s.erase y) y by simpa using hb')
  rw [insert_erase hy] at h2
  apply mbm_of_reach G (s := (s.erase y).erase x) _
    ((Relation.ReflTransGen.single h1).tail h2) hp hs
  have hcard₁ := card_erase_of_mem hx'
  have hcard₂ := card_erase_of_mem hy
  have hcard₃ : 2 * ((s.erase y).erase x).card + 4 = 2 * s.card := by omega
  omega

private lemma sum_count_symm {V : Type*} (G : SimpleGraph V) (s t : Finset V) :
    (∑ x ∈ s, neighborSum G t x) = ∑ y ∈ t, neighborSum G s y := by
  simp only [count_eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => edge_symm G y x

private lemma cut_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) : cut G sᶜ = cut G s := by
  unfold cut
  rw [compl_compl, sum_count_symm]

private lemma cut_formula {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    cut G s = (∑ x ∈ s, neighborSum G univ x) - ∑ x ∈ s, neighborSum G s x := by
  unfold cut
  simp only [count_compl, sum_sub_distrib]

private lemma cut_insert {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x : V) (hx : x ∉ s) :
    cut G (insert x s) = cut G s - bal G s x := by
  rw [cut_formula, cut_formula, sum_insert hx, sum_insert hx]
  simp only [count_insert G s _ x hx, sum_add_distrib, edge_self, add_zero]
  have he : (∑ y ∈ s, edge G y x) = neighborSum G s x := by
    exact sum_congr rfl fun y _ => edge_symm G y x
  rw [he]
  unfold bal
  ring

private lemma cut_erase {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x : V) (hx : x ∈ s) :
    cut G (s.erase x) = cut G s + bal G s x := by
  have hi := cut_insert G (s.erase x) x (notMem_erase x s)
  rw [insert_erase hx, bal_erase_self] at hi
  omega

private lemma cut_swap {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) (x y : V) (hx : x ∈ s) (hy : y ∉ s) :
    cut G (insert y (s.erase x)) =
      cut G s + bal G s x - bal G s y + 2 * edge G x y := by
  have hy' : y ∉ s.erase x := fun h => hy (mem_of_mem_erase h)
  rw [cut_insert G _ _ hy', cut_erase G s x hx, bal_erase G s y x hx, edge_symm G y x]
  ring

private lemma card_swap {V : Type*} (s : Finset V) (x y : V) (hx : x ∈ s) (hy : y ∉ s) :
    (insert y (s.erase x)).card = s.card := by
  rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)), card_erase_of_mem hx]
  have := card_pos.mpr ⟨x, hx⟩
  omega

private lemma min_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, s.card = k ∧ Minimum G s := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hk)
  let bs := univ.filter (fun t : Finset V => t.card = k)
  have hbs : s ∈ bs := by simp [bs, hs]
  obtain ⟨t, ht, hm⟩ := exists_min_image bs (cut G) ⟨s, hbs⟩
  have htc := (mem_filter.mp ht).2
  refine ⟨t, htc, fun u hu => hm u ?_⟩
  simp [bs, hu, htc]

private lemma min_compl {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hm : Minimum G s) :
    Minimum G sᶜ := by
  intro t ht
  have hc : tᶜ.card = s.card := by
    have := card_compl_add s
    have := card_compl_add t
    omega
  have := hm tᶜ hc
  rwa [cut_compl, ← cut_compl G s] at this

private lemma min_pair {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hm : Minimum G s) {x y : V}
    (hx : x ∈ s) (hy : y ∉ s) :
    0 ≤ bal G s x - bal G s y + 2 * edge G x y := by
  have := hm (insert y (s.erase x)) (card_swap s x y hx hy)
  rw [cut_swap G s x y hx hy] at this
  omega

private lemma min_swap {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hm : Minimum G s) {x y : V}
    (hx : x ∈ s) (hy : y ∉ s)
    (he : bal G s x - bal G s y + 2 * edge G x y = 0) :
    Minimum G (insert y (s.erase x)) := by
  have hc := card_swap s x y hx hy
  have hw := cut_swap G s x y hx hy
  intro t ht
  have := hm t (ht.trans hc)
  omega

private lemma min_odd_protected {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hm : Minimum G s)
    (hc : 2 * (s.card : ℤ) = (Fintype.card V : ℤ) + 1) : Protected G s := by
  intro x hx
  have hp := card_pos.mpr ⟨x, hx⟩
  have hco := card_compl_add (s.erase x)
  have he : (s.erase x)ᶜ.card = s.card := by
    rw [card_erase_of_mem hx] at hco
    omega
  have h := hm (s.erase x)ᶜ he
  rw [cut_compl, cut_erase G s x hx] at h
  omega

private lemma same_side_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Finset V) (x y w : V) (hx : x ∈ s) (hy : y ∉ s) :
    bal G (insert y (s.erase x)) w = bal G s w + 2 * edge G w y - 2 * edge G w x := by
  rw [bal_insert G _ _ _ (fun h => hy (mem_of_mem_erase h)), bal_erase G s w x hx]
  ring

private lemma not_clique {V : Type*} (G : SimpleGraph V) (s : Finset V) (h : ¬ CliqueOn G s) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  change ¬ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) at h
  push Not at h
  exact h

private lemma degree_high_unique {V : Type*} [Fintype V] (G : SimpleGraph V) {x y z : V}
    (hd : (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ x)
    (hxy : x ≠ y) (hxz : x ≠ z) (hy : ¬ G.Adj x y) (hz : ¬ G.Adj x z) : y = z := by
  by_contra hyz
  let t := ((univ : Finset V).erase x).erase y
  have hy' : y ∈ (univ : Finset V).erase x := by simp [hxy.symm]
  have hz' : z ∈ t := by simp [t, hxz.symm, Ne.symm hyz]
  have h1 := count_erase G ((univ : Finset V).erase x) x y hy'
  have h2 := count_erase G t x z hz'
  have ht : neighborSum G t x = neighborSum G univ x := by
    dsimp [t]
    rw [h1, count_erase_self, (edge_eq_zero G).mpr hy, sub_zero]
  have hcard := count_le_card G (t.erase z) x
  rw [h2, ht, (edge_eq_zero G).mpr hz, sub_zero] at hcard
  have hc1 := card_erase_of_mem (mem_univ x)
  have hc2 := card_erase_of_mem hy'
  have hc3 := card_erase_of_mem hz'
  have hxlt := (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < Fintype.card V)
  have := card_pos.mpr ⟨z, hz'⟩
  simp only [card_univ] at hc1
  change t.card = _ at hc2
  omega

private lemma degree_full {V : Type*} [Fintype V] (G : SimpleGraph V) {x : V}
    (hd : neighborSum G univ x = (Fintype.card V : ℤ) - 1) :
    ∀ y, y ≠ x → G.Adj x y := by
  have hxlt := (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < Fintype.card V)
  have he : neighborSum G (univ.erase x) x = ((univ.erase x).card : ℤ) := by
    rw [count_erase_self, hd, card_erase_of_mem (mem_univ x)]
    simp only [card_univ]
    omega
  intro y hy
  exact (count_eq_card_iff G _ _).mp he y (by simp [hy])

private lemma edge_le_count {V : Type*} (G : SimpleGraph V) {s : Finset V} {x y : V} (hy : y ∈ s) :
    edge G x y ≤ neighborSum G s x := by
  have h := count_mono G (singleton_subset_iff.mpr hy) x
  simpa [count_eq] using h

private lemma count_pos_iff {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    0 < neighborSum G s x ↔ ∃ y ∈ s, G.Adj x y := by
  classical
  rw [count_filter]
  constructor
  · intro h
    have hc : 0 < (s.filter (G.Adj x)).card := by omega
    obtain ⟨y, hy⟩ := card_pos.mp hc
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
  · rintro ⟨y, hy, hxy⟩
    have hc := card_pos.mpr (show (s.filter (G.Adj x)).Nonempty from
      ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩)
    omega

private lemma nonforbidden_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) : ∃ x y, G.Adj x y := by
  classical
  by_contra h
  push Not at h
  exact hf (Or.inl h)

private lemma zero_cross {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hz : ∀ x, bal G s x = 0)
    (he : ∃ x y, G.Adj x y) : ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  obtain ⟨a, b, hab⟩ := he
  have hb := edge_le_count G (s := univ) (x := a) (mem_univ b)
  rw [(edge_eq_one G).mpr hab] at hb
  have ha := hz a
  have hc : 0 < neighborSum G s a := by unfold bal at ha; omega
  by_cases has : a ∈ s
  · have hc' : 0 < neighborSum G sᶜ a := by
      rw [count_compl]
      unfold bal at ha
      omega
    obtain ⟨y, hy, hay⟩ := (count_pos_iff G sᶜ a).mp hc'
    exact ⟨a, has, y, mem_compl.mp hy, hay⟩
  · obtain ⟨x, hx, hax⟩ := (count_pos_iff G s a).mp hc
    exact ⟨x, hx, a, has, hax.symm⟩

private lemma odd_case {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 1) : MinorityBecomesMajority G := by
  obtain ⟨s, hs, hm⟩ := min_exists G ((Fintype.card V + 1) / 2) (by omega)
  have hc : 2 * (s.card : ℤ) = (Fintype.card V : ℤ) + 1 := by omega
  have hp := min_odd_protected G hm hc
  by_cases hpos : ∃ x ∈ s, 0 < bal G s x
  · obtain ⟨x, hx, hb⟩ := hpos
    exact one_gain G (by omega) (by omega) hp hx hb
  have hz : ∀ x ∈ s, bal G s x = 0 := by
    intro x hx
    have := hp x hx
    have : ¬ 0 < bal G s x := fun h => hpos ⟨x, hx, h⟩
    omega
  by_cases hneg : ∃ z ∉ s, 0 < bal G s z
  · obtain ⟨z, hzs, hzb⟩ := hneg
    have hadj : ∀ x ∈ s, G.Adj z x := by
      intro x hx
      have h := min_pair G hm hx hzs
      rw [hz x hx] at h
      rcases edge_cases G x z with h0 | h1
      · omega
      · exact ((edge_eq_one G).mp h1).symm
    have hcount := (count_eq_card_iff G s z).mpr hadj
    have hzcomp := count_le_card_sub_one G (mem_compl.mpr hzs)
    rw [count_compl] at hzcomp
    have hcc := card_compl_add s
    obtain ⟨x, hx⟩ : s.Nonempty := card_pos.mp (by omega)
    have hzle := min_pair G hm hx hzs
    have heb := (edge_bounds G x z).2
    rw [hz x hx] at hzle
    have hzb2 : bal G s z = 2 := by unfold bal at *; omega
    by_cases hcl : CliqueOn G s
    · have hfull : CliqueOn G univ := by
        have hsdeg : ∀ x ∈ s, neighborSum G univ x = (Fintype.card V : ℤ) - 1 := by
          intro x hx
          have h1 := clique_count G hcl hx
          have h2 := hz x hx
          unfold bal at h2
          omega
        have htdeg : ∀ y ∉ s, neighborSum G univ y = (Fintype.card V : ℤ) - 1 := by
          intro y hy
          have hycount : neighborSum G s y = s.card :=
            (count_eq_card_iff G s y).mpr (fun x hx =>
              (degree_full G (hsdeg x hx) y (fun h => hy (h ▸ hx))).symm)
          have h1 := min_pair G hm hx hy
          rw [hz x hx] at h1
          have h2 := (edge_bounds G x y).2
          have h3 := (degree_bounds G y).2
          unfold bal at h1
          omega
        intro a _ b _ hab
        by_cases ha : a ∈ s
        · exact degree_full G (hsdeg a ha) b hab.symm
        · exact degree_full G (htdeg a ha) b hab.symm
      exact False.elim (hf (Or.inr (Or.inl ⟨hn, (cliqueOn_univ_iff G).1 hfull⟩)))
    · obtain ⟨u, hu, w, hw, huw, hnuw⟩ := not_clique G s hcl
      let t := insert z (s.erase u)
      have htc : t.card = s.card := card_swap s u z hu hzs
      have htp : Protected G t := by
        intro a ha
        rcases mem_insert.mp ha with haz | ha
        · subst a
          change 0 ≤ bal G (insert z (s.erase u)) z
          rw [same_side_swap G s u z z hu hzs, edge_self,
            (edge_eq_one G).mpr (hadj u hu), hzb2]
          omega
        · have has := (mem_erase.mp ha).2
          have hba := same_side_swap G s u z a hu hzs
          have he := (edge_bounds G a u).2
          have haz := (edge_eq_one G).mpr (hadj a has).symm
          change 0 ≤ bal G (insert z (s.erase u)) a
          rw [hba, hz a has, haz]
          omega
      have hwt : w ∈ t := mem_insert_of_mem (mem_erase.mpr ⟨huw.symm, hw⟩)
      have hwb : 0 < bal G t w := by
        change 0 < bal G (insert z (s.erase u)) w
        rw [same_side_swap G s u z w hu hzs, hz w hw,
          (edge_eq_one G).mpr (hadj w hw).symm,
          (edge_eq_zero G).mpr (fun h => hnuw h.symm)]
        omega
      exact one_gain G (by omega) (by omega) htp hwt hwb
  · have hcp : Protected G sᶜ := by
      intro y hy
      have hy' := mem_compl.mp hy
      have h : ¬ 0 < bal G s y := fun hb => hneg ⟨y, hy', hb⟩
      rw [bal_compl]
      omega
    have hcc := card_compl_add s
    have hsn : s.Nonempty := card_pos.mp (by omega)
    by_cases htpos : ∃ y ∈ sᶜ, 0 < bal G sᶜ y
    · obtain ⟨y, hy, hb⟩ := htpos
      obtain ⟨u, hu⟩ := hsn
      have hu' : u ∉ sᶜ := by simpa using hu
      have htc : (insert u sᶜ).card = sᶜ.card + 1 := card_insert_of_notMem hu'
      have hbu : bal G sᶜ u = 0 := by rw [bal_compl, hz u hu]; omega
      have htp := protected_insert G hcp (show 0 ≤ bal G sᶜ u by omega)
      have hby := bal_mono G (subset_insert u sᶜ) y
      exact one_gain G (by omega) (by omega) htp (mem_insert_of_mem hy) (by omega)
    · have hall : ∀ x, bal G s x = 0 := by
        intro x
        by_cases hx : x ∈ s
        · exact hz x hx
        · have hx' := mem_compl.mpr hx
          have h1 := hcp x hx'
          have h2 : ¬ 0 < bal G sᶜ x := fun h => htpos ⟨x, hx', h⟩
          rw [bal_compl] at h1 h2
          omega
      obtain ⟨u, hu, y, hy, huy⟩ := zero_cross G hall (nonforbidden_edge G hf)
      have hu' : u ∉ sᶜ := by simpa using hu
      have htc : (insert u sᶜ).card = sᶜ.card + 1 := card_insert_of_notMem hu'
      have hbu : bal G sᶜ u = 0 := by rw [bal_compl, hall]; omega
      have htp := protected_insert G hcp (show 0 ≤ bal G sᶜ u by omega)
      have hby : 0 < bal G (insert u sᶜ) y := by
        rw [bal_insert G _ _ _ hu', bal_compl, hall,
          (edge_eq_one G).mpr huy.symm]
        omega
      exact one_gain G (by omega) (by omega) htp (mem_insert_of_mem (mem_compl.mpr hy)) hby

private lemma high_protected {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} {x : V}
    (hs : (Fintype.card V : ℤ) + 2 ≤ 2 * s.card)
    (hd : (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ x) : 0 ≤ bal G s x := by
  have h := count_le_card G sᶜ x
  rw [count_compl] at h
  have := card_compl_add s
  unfold bal
  omega

private lemma choose_many_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (a : Finset V) (u : V) (k : ℕ)
    (hk : k ≤ a.card) (hdeg : neighborSum G univ u < 2 * (k : ℤ))
    (ha : neighborSum G univ u < 2 * neighborSum G a u) :
    ∃ s ⊆ a, s.card = k ∧ 0 < bal G s u := by
  classical
  let b := a.filter (G.Adj u)
  let r := min k b.card
  obtain ⟨c, hcb, hc⟩ := exists_subset_card_eq (s := b) (n := r) (min_le_right _ _)
  have hca : c ⊆ a := hcb.trans (filter_subset _ _)
  obtain ⟨s, hcs, hsa, hs⟩ := exists_subsuperset_card_eq hca
    (show c.card ≤ k by rw [hc]; exact min_le_left _ _) hk
  have hcc : neighborSum G c u = c.card :=
    (count_eq_card_iff G c u).mpr (fun x hx => (mem_filter.mp (hcb hx)).2)
  have hsc := count_mono G hcs u
  have hbc : neighborSum G a u = b.card := count_filter G a u
  have hr : neighborSum G univ u < 2 * (r : ℤ) := by
    dsimp [r]
    rcases le_total k b.card with h | h
    · rw [min_eq_left h]; exact hdeg
    · rw [min_eq_right h]; omega
  exact ⟨s, hsa, hs, by unfold bal; omega⟩

private lemma extremal_campaign {V : Type*} [Fintype V] (G : SimpleGraph V) {u x : V} (hux : u ≠ x)
    (hd : ∀ v, v ≠ u → (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ v)
    (s : Finset V) (hs : 2 * (s.card : ℤ) = (Fintype.card V : ℤ) - 2)
    (hu : u ∉ s) (hx : x ∉ s) (hbu : 0 < bal G s u)
    (hbx : 0 < bal G (insert u s) x) : MinorityBecomesMajority G := by
  have hc1 : (insert u s).card = s.card + 1 := card_insert_of_notMem hu
  have hx' : x ∉ insert u s := by simp [hx, hux.symm]
  have hc2 : (insert x (insert u s)).card = s.card + 2 := by
    rw [card_insert_of_notMem hx', hc1]
  apply mbm_of_reach G (s := s) (t := insert x (insert u s)) (by omega)
    ((Relation.ReflTransGen.single (update_insert G hu hbu)).tail
      (update_insert G hx' hbx)) _ (by omega)
  intro v hv
  by_cases hvu : v = u
  · subst v
    have hmono := bal_mono G (subset_insert x (insert u s)) u
    rw [bal_insert_self] at hmono
    omega
  · exact high_protected G (by omega) (hd v hvu)

private lemma extremal_case {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0)
    (u : V) (hd : ∀ v, v ≠ u → (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ v) :
    MinorityBecomesMajority G := by
  classical
  have hu : neighborSum G univ u < (Fintype.card V : ℤ) - 2 := by
    by_contra h
    apply hf
    refine Or.inr (Or.inr (Or.inl ⟨hn, fun v => ?_⟩))
    by_cases h' : v = u
    · subst v; omega
    · exact hd v h'
  have hub := degree_bounds G u
  have hnoncl_adj : ∀ x y, x ≠ u → y ≠ u → x ≠ y → ¬ G.Adj x y →
      G.Adj u x ∧ G.Adj u y := by
    intro x y hxu hyu hxy hxy'
    constructor
    · by_contra h
      have he := degree_high_unique G (hd x hxu) hxy hxu hxy'
        (fun h' => h h'.symm)
      exact hyu he
    · by_contra h
      have he := degree_high_unique G (hd y hyu) hxy.symm hyu
        (fun h' => hxy' h'.symm) (fun h' => h h'.symm)
      exact hxu he
  by_cases hfull : ∃ x, x ≠ u ∧ neighborSum G univ x = (Fintype.card V : ℤ) - 1
  · obtain ⟨x, hxu, hdx⟩ := hfull
    have hux : G.Adj u x := (degree_full G hdx u hxu.symm).symm
    have hthree : 3 ≤ neighborSum G univ u := by
      by_contra h3
      by_cases hcl : CliqueOn G (univ.erase u)
      · exact hf (Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, u, (cliqueOn_erase_iff G u).1 hcl, by omega⟩))))
      · obtain ⟨a, ha, b, hb, hab, hna⟩ := not_clique G (univ.erase u) hcl
        have hau := (mem_erase.mp ha).1
        have hbu := (mem_erase.mp hb).1
        have hboth := hnoncl_adj a b hau hbu hab hna
        have hax : a ≠ x := by
          intro h; subst a
          exact hna (degree_full G hdx b hab.symm)
        have hbx : b ≠ x := by
          intro h; subst b
          exact hna (degree_full G hdx a hab).symm
        have heq : neighborSum G {x, a, b} u = 3 := by
          rw [count_eq]
          simp [hab, Ne.symm hax, Ne.symm hbx,
            (edge_eq_one G).mpr hux, (edge_eq_one G).mpr hboth.1,
            (edge_eq_one G).mpr hboth.2]
        have hm := count_mono G (subset_univ {x, a, b}) u
        omega
    let a := ((univ : Finset V).erase u).erase x
    have hx' : x ∈ (univ : Finset V).erase u := by simp [hxu]
    have hca : a.card = Fintype.card V - 2 := by
      dsimp [a]
      rw [card_erase_of_mem hx', card_erase_of_mem (mem_univ u)]
      simp
      omega
    have hna : neighborSum G a u = neighborSum G univ u - 1 := by
      dsimp [a]
      rw [count_erase G _ u x hx', count_erase_self, (edge_eq_one G).mpr hux]
    obtain ⟨s, hsa, hs, hbs⟩ := choose_many_neighbors G a u (Fintype.card V / 2 - 1)
      (by omega) (by omega) (by omega)
    have hus : u ∉ s := fun h => (mem_erase.mp (mem_erase.mp (hsa h)).2).1 rfl
    have hxs : x ∉ s := fun h => (mem_erase.mp (hsa h)).1 rfl
    have hss : 2 * (s.card : ℤ) = (Fintype.card V : ℤ) - 2 := by omega
    have hxns : x ∉ insert u s := by simp [hxs, hxu]
    have hnx : neighborSum G (insert u s) x = (insert u s).card :=
      (count_eq_card_iff G _ _).mpr (fun y hy => degree_full G hdx y
        (fun h => hxns (h ▸ hy)))
    have hsc := card_insert_of_notMem hus
    exact extremal_campaign G hxu.symm hd s hss hus hxs hbs
      (by unfold bal; omega)
  · have hde : ∀ v, v ≠ u → neighborSum G univ v = (Fintype.card V : ℤ) - 2 := by
      intro v hv
      have h1 := hd v hv
      have h2 := (degree_bounds G v).2
      have h3 : neighborSum G univ v ≠ (Fintype.card V : ℤ) - 1 := fun h => hfull ⟨v, hv, h⟩
      omega
    have hcl : ¬ CliqueOn G (univ.erase u) := by
      intro h
      have hcu : neighborSum G univ u = 0 := by
        have hno : ∀ v ∈ univ, ¬ G.Adj u v := by
          intro v _ huv
          have hvu : v ≠ u := huv.ne.symm
          have he := clique_count G h (x := v) (by simp [hvu])
          rw [count_erase G univ v u (mem_univ u),
            (edge_eq_one G).mpr huv.symm, hde v hvu] at he
          have huc := card_erase_of_mem (mem_univ u)
          simp only [card_univ] at huc
          have hnu := (Fintype.card_pos_iff.mpr ⟨u⟩ : 0 < Fintype.card V)
          omega
        have hnz : ¬ 0 < neighborSum G univ u := by
          intro hz
          obtain ⟨v, hv, huv⟩ := (count_pos_iff G univ u).mp hz
          exact hno v hv huv
        omega
      exact hf (Or.inr (Or.inr (Or.inr (Or.inl ⟨hn, u, (cliqueOn_erase_iff G u).1 h, by omega⟩))))
    have hfive : 5 ≤ neighborSum G univ u := by
      by_contra h
      exact hf (Or.inr (Or.inr (Or.inr (Or.inr ⟨hn, u, hde, fun h => hcl ((cliqueOn_erase_iff G u).2 h), by omega⟩))))
    obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := not_clique G (univ.erase u) hcl
    have hxu := (mem_erase.mp hx).1
    have hyu := (mem_erase.mp hy).1
    have hadj := hnoncl_adj x y hxu hyu hxy hnxy
    let a := (((univ : Finset V).erase u).erase x).erase y
    have hy' : y ∈ ((univ : Finset V).erase u).erase x := by
      simp [hyu, hxy.symm]
    have hca : a.card = Fintype.card V - 3 := by
      dsimp [a]
      rw [card_erase_of_mem hy', card_erase_of_mem hx, card_erase_of_mem (mem_univ u)]
      simp
      omega
    have hna : neighborSum G a u = neighborSum G univ u - 2 := by
      dsimp [a]
      rw [count_erase G _ u y hy', count_erase G _ u x hx, count_erase_self,
        (edge_eq_one G).mpr hadj.1, (edge_eq_one G).mpr hadj.2]
      omega
    obtain ⟨s, hsa, hs, hbs⟩ := choose_many_neighbors G a u (Fintype.card V / 2 - 1)
      (by omega) (by omega) (by omega)
    have hus : u ∉ s := fun h =>
      (mem_erase.mp (mem_erase.mp (mem_erase.mp (hsa h)).2).2).1 rfl
    have hxs : x ∉ s := fun h => (mem_erase.mp (mem_erase.mp (hsa h)).2).1 rfl
    have hys : y ∉ s := fun h => (mem_erase.mp (hsa h)).1 rfl
    have hss : 2 * (s.card : ℤ) = (Fintype.card V : ℤ) - 2 := by omega
    have hxns : x ∉ insert u s := by simp [hxs, hxu]
    have hyns : y ∉ insert u s := by simp [hys, hyu]
    have hnx : neighborSum G (insert u s) x = (insert u s).card := by
      apply (count_eq_card_iff G _ _).mpr
      intro z hz
      by_contra hnz
      have hxz : x ≠ z := fun h => hxns (h ▸ hz)
      have he := degree_high_unique G (hd x hxu) hxy hxz hnxy hnz
      exact hyns (he.symm ▸ hz)
    have hsc := card_insert_of_notMem hus
    exact extremal_campaign G hxu.symm hd s hss hus hxs hbs
      (by unfold bal; rw [hnx, hde x hxu]; omega)

private lemma half_compl {V : Type*} [Fintype V] {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) :
    2 * (sᶜ.card : ℤ) = Fintype.card V := by
  have := card_compl_add s
  omega

private lemma augmented_protected {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hm : Minimum G s)
    (hb : ∀ x ∈ s, -1 ≤ bal G s x) {z : V} (hz : z ∉ s)
    (hbz : 0 ≤ bal G s z) : Protected G (insert z s) := by
  intro x hx
  rcases mem_insert.mp hx with hxz | hx
  · subst x
    simpa using hbz
  · rw [bal_insert G s x z hz]
    have h1 := hb x hx
    have h2 := min_pair G hm hx hz
    have h3 := (edge_bounds G x z).1
    omega

private lemma m1 {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V)
    (hm : Minimum G s) (hb : ∀ x ∈ s, -1 ≤ bal G s x)
    {z u v : V} (hz : z ∉ s) (hbz : 0 ≤ bal G s z)
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (huz : G.Adj u z) (hvz : G.Adj v z) : MinorityBecomesMajority G := by
  have hcard := card_insert_of_notMem hz
  have hpu := bal_insert G s u z hz
  have hpv := bal_insert G s v z hz
  rw [(edge_eq_one G).mpr huz] at hpu
  rw [(edge_eq_one G).mpr hvz] at hpv
  have hbu := hb u hu
  have hbv := hb v hv
  apply two_gain G (s := insert z s) (by omega) (by omega)
    (augmented_protected G hm hb hz hbz) (mem_insert_of_mem hu)
    (mem_insert_of_mem hv) huv _ (by omega)
  rw [(edge_eq_zero G).mpr hnuv]
  omega

private lemma nonforbidden_low {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0) :
    ∃ u, neighborSum G univ u < (Fintype.card V : ℤ) - 2 := by
  classical
  by_contra h
  push Not at h
  exact hf (Or.inr (Or.inr (Or.inl ⟨hn, h⟩)))

private lemma m2 {V : Type*} [Fintype V] (G : SimpleGraph V) (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0)
    {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (hb : ∀ x ∈ s, -1 ≤ bal G s x) {u : V} (hu : u ∈ s)
    (hbu : 0 < bal G s u) : MinorityBecomesMajority G := by
  classical
  by_cases hp : Protected G s
  · exact one_gain G (by omega) (by omega) hp hu hbu
  have hneg : ∃ v ∈ s, bal G s v = -1 := by
    unfold Protected at hp
    push Not at hp
    obtain ⟨v, hv, hnv⟩ := hp
    have := hb v hv
    exact ⟨v, hv, by omega⟩
  obtain ⟨v, hv, hbv⟩ := hneg
  by_cases hzpos : ∃ z ∉ s, 0 < bal G s z
  · obtain ⟨z, hz, hbz⟩ := hzpos
    have hcard := card_insert_of_notMem hz
    have hbal := bal_insert G s u z hz
    have huz : u ≠ z := fun h => hz (h ▸ hu)
    apply two_gain G (s := insert z s) (by omega) (by omega)
      (augmented_protected G hm hb hz (le_of_lt hbz))
      (mem_insert_of_mem hu) (mem_insert_self z s) huz (by omega)
    simpa using hbz
  have hcomp : Protected G sᶜ := by
    intro x hx
    have hx' := mem_compl.mp hx
    have h : ¬ 0 < bal G s x := fun h => hzpos ⟨x, hx', h⟩
    rw [bal_compl]
    omega
  have hcc := half_compl hc
  by_cases hcp : ∃ z ∈ sᶜ, 0 < bal G sᶜ z
  · obtain ⟨z, hz, hbz⟩ := hcp
    exact one_gain G (by omega) (by omega) hcomp hz hbz
  have hzero : ∀ z ∉ s, bal G s z = 0 := by
    intro z hz
    have h1 := hcomp z (mem_compl.mpr hz)
    have h2 : ¬ 0 < bal G sᶜ z := fun h => hcp ⟨z, mem_compl.mpr hz, h⟩
    rw [bal_compl] at h1 h2
    omega
  have hva : ∀ z ∉ s, G.Adj v z := by
    intro z hz
    have h := min_pair G hm hv hz
    rw [hbv, hzero z hz] at h
    rcases edge_cases G v z with he | he
    · omega
    · exact (edge_eq_one G).mp he
  by_cases hcl : CliqueOn G sᶜ
  · have hde : ∀ z ∉ s, neighborSum G univ z = (Fintype.card V : ℤ) - 2 := by
      intro z hz
      have h1 := clique_count G hcl (mem_compl.mpr hz)
      rw [count_compl] at h1
      have h2 := hzero z hz
      unfold bal at h2
      omega
    by_cases hne : ∃ z ∉ s, G.Adj u z
    · obtain ⟨z, hz, huz⟩ := hne
      have huv : u ≠ v := by intro h; subst u; omega
      have hcard := card_insert_of_notMem hz
      have h1 := bal_insert G s u z hz
      have h2 := bal_insert G s v z hz
      rw [(edge_eq_one G).mpr huz] at h1
      rw [(edge_eq_one G).mpr (hva z hz)] at h2
      have he := (edge_bounds G u v).2
      exact two_gain G (s := insert z s) (by omega) (by omega)
        (augmented_protected G hm hb hz (by rw [hzero z hz]))
        (mem_insert_of_mem hu) (mem_insert_of_mem hv) huv (by omega) (by omega)
    · have hno : ∀ z ∉ s, ¬ G.Adj z u := by
        intro z hz hzu
        exact hne ⟨z, hz, hzu.symm⟩
      apply extremal_case G hf hn u
      intro x hxu
      by_cases hx : x ∈ s
      · have ha : ∀ z ∈ sᶜ, G.Adj x z := by
          intro z hz
          have hzs := mem_compl.mp hz
          have hzu : z ≠ u := fun h => hzs (h ▸ hu)
          have hzx : z ≠ x := fun h => hzs (h ▸ hx)
          by_contra hnzx
          have he := degree_high_unique G (le_of_eq (hde z hzs).symm) hzu hzx
            (hno z hzs) (fun h => hnzx h.symm)
          exact hxu he.symm
        have h1 := (count_eq_card_iff G sᶜ x).mpr ha
        rw [count_compl] at h1
        have h2 := hb x hx
        unfold bal at h2
        omega
      · exact le_of_eq (hde x hx).symm
  · obtain ⟨a, ha, b, hbb, hab, hnab⟩ := not_clique G sᶜ hcl
    have hv' : v ∉ sᶜ := by simpa using hv
    apply m1 G hcc (min_compl G hm) (fun x hx => le_trans (by omega) (hcomp x hx))
      hv' _ ha hbb hab hnab (hva a (mem_compl.mp ha)).symm
      (hva b (mem_compl.mp hbb)).symm
    rw [bal_compl, hbv]
    omega

private lemma two_nonneighbors {V : Type*} (G : SimpleGraph V) {s : Finset V} {z : V}
    (h : neighborSum G s z + 2 ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬ G.Adj z x ∧ ¬ G.Adj z y := by
  classical
  let t := s.filter (fun x => ¬ G.Adj z x)
  have hc := card_filter_add_card_filter_not (s := s) (p := G.Adj z)
  have hcount := count_filter G s z
  have ht : 2 ≤ t.card := by dsimp [t]; omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < t.card by omega)
  have her : 0 < (t.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := card_pos.mp her
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp (mem_of_mem_erase hy)
  exact ⟨x, hx'.1, y, hy'.1, (mem_erase.mp hy).1.symm, hx'.2, hy'.2⟩

private lemma m3 {V : Type*} [Fintype V] (G : SimpleGraph V) (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0)
    {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (hs : ∀ x ∈ s, bal G s x = 0)
    (ht : ∀ y ∉ s, 0 ≤ bal G s y ∧ bal G s y ≤ 1)
    {u : V} (hu : u ∉ s) (hbu : bal G s u = 1) : MinorityBecomesMajority G := by
  classical
  have hfull : ∀ y ∉ s, bal G s y = 1 → neighborSum G univ y = (Fintype.card V : ℤ) - 1 := by
    intro y hy hby
    have ha : ∀ x ∈ s, G.Adj y x := by
      intro x hx
      have h := min_pair G hm hx hy
      rw [hs x hx, hby] at h
      rcases edge_cases G x y with he | he
      · omega
      · exact ((edge_eq_one G).mp he).symm
    have h1 := (count_eq_card_iff G s y).mpr ha
    unfold bal at hby
    omega
  have hdu := hfull u hu hbu
  by_cases hcl : CliqueOn G s
  · have hd : ∀ x ∈ s, neighborSum G univ x = (Fintype.card V : ℤ) - 2 := by
      intro x hx
      have h1 := clique_count G hcl hx
      have h2 := hs x hx
      unfold bal at h2
      omega
    have hoddu : Odd (G.degree u) := by
      have h := count_degree G u
      have hnu := (Fintype.card_pos_iff.mpr ⟨u⟩ : 0 < Fintype.card V)
      rw [Nat.odd_iff]
      omega
    obtain ⟨v, hvu, hoddv⟩ := G.exists_ne_odd_degree_of_exists_odd_degree u hoddu
    have hv : v ∉ s := by
      intro hv
      have h1 := hd v hv
      have h2 := count_degree G v
      rw [Nat.odd_iff] at hoddv
      omega
    have hbv : bal G s v = 1 := by
      have h1 := ht v hv
      have h2 := count_degree G v
      rw [Nat.odd_iff] at hoddv
      unfold bal at *
      omega
    have hdv := hfull v hv hbv
    obtain ⟨z, hdz⟩ := nonforbidden_low G hf hn
    have hz : z ∉ s := by intro h; have := hd z h; omega
    have hbz : bal G s z = 0 := by
      have h1 := ht z hz
      by_contra h
      have h2 : bal G s z = 1 := by omega
      have := hfull z hz h2
      omega
    have hzune : z ≠ u := by intro h; subst z; omega
    have hzvne : z ≠ v := by intro h; subst z; omega
    have hcount : neighborSum G s z + 2 ≤ s.card := by unfold bal at hbz; omega
    obtain ⟨x, hx, y, hy, hxy, hzx, hzy⟩ := two_nonneighbors G hcount
    let a := (s.erase x).erase y
    have hy' : y ∈ s.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
    have hca : (a.card : ℤ) = (s.card : ℤ) - 2 := by
      have hp := card_pos.mpr ⟨y, hy'⟩
      have hp' := card_pos.mpr ⟨x, hx⟩
      dsimp [a]
      have hcard₁ := card_erase_of_mem hy'
      have hcard₂ := card_erase_of_mem hx
      omega
    have hau : u ∉ a := fun h => hu (mem_of_mem_erase (mem_of_mem_erase h))
    have haz : z ∉ a := fun h => hz (mem_of_mem_erase (mem_of_mem_erase h))
    have hav : v ∉ a := fun h => hv (mem_of_mem_erase (mem_of_mem_erase h))
    let b := insert u a
    have hcb : (b.card : ℤ) = (s.card : ℤ) - 1 := by
      dsimp [b]
      rw [card_insert_of_notMem hau]
      omega
    have hbzn : z ∉ b := by simp [b, haz, hzune]
    have hbvn : v ∉ b := by simp [b, hav, hvu]
    have hbzb : 0 < bal G b z := by
      dsimp [b, a]
      rw [bal_insert G _ z u hau, bal_erase G _ z y hy', bal_erase G s z x hx,
        (edge_eq_zero G).mpr hzx, (edge_eq_zero G).mpr hzy, hbz,
        (edge_eq_one G).mpr (degree_full G hdu z hzune).symm]
      omega
    have hc1 := card_insert_of_notMem hbzn
    have hcvn : v ∉ insert z b := by simp [hbvn, hzvne.symm]
    have hvc : neighborSum G (insert z b) v = (insert z b).card :=
      (count_eq_card_iff G _ _).mpr (fun w hw => degree_full G hdv w
        (fun h => hcvn (h ▸ hw)))
    have hvb : 0 < bal G (insert z b) v := by unfold bal; omega
    have hc2 := card_insert_of_notMem hcvn
    apply mbm_of_reach G (s := b) (t := insert v (insert z b)) (by omega)
      ((Relation.ReflTransGen.single (update_insert G hbzn hbzb)).tail
        (update_insert G hcvn hvb)) _ (by omega)
    intro w hw
    by_cases hwz : w = z
    · subst w
      have hmono := bal_mono G (subset_insert v (insert z b)) z
      rw [bal_insert_self] at hmono
      have hbzi : bal G (insert z b) z = bal G b z := bal_insert_self G b z
      omega
    · apply high_protected G (by omega)
      rcases mem_insert.mp hw with hwv | hw
      · subst w; omega
      rcases mem_insert.mp hw with hwz' | hw
      · exact False.elim (hwz hwz')
      rcases mem_insert.mp hw with hwu | hw
      · subst w; omega
      · have hws : w ∈ s := mem_of_mem_erase (mem_of_mem_erase hw)
        rw [hd w hws]
  · obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := not_clique G s hcl
    apply m1 G hc hm (fun x hx => by rw [hs x hx]; omega) hu (by omega)
      hx hy hxy hnxy
    · exact (degree_full G hdu x (fun h => hu (h ▸ hx))).symm
    · exact (degree_full G hdu y (fun h => hu (h ▸ hy))).symm

private lemma clique_subset {V : Type*} (G : SimpleGraph V) {s t : Finset V} (h : CliqueOn G t) (hst : s ⊆ t) :
    CliqueOn G s := fun _ hx _ hy hxy => h (hst hx) (hst hy) hxy

private lemma clique_insert {V : Type*} (G : SimpleGraph V) {s : Finset V} {u : V}
    (h : CliqueOn G s) (hu : ∀ x ∈ s, G.Adj u x) : CliqueOn G (insert u s) := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hxu | hx
  · subst x
    rcases mem_insert.mp hy with hyu | hy
    · exact False.elim (hxy hyu.symm)
    · exact hu y hy
  · rcases mem_insert.mp hy with hyu | hy
    · subst y; exact (hu x hx).symm
    · exact h hx hy hxy

private lemma clique_union_full {V : Type*} [Fintype V] (G : SimpleGraph V) {s d : Finset V} (h : CliqueOn G s)
    (hd : ∀ x ∈ d, neighborSum G univ x = (Fintype.card V : ℤ) - 1) : CliqueOn G (s ∪ d) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hy with hy | hy
    · exact h hx hy hxy
    · exact (degree_full G (hd y hy) x hxy).symm
  · exact degree_full G (hd x hx) y hxy.symm

private lemma cut_clique {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (h : CliqueOn G s) :
    cut G s = (∑ x ∈ s, neighborSum G univ x) - (s.card : ℤ) * ((s.card : ℤ) - 1) := by
  rw [cut_formula]
  have he : (∑ x ∈ s, neighborSum G s x) = (s.card : ℤ) * ((s.card : ℤ) - 1) := by
    calc
      (∑ x ∈ s, neighborSum G s x) = ∑ _x ∈ s, ((s.card : ℤ) - 1) :=
        sum_congr rfl fun x hx => clique_count G h hx
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  rw [he]

private lemma improve_clique {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (hn : (Fintype.card V : ℤ) = 2 * k)
    (c d : Finset V) (hcl : CliqueOn G c)
    (hcm : ∀ x ∈ c, neighborSum G univ x = (Fintype.card V : ℤ) - 2)
    (hdu : ∀ x ∈ d, neighborSum G univ x = (Fintype.card V : ℤ) - 1)
    (hc : (k : ℤ) + 1 ≤ c.card) (u : V)
    (hulo : neighborSum G univ u < (Fintype.card V : ℤ) - 2)
    (hlarge : (k : ℤ) - 1 ≤ neighborSum G c u + d.card) :
    ∃ t : Finset V, t.card = k ∧ cut G t < (k : ℤ) * ((k : ℤ) - 1) := by
  classical
  let a := c.filter (G.Adj u)
  have hac : (a.card : ℤ) = neighborSum G c u := (count_filter G c u).symm
  let j := min (k - 1) a.card
  obtain ⟨b, hba, hb⟩ := exists_subset_card_eq (s := a) (n := j) (min_le_right _ _)
  have hjk : j ≤ k - 1 := min_le_left _ _
  have hjd : k - 1 - j ≤ d.card := by dsimp [j]; omega
  obtain ⟨e, hed, he⟩ := exists_subset_card_eq hjd
  have hbc : b ⊆ c := hba.trans (filter_subset _ _)
  have hdis : Disjoint b e := by
    apply Finset.disjoint_left.mpr
    intro x hx hxe
    have h1 := hcm x (hbc hx)
    have h2 := hdu x (hed hxe)
    omega
  have hub : u ∉ b := by
    intro h
    have := hcm u (hbc h)
    omega
  have hue : u ∉ e := by
    intro h
    have := hdu u (hed h)
    omega
  have hu' : u ∉ b ∪ e := by simp [hub, hue]
  let t := insert u (b ∪ e)
  have htc : t.card = k := by
    dsimp [t]
    rw [card_insert_of_notMem hu', card_union_of_disjoint hdis, hb, he]
    omega
  have htcl : CliqueOn G t := by
    apply clique_insert G (clique_union_full G (clique_subset G hcl hbc)
      (fun x hx => hdu x (hed hx)))
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp (hba hx)).2
    · exact (degree_full G (hdu x (hed hx)) u (fun h => hue (h ▸ hx))).symm
  have hsum : (∑ x ∈ t, neighborSum G univ x) = neighborSum G univ u +
      (b.card : ℤ) * ((Fintype.card V : ℤ) - 2) + (e.card : ℤ) * ((Fintype.card V : ℤ) - 1) := by
    dsimp [t]
    rw [sum_insert hu', sum_union hdis]
    have hb' : (∑ x ∈ b, neighborSum G univ x) = (b.card : ℤ) * ((Fintype.card V : ℤ) - 2) := by
      calc
        (∑ x ∈ b, neighborSum G univ x) = ∑ _x ∈ b, ((Fintype.card V : ℤ) - 2) :=
          sum_congr rfl fun x hx => hcm x (hbc hx)
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    have he' : (∑ x ∈ e, neighborSum G univ x) = (e.card : ℤ) * ((Fintype.card V : ℤ) - 1) := by
      calc
        (∑ x ∈ e, neighborSum G univ x) = ∑ _x ∈ e, ((Fintype.card V : ℤ) - 1) :=
          sum_congr rfl fun x hx => hdu x (hed hx)
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    rw [hb', he']
    ring
  have hj : (b.card : ℤ) + e.card = (k : ℤ) - 1 := by omega
  have hstr : neighborSum G univ u + e.card < (Fintype.card V : ℤ) - 2 := by
    by_cases hka : k - 1 ≤ a.card
    · have hj' : j = k - 1 := min_eq_left hka
      have he' : e.card = 0 := by omega
      rw [he']
      simpa using hulo
    · have hj' : j = a.card := min_eq_right (by omega)
      have huc : u ∉ c := by intro h; have := hcm u h; omega
      have hbound := count_le_card_sub_one G (mem_compl.mpr huc)
      rw [count_compl] at hbound
      have hcc := card_compl_add c
      omega
  refine ⟨t, htc, ?_⟩
  rw [cut_clique G htcl, htc, hsum]
  have heq : neighborSum G univ u + (b.card : ℤ) * ((Fintype.card V : ℤ) - 2) +
      (e.card : ℤ) * ((Fintype.card V : ℤ) - 1) - (k : ℤ) * ((k : ℤ) - 1) =
      (k : ℤ) * ((k : ℤ) - 1) + neighborSum G univ u + e.card - ((Fintype.card V : ℤ) - 2) := by
    rw [hn]
    have hb' : (b.card : ℤ) = (k : ℤ) - 1 - e.card := by omega
    rw [hb']
    ring
  rw [heq]
  omega

private lemma edge_complement {V : Type*} (G : SimpleGraph V) (x y : V) :
    edge G x y + edge Gᶜ x y = if x = y then 0 else 1 := by
  classical
  by_cases hxy : x = y
  · subst y; simp
  · by_cases h : G.Adj x y <;> simp [edge, SimpleGraph.compl_adj, hxy, h]

private lemma count_complement {V : Type*} (G : SimpleGraph V) (s : Finset V) (x : V) :
    neighborSum G s x + neighborSum Gᶜ s x = (s.erase x).card := by
  classical
  rw [count_eq, count_eq, ← sum_add_distrib]
  simp_rw [edge_complement]
  calc
    (∑ y ∈ s, if x = y then (0 : ℤ) else 1) = ∑ y ∈ s, if y ≠ x then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases h : x = y
      · subst y; simp
      · simp [h, Ne.symm h]
    _ = ((s.filter (fun y => y ≠ x)).card : ℤ) := sum_boole _ _
    _ = (s.erase x).card := by rw [filter_ne']

private lemma degree_complement {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    neighborSum G univ x + neighborSum Gᶜ univ x = (Fintype.card V : ℤ) - 1 := by
  have h := count_complement G univ x
  rw [card_erase_of_mem (mem_univ x)] at h
  simp only [card_univ] at h
  have := (Fintype.card_pos_iff.mpr ⟨x⟩ : 0 < Fintype.card V)
  omega

private lemma count_zero_of_clique {V : Type*} (G : SimpleGraph V) {s : Finset V}
    (hc : CliqueOn G s) {x : V} (hx : x ∈ s) :
    neighborSum Gᶜ s x = 0 := by
  have h := count_complement G s x
  rw [clique_count G hc hx, card_erase_of_mem hx] at h
  have := card_pos.mpr ⟨x, hx⟩
  omega

private lemma degree_partition {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    (∑ x, f x) =
      (∑ x ∈ univ.filter (fun x => 2 ≤ neighborSum G univ x), f x) +
      (∑ x ∈ univ.filter (fun x => neighborSum G univ x = 1), f x) +
      (∑ x ∈ univ.filter (fun x => neighborSum G univ x = 0), f x) := by
  classical
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h := count_nonneg G univ x
  by_cases h0 : neighborSum G univ x = 0
  · simp [h0]
  by_cases h1 : neighborSum G univ x = 1
  · simp [h1]
  have h2 : 2 ≤ neighborSum G univ x := by omega
  simp [h0, h1, h2]

private lemma maximal_medium_clique {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V)
    (hs : CliqueOn G s) (hm : ∀ x ∈ s, neighborSum Gᶜ univ x = 1) :
    ∃ t : Finset V, s ⊆ t ∧ CliqueOn G t ∧
      (∀ x ∈ t, neighborSum Gᶜ univ x = 1) ∧
      ∀ x, neighborSum Gᶜ univ x = 1 → x ∉ t → neighborSum Gᶜ t x = 1 := by
  classical
  let ts := univ.filter (fun t : Finset V => s ⊆ t ∧ CliqueOn G t ∧
    ∀ x ∈ t, neighborSum Gᶜ univ x = 1)
  have hmem : s ∈ ts := by simp only [ts, mem_filter, mem_univ, true_and]; exact ⟨Subset.rfl, hs, hm⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image ts (fun t => t.card) ⟨s, hmem⟩
  have ht' := (mem_filter.mp ht).2
  refine ⟨t, ht'.1, ht'.2.1, ht'.2.2, ?_⟩
  intro x hdx hx
  have hle := count_mono Gᶜ (subset_univ t) x
  have hge := count_nonneg Gᶜ t x
  by_contra h
  have hz : neighborSum Gᶜ t x = 0 := by omega
  have ha : ∀ y ∈ t, G.Adj x y := by
    intro y hy
    by_contra hna
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    have he := edge_le_count Gᶜ (x := x) hy
    rw [(edge_eq_one Gᶜ).mpr ((SimpleGraph.compl_adj G x y).mpr ⟨hxy, hna⟩), hz] at he
    omega
  have hi : insert x t ∈ ts := by
    simp only [ts, mem_filter, mem_univ, true_and]
    refine ⟨ht'.1.trans (subset_insert _ _), clique_insert G ht'.2.1 ha, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with hyx | hy
    · subst y; exact hdx
    · exact ht'.2.2 y hy
  have hh := hmax _ hi
  rw [card_insert_of_notMem hx] at hh
  omega

private lemma medium_clique_low_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hn : (Fintype.card V : ℤ) = 2 * k)
    (c : Finset V) (hcl : CliqueOn G c)
    (hcm : ∀ x ∈ c, neighborSum Gᶜ univ x = 1)
    (hmax : ∀ x, neighborSum Gᶜ univ x = 1 → x ∉ c → neighborSum Gᶜ c x = 1)
    (hc : (k : ℤ) + 1 ≤ c.card)
    (ha : 2 ≤ (univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)).card) :
    ∃ u, 2 ≤ neighborSum Gᶜ univ u ∧
      (k : ℤ) - 1 ≤ neighborSum G c u +
        (univ.filter (fun x => neighborSum Gᶜ univ x = 0)).card := by
  classical
  let a := univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)
  let m := univ.filter (fun x => neighborSum Gᶜ univ x = 1)
  let d := univ.filter (fun x => neighborSum Gᶜ univ x = 0)
  have hcm' : c ⊆ m := fun x hx => mem_filter.mpr ⟨mem_univ x, hcm x hx⟩
  have hcard : (a.card : ℤ) + m.card + d.card = Fintype.card V := by
    have h := degree_partition Gᶜ (fun _ => (1 : ℤ))
    simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ] using h.symm
  have htot : (∑ x, neighborSum Gᶜ c x) = c.card := by
    rw [sum_count_symm]
    calc
      (∑ x ∈ c, neighborSum Gᶜ univ x) = ∑ _x ∈ c, (1 : ℤ) :=
        sum_congr rfl fun x hx => hcm x hx
      _ = _ := by simp
  have hmsum : (∑ x ∈ m, neighborSum Gᶜ c x) = (m \ c).card := by
    calc
      (∑ x ∈ m, neighborSum Gᶜ c x) = ∑ x ∈ m, if x ∉ c then (1 : ℤ) else 0 := by
        apply sum_congr rfl
        intro x hx
        by_cases hxc : x ∈ c
        · rw [count_zero_of_clique G hcl hxc]
          simp [hxc]
        · rw [hmax x (mem_filter.mp hx).2 hxc]
          simp [hxc]
      _ = ((m.filter (fun x => x ∉ c)).card : ℤ) := sum_boole _ _
      _ = (m \ c).card := by
        have he : m.filter (fun x => x ∉ c) = m \ c := by ext x; simp
        rw [he]
  have hdsum : (∑ x ∈ d, neighborSum Gᶜ c x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h1 := (mem_filter.mp hx).2
    have h2 := count_mono Gᶜ (subset_univ c) x
    have h3 := count_nonneg Gᶜ c x
    omega
  have hparts := degree_partition Gᶜ (fun x => neighborSum Gᶜ c x)
  change (∑ x, neighborSum Gᶜ c x) = (∑ x ∈ a, neighborSum Gᶜ c x) +
    (∑ x ∈ m, neighborSum Gᶜ c x) + (∑ x ∈ d, neighborSum Gᶜ c x) at hparts
  rw [htot, hmsum, hdsum, add_zero] at hparts
  have hdiff := card_sdiff_add_card_eq_card hcm'
  have hcross : (∑ x ∈ a, neighborSum Gᶜ c x) =
      2 * (c.card : ℤ) + a.card + d.card - 2 * k := by omega
  by_contra h
  push Not at h
  have hlt : ∀ u ∈ a, (c.card : ℤ) + d.card - k + 1 < neighborSum Gᶜ c u := by
    intro u hu
    have hu' : 2 ≤ neighborSum Gᶜ univ u := (mem_filter.mp hu).2
    have hlow := h u hu'
    have huc : u ∉ c := by intro huc; have := hcm u huc; omega
    have hco := count_complement G c u
    rw [erase_eq_of_notMem huc] at hco
    change neighborSum G c u + (d.card : ℤ) < (k : ℤ) - 1 at hlow
    omega
  have han : a.Nonempty := card_pos.mp (by change 2 ≤ a.card at ha; omega)
  have hsumlt := sum_lt_sum_of_nonempty han hlt
  rw [sum_const, nsmul_eq_mul, hcross] at hsumlt
  have haa : (2 : ℤ) ≤ a.card := by change 2 ≤ a.card at ha; omega
  have hdn : (0 : ℤ) ≤ d.card := by omega
  have hprod : 0 ≤ ((a.card : ℤ) - 2) * ((c.card : ℤ) - k) :=
    mul_nonneg (by omega) (by omega)
  have hprod' : 0 ≤ ((a.card : ℤ) - 1) * (d.card : ℤ) :=
    mul_nonneg (by omega) hdn
  nlinarith

private lemma strong_minimum_obstruction {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V}
    (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (hs : CliqueOn G s) (hzs : ∀ x ∈ s, bal G s x = 0)
    {z : V} (hz : z ∉ s) (hbz : bal G s z = 2)
    (ha : 2 ≤ (univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)).card) : False := by
  classical
  have hsp : 0 < s.card := by
    have hzn := (Fintype.card_pos_iff.mpr ⟨z⟩ : 0 < Fintype.card V)
    omega
  have hsc : ∀ x ∈ s, neighborSum G univ x = (Fintype.card V : ℤ) - 2 := by
    intro x hx
    have h1 := clique_count G hs hx
    have h2 := hzs x hx
    unfold bal at h2
    omega
  have hsm : ∀ x ∈ s, neighborSum Gᶜ univ x = 1 := by
    intro x hx
    have h := degree_complement G x
    rw [hsc x hx] at h
    omega
  have hza : ∀ x ∈ s, G.Adj z x := by
    intro x hx
    have h := min_pair G hm hx hz
    rw [hzs x hx, hbz] at h
    rcases edge_cases G x z with he | he
    · omega
    · exact ((edge_eq_one G).mp he).symm
  have hzc := (count_eq_card_iff G s z).mpr hza
  have hzd : neighborSum G univ z = (Fintype.card V : ℤ) - 2 := by unfold bal at hbz; omega
  have hzm : neighborSum Gᶜ univ z = 1 := by
    have := degree_complement G z
    omega
  have hi := clique_insert G hs hza
  have him : ∀ x ∈ insert z s, neighborSum Gᶜ univ x = 1 := by
    intro x hx
    rcases mem_insert.mp hx with hxz | hx
    · subst x; exact hzm
    · exact hsm x hx
  obtain ⟨c, hcs, hcl, hcm, hmax⟩ := maximal_medium_clique G (insert z s) hi him
  have hcard : (s.card : ℤ) + 1 ≤ c.card := by
    have := card_le_card hcs
    rw [card_insert_of_notMem hz] at this
    omega
  obtain ⟨u, hu, hlarge⟩ := medium_clique_low_neighbor G s.card (by omega)
    c hcl hcm hmax hcard ha
  have hud : neighborSum G univ u < (Fintype.card V : ℤ) - 2 := by
    have := degree_complement G u
    omega
  let d := univ.filter (fun x => neighborSum Gᶜ univ x = 0)
  have hcd : ∀ x ∈ c, neighborSum G univ x = (Fintype.card V : ℤ) - 2 := by
    intro x hx
    have := degree_complement G x
    have := hcm x hx
    omega
  have hdd : ∀ x ∈ d, neighborSum G univ x = (Fintype.card V : ℤ) - 1 := by
    intro x hx
    have h0 := (mem_filter.mp hx).2
    have := degree_complement G x
    omega
  obtain ⟨t, ht, hcut⟩ := improve_clique G s.card hsp (by omega) c d hcl hcd hdd
    hcard u hud hlarge
  have hw : cut G s = (s.card : ℤ) * ((s.card : ℤ) - 1) := by
    unfold cut
    calc
      (∑ x ∈ s, neighborSum G sᶜ x) = ∑ _x ∈ s, ((s.card : ℤ) - 1) := by
        apply sum_congr rfl
        intro x hx
        have h1 := clique_count G hs hx
        have h2 := hsc x hx
        rw [count_compl]
        omega
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hmin := hm t ht
  rw [hw] at hmin
  omega

private lemma weak_case {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (ha : 2 ≤ (univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)).card)
    {z : V} (hz : z ∉ s) (hbz : 2 ≤ bal G s z) : MinorityBecomesMajority G := by
  have hp : Protected G s := by
    intro x hx
    have h1 := min_pair G hm hx hz
    have h2 := (edge_bounds G x z).2
    omega
  by_cases hpos : ∃ x ∈ s, 0 < bal G s x
  · obtain ⟨x, hx, hb⟩ := hpos
    exact one_gain G (by omega) (by omega) hp hx hb
  have hzero : ∀ x ∈ s, bal G s x = 0 := by
    intro x hx
    have h1 := hp x hx
    have h2 : ¬ 0 < bal G s x := fun h => hpos ⟨x, hx, h⟩
    omega
  have hsp : s.Nonempty := card_pos.mp (by have := (Fintype.card_pos_iff.mpr ⟨z⟩ : 0 < Fintype.card V); omega)
  obtain ⟨x, hx⟩ := hsp
  have h1 := min_pair G hm hx hz
  have h2 := (edge_bounds G x z).2
  rw [hzero x hx] at h1
  have hbz' : bal G s z = 2 := by omega
  have hcl : ¬ CliqueOn G s := fun h => strong_minimum_obstruction G hc hm h hzero hz hbz' ha
  have hadj : ∀ w ∈ s, G.Adj w z := by
    intro w hw
    have h := min_pair G hm hw hz
    rw [hzero w hw] at h
    rcases edge_cases G w z with he | he
    · omega
    · exact (edge_eq_one G).mp he
  obtain ⟨u, hu, v, hv, huv, hnuv⟩ := not_clique G s hcl
  exact m1 G hc hm (fun w hw => by rw [hzero w hw]; omega) hz (by omega)
    hu hv huv hnuv (hadj u hu) (hadj v hv)

private lemma strong_case {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0)
    {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (hs : ∀ x ∈ s, -1 ≤ bal G s x ∧ bal G s x ≤ 0)
    (ht : ∀ y ∉ s, 0 ≤ bal G s y ∧ bal G s y ≤ 1)
    {u : V} (hu : u ∉ s) (hbu : bal G s u = 1) : MinorityBecomesMajority G := by
  have hadj : ∀ x ∈ s, G.Adj x u := by
    intro x hx
    have h := min_pair G hm hx hu
    have h1 := (hs x hx).2
    rcases edge_cases G x u with he | he
    · omega
    · exact (edge_eq_one G).mp he
  by_cases hcl : CliqueOn G s
  · by_cases hneg : ∃ v ∈ s, bal G s v = -1
    · obtain ⟨v, hv, hbv⟩ := hneg
      have hva : ∀ z ∉ s, G.Adj z v := by
        intro z hz
        have h := min_pair G hm hv hz
        have h1 := (ht z hz).1
        rcases edge_cases G v z with he | he
        · omega
        · exact ((edge_eq_one G).mp he).symm
      by_cases hccl : CliqueOn G sᶜ
      · have hde : ∀ x, (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ x := by
          intro x
          by_cases hx : x ∈ s
          · have h1 := clique_count G hcl hx
            have h2 := (hs x hx).2
            unfold bal at h2
            omega
          · have h1 := clique_count G hccl (mem_compl.mpr hx)
            have h2 := (ht x hx).1
            have hcc := half_compl hc
            rw [count_compl] at h1
            unfold bal at h2
            omega
        exact False.elim (hf (Or.inr (Or.inr (Or.inl ⟨hn, hde⟩))))
      · obtain ⟨a, ha, b, hb, hab, hnab⟩ := not_clique G sᶜ hccl
        have hv' : v ∉ sᶜ := by simpa using hv
        apply m1 G (half_compl hc) (min_compl G hm) _ hv' _ ha hb hab hnab
          (hva a (mem_compl.mp ha)) (hva b (mem_compl.mp hb))
        · intro x hx
          have h := ht x (mem_compl.mp hx)
          rw [bal_compl]
          omega
        · rw [bal_compl, hbv]; omega
    · have hzero : ∀ x ∈ s, bal G s x = 0 := by
        intro x hx
        have h1 := hs x hx
        have h2 : bal G s x ≠ -1 := fun h => hneg ⟨x, hx, h⟩
        omega
      exact m3 G hf hn hc hm hzero ht hu hbu
  · obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := not_clique G s hcl
    exact m1 G hc hm (fun x hx => (hs x hx).1) hu (by omega)
      hx hy hxy hnxy (hadj x hx) (hadj y hy)

private lemma nonzero_case {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0)
    {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (ha : 2 ≤ (univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)).card)
    (hne : ∃ x, bal G s x ≠ 0) : MinorityBecomesMajority G := by
  classical
  by_cases hw : ∃ x ∈ s, bal G s x ≤ -2
  · obtain ⟨x, hx, hb⟩ := hw
    apply weak_case G (half_compl hc) (min_compl G hm) ha
      (show x ∉ sᶜ by simpa using hx)
    rw [bal_compl]
    omega
  by_cases hw' : ∃ x ∉ s, 2 ≤ bal G s x
  · obtain ⟨x, hx, hb⟩ := hw'
    exact weak_case G hc hm ha hx hb
  have hs : ∀ x ∈ s, -1 ≤ bal G s x := by
    intro x hx
    have h : ¬ bal G s x ≤ -2 := fun h => hw ⟨x, hx, h⟩
    omega
  have ht : ∀ x ∉ s, bal G s x ≤ 1 := by
    intro x hx
    have h : ¬ 2 ≤ bal G s x := fun h => hw' ⟨x, hx, h⟩
    omega
  by_cases hp : ∃ x ∈ s, 0 < bal G s x
  · obtain ⟨x, hx, hb⟩ := hp
    exact m2 G hf hn hc hm hs hx hb
  by_cases hp' : ∃ x ∉ s, bal G s x < 0
  · obtain ⟨x, hx, hb⟩ := hp'
    refine m2 G hf hn (half_compl hc) (min_compl G hm) ?_ (mem_compl.mpr hx) ?_
    · intro y hy
      have h := ht y (mem_compl.mp hy)
      rw [bal_compl]
      omega
    · rw [bal_compl]
      omega
  have hs' : ∀ x ∈ s, bal G s x ≤ 0 := by
    intro x hx
    have h : ¬ 0 < bal G s x := fun h => hp ⟨x, hx, h⟩
    omega
  have ht' : ∀ x ∉ s, 0 ≤ bal G s x := by
    intro x hx
    have h : ¬ bal G s x < 0 := fun h => hp' ⟨x, hx, h⟩
    omega
  obtain ⟨u, hu⟩ := hne
  by_cases hus : u ∈ s
  · have hb : bal G s u = -1 := by have := hs u hus; have := hs' u hus; omega
    refine strong_case G hf hn (half_compl hc) (min_compl G hm) ?_ ?_
      (show u ∉ sᶜ by simpa using hus) ?_
    · intro x hx
      have h1 := ht x (mem_compl.mp hx)
      have h2 := ht' x (mem_compl.mp hx)
      rw [bal_compl]
      omega
    · intro x hx
      have hxs : x ∈ s := by simpa using hx
      have h1 := hs x hxs
      have h2 := hs' x hxs
      rw [bal_compl]
      omega
    · rw [bal_compl, hb]; omega
  · have hb : bal G s u = 1 := by have := ht u hus; have := ht' u hus; omega
    exact strong_case G hf hn hc hm (fun x hx => ⟨hs x hx, hs' x hx⟩)
      (fun x hx => ⟨ht' x hx, ht x hx⟩) hus hb

private lemma zero_missing_cross {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V} (hz : ∀ x, bal G s x = 0)
    (he : ∃ x y, G.Adj x y) (hcl : ¬ CliqueOn G s) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v ∧ ∃ z ∉ s, G.Adj v z := by
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := not_clique G s hcl
  obtain ⟨p, hp, q, hq, hpq⟩ := zero_cross G hz he
  by_cases hap : G.Adj a p
  · have h1 := edge_le_count G (s := univ) (x := a) (mem_univ p)
    rw [(edge_eq_one G).mpr hap] at h1
    have h2 := hz a
    have hcnt : 0 < neighborSum G sᶜ a := by
      rw [count_compl]
      unfold bal at h2
      omega
    obtain ⟨z, hzs, haz⟩ := (count_pos_iff G sᶜ a).mp hcnt
    exact ⟨b, hb, a, ha, hab.symm, (fun h => hnab h.symm), z, mem_compl.mp hzs, haz⟩
  · by_cases hpa : p = a
    · subst p
      exact ⟨b, hb, a, ha, hab.symm, (fun h => hnab h.symm), q, hq, hpq⟩
    · exact ⟨a, ha, p, hp, Ne.symm hpa, hap, q, hq, hpq⟩

private lemma zero_side {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0)
    {s : Finset V} (hc : 2 * (s.card : ℤ) = Fintype.card V) (hm : Minimum G s)
    (ha : 2 ≤ (univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)).card)
    (hz : ∀ x, bal G s x = 0) (hcl : ¬ CliqueOn G s) : MinorityBecomesMajority G := by
  obtain ⟨u, hu, v, hv, huv, hnuv, z, hzs, hvz⟩ :=
    zero_missing_cross G hz (nonforbidden_edge G hf) hcl
  by_cases huz : G.Adj u z
  · exact m1 G hc hm (fun x _ => by rw [hz]; omega) hzs (by rw [hz])
      hu hv huv hnuv huz hvz
  · let t := insert z (s.erase u)
    have htc : t.card = s.card := card_swap s u z hu hzs
    have htm : Minimum G t := by
      apply min_swap G hm hu hzs
      rw [hz, hz, (edge_eq_zero G).mpr huz]
      omega
    have hvt : v ∈ t := mem_insert_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩)
    have hbv : bal G t v = 2 := by
      dsimp [t]
      rw [same_side_swap G s u z v hu hzs, hz,
        (edge_eq_one G).mpr hvz, (edge_eq_zero G).mpr (fun h => hnuv h.symm)]
      omega
    exact nonzero_case G hf hn (by omega) htm ha ⟨v, by omega⟩

private lemma even_case {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ForbiddenBySum G) (hn : Fintype.card V % 2 = 0) : MinorityBecomesMajority G := by
  classical
  let a := univ.filter (fun x => 2 ≤ neighborSum Gᶜ univ x)
  by_cases ha : 2 ≤ a.card
  · obtain ⟨s, hs, hm⟩ := min_exists G (Fintype.card V / 2) (by omega)
    have hc : 2 * (s.card : ℤ) = Fintype.card V := by omega
    by_cases hne : ∃ x, bal G s x ≠ 0
    · exact nonzero_case G hf hn hc hm ha hne
    have hz : ∀ x, bal G s x = 0 := by
      intro x
      by_contra h
      exact hne ⟨x, h⟩
    by_cases hcl : CliqueOn G s
    · by_cases hcl' : CliqueOn G sᶜ
      · have hd : ∀ x, (Fintype.card V : ℤ) - 2 ≤ neighborSum G univ x := by
          intro x
          have h1 := hz x
          by_cases hx : x ∈ s
          · have h2 := clique_count G hcl hx
            unfold bal at h1
            omega
          · have h2 := clique_count G hcl' (mem_compl.mpr hx)
            have hcc := half_compl hc
            rw [count_compl] at h2
            unfold bal at h1
            omega
        exact False.elim (hf (Or.inr (Or.inr (Or.inl ⟨hn, hd⟩))))
      · apply zero_side G hf hn (half_compl hc) (min_compl G hm) ha _ hcl'
        intro x
        rw [bal_compl, hz]
        omega
    · exact zero_side G hf hn hc hm ha hz hcl
  · obtain ⟨u, hu⟩ := nonforbidden_low G hf hn
    have hua : u ∈ a := by
      apply mem_filter.mpr
      have := degree_complement G u
      exact ⟨mem_univ u, by omega⟩
    apply extremal_case G hf hn u
    intro v hvu
    have hva : v ∉ a := by
      intro hva
      have hsub : ({u, v} : Finset V) ⊆ a := by
        intro x hx
        rcases mem_insert.mp hx with hxu | hxv
        · simpa [hxu] using hua
        · have h := mem_singleton.mp hxv
          simpa [h] using hva
      have hcard := card_le_card hsub
      have hc : ({u, v} : Finset V).card = 2 := by simp [hvu.symm]
      omega
    have hle : neighborSum Gᶜ univ v < 2 := by
      by_contra h
      exact hva (mem_filter.mpr ⟨mem_univ v, by omega⟩)
    have := degree_complement G v
    omega

/-- On a finite graph outside the five forbidden classes, a strict minority for opinion 1
can reach a stable profile in which at least half the vertices hold opinion 1
(Auletta et al., Theorem 2). -/
public theorem minorityBecomesMajority_of_not_forbidden {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ¬ Forbidden G) : MinorityBecomesMajority G := by
  have h : ¬ ForbiddenBySum G := fun h => hG ((forbidden_iff_neighborSum G).mpr h)
  by_cases hn : Fintype.card V % 2 = 0
  · exact even_case G h hn
  · exact odd_case G h (by omega)

end SimpleGraph.MajorityDynamics
