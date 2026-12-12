/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ApproximateMaximumWeightMatchings

namespace MathlibExtTest.GraphTheory.ApproximateMaximumWeightMatchings

open MathlibExt.Combinatorics.Matching
open scoped NNReal

-- Bound on the two-vertex complete graph with `N = 2` and constant weight `2`:
-- the single-edge matching has weight at most `2 * 2 / 2 = 2`.
example (h : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) :
    (matchingWeight (fun _ : (⊤ : SimpleGraph (Fin 2)).edgeSet => (2 : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 2)).subgraphOfAdj h) : ℝ) ≤ 2 := by
  have hw : ∀ e : (⊤ : SimpleGraph (Fin 2)).edgeSet, (fun _ => 2) e ≤ 2 :=
    fun _ => le_rfl
  have hM : ((⊤ : SimpleGraph (Fin 2)).subgraphOfAdj h).IsMatching :=
    SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h
  have h := (integer_weight_approximation_is_optimal (⊤ : SimpleGraph (Fin 2))
    (fun _ => 2) 2 hw).1 _ hM
  rw [Nat.card_fin] at h
  norm_num at h
  exact h

-- Exactness with `ε = 1 / 4 < 1 / 2 = 2 / (2 * 2)`: any `(1 - ε)`-approximate
-- maximum weight matching on the same graph is optimal.
example (M : (⊤ : SimpleGraph (Fin 2)).Subgraph)
    (happrox : IsApproximateMaximumWeightMatching
      (fun _ : (⊤ : SimpleGraph (Fin 2)).edgeSet => (2 : ℝ≥0))
      (1 / 4 : ℝ) M) :
    ∀ M' : (⊤ : SimpleGraph (Fin 2)).Subgraph, M'.IsMatching →
      matchingWeight (fun _ => (2 : ℝ≥0)) M' ≤
        matchingWeight (fun _ => (2 : ℝ≥0)) M := by
  have hw : ∀ e : (⊤ : SimpleGraph (Fin 2)).edgeSet, (fun _ => 2) e ≤ 2 :=
    fun _ => le_rfl
  have hε : (1 / 4 : ℝ) < 2 / ((Nat.card (Fin 2) : ℝ) * (2 : ℝ)) := by
    rw [Nat.card_fin]
    norm_num
  exact (integer_weight_approximation_is_optimal (⊤ : SimpleGraph (Fin 2))
    (fun _ => 2) 2 hw).2 (1 / 4 : ℝ) M happrox hε

-- Path-like weights on `⊤ : SimpleGraph (Fin 4)`: the edges `s(0, 1)` and
-- `s(2, 3)` weigh `2`, every other edge weighs `1`. With `N = 2`, matchings
-- have weights `0`, `1`, `2` and `4`, so several matchings differ in weight.
open scoped Classical in
private noncomputable def wPath : (⊤ : SimpleGraph (Fin 4)).edgeSet → ℕ :=
  fun e => if e.val = s(0, 1) ∨ e.val = s(2, 3) then 2 else 1

private theorem hwPath : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet, wPath e ≤ 2 := by
  intro e
  unfold wPath
  split_ifs with h
  · exact le_rfl
  · exact Nat.le_succ 1

-- Weight of a matching whose edge set is a singleton.
private theorem matchingWeight_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ≥0) (M : G.Subgraph) (e0 : Sym2 V)
    (hE : M.edgeSet = {e0}) :
    matchingWeight w M = w ⟨e0, M.edgeSet_subset (hE.symm ▸ rfl)⟩ := by
  unfold matchingWeight
  let : Fintype M.edgeSet := Fintype.ofFinite _
  have hmem : e0 ∈ M.edgeSet := hE.symm ▸ rfl
  refine (Finset.sum_eq_single (⟨e0, hmem⟩ : M.edgeSet) ?_ ?_).trans ?_
  · intro b _ hb
    exfalso
    apply hb
    have hbv : b.val ∈ ({e0} : Set (Sym2 V)) := by rw [← hE]; exact b.property
    simp only [Set.mem_singleton_iff] at hbv
    exact Subtype.ext hbv
  · intro hcon
    exact absurd (Finset.mem_univ _) hcon
  · rfl

-- Weight of a matching whose edge set is a pair of distinct edges.
private theorem matchingWeight_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ≥0) (M : G.Subgraph) (e1 e2 : Sym2 V)
    (hE : M.edgeSet = {e1} ∪ {e2}) (hne : e1 ≠ e2) :
    matchingWeight w M =
      w ⟨e1, M.edgeSet_subset (hE.symm ▸ Set.mem_union_left _ rfl)⟩ +
      w ⟨e2, M.edgeSet_subset (hE.symm ▸ Set.mem_union_right _ rfl)⟩ := by
  classical
  unfold matchingWeight
  let : Fintype M.edgeSet := Fintype.ofFinite _
  have hmem1 : e1 ∈ M.edgeSet := hE.symm ▸ Set.mem_union_left _ rfl
  have hmem2 : e2 ∈ M.edgeSet := hE.symm ▸ Set.mem_union_right _ rfl
  have hne' : (⟨e1, hmem1⟩ : M.edgeSet) ≠ ⟨e2, hmem2⟩ :=
    fun h => hne (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset M.edgeSet) =
      {⟨e1, hmem1⟩, ⟨e2, hmem2⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx : x.val ∈ (({e1} : Set (Sym2 V)) ∪ {e2}) := by
      rw [← hE]; exact x.property
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rw [huniv, Finset.sum_pair hne']

private theorem s01_ne_s23 : s((0 : Fin 4), 1) ≠ s(2, 3) := by
  intro hcon
  have h0 : (0 : Fin 4) ∈ s((0 : Fin 4), 1) := Sym2.mem_mk_left 0 1
  rw [hcon] at h0
  simp only [Sym2.mem_iff] at h0
  rcases h0 with h | h <;> simp at h

-- The outer path edges weigh `2`.
private theorem weight_01 (h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1) :
    matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01) = 2 := by
  rw [matchingWeight_singleton _ _ _ (SimpleGraph.edgeSet_subgraphOfAdj h01)]
  simp [wPath]

private theorem weight_23 (h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3) :
    matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) = 2 := by
  rw [matchingWeight_singleton _ _ _ (SimpleGraph.edgeSet_subgraphOfAdj h23)]
  simp [wPath]

-- The middle path edge weighs `1`.
private theorem weight_12 (h12 : (⊤ : SimpleGraph (Fin 4)).Adj 1 2) :
    matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h12) = 1 := by
  rw [matchingWeight_singleton _ _ _ (SimpleGraph.edgeSet_subgraphOfAdj h12)]
  simp [wPath]

-- The two outer edges together weigh `2 + 2 = 4`, meeting the `n * N / 2` bound.
private theorem weight_opt (h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3) :
    matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
        (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) = 4 := by
  have hE : (((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
      (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23).edgeSet) =
      ({s((0 : Fin 4), 1)} : Set (Sym2 (Fin 4))) ∪ {s(2, 3)} := by
    rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj,
      SimpleGraph.edgeSet_subgraphOfAdj]
  rw [matchingWeight_pair _ _ _ _ hE s01_ne_s23]
  simp only [wPath]
  norm_num

-- Single-edge matchings already differ in weight: the middle edge weighs `1`,
-- while each outer edge weighs `2`.
example (h12 : (⊤ : SimpleGraph (Fin 4)).Adj 1 2) :
    matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h12) = 1 :=
  weight_12 h12

example (h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3) :
    matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) = 2 :=
  weight_23 h23

-- Above the threshold, approximations need not be optimal: the single edge
-- `s(0, 1)` of weight `2` is a `(1 - 1 / 2)`-approximation since every matching
-- weighs at most `4 * 2 / 2 = 4`, yet `1 / 2` exceeds `2 / (4 * 2) = 1 / 4` and
-- the two-edge matching of weight `4` is heavier.
example (h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3) :
    IsApproximateMaximumWeightMatching (fun e => (wPath e : ℝ≥0)) (1 / 2 : ℝ)
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01) ∧
    2 / ((Nat.card (Fin 4) : ℝ) * (2 : ℝ)) < (1 / 2 : ℝ) ∧
    (matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01) : ℝ) <
    (matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
        (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) : ℝ) := by
  have hsub2 : (matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01) : ℝ) = 2 := by
    rw [weight_01 h01]
    norm_num
  have hopt4 : (matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
        (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) : ℝ) = 4 := by
    rw [weight_opt h01 h23]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h01, by norm_num,
      by norm_num, fun M' hM' => ?_⟩
    have hb := (integer_weight_approximation_is_optimal (⊤ : SimpleGraph (Fin 4))
      wPath 2 hwPath).1 M' hM'
    rw [Nat.card_fin] at hb
    norm_num at hb
    rw [hsub2]
    linarith
  · rw [Nat.card_fin]
    norm_num
  · rw [hsub2, hopt4]
    norm_num

-- Below the threshold, a concretely verified approximation is optimal: the
-- two-edge matching of weight `4` is a `(1 - 1 / 8)`-approximation since
-- `(1 - 1 / 8) * w(M') ≤ 4` for every matching, and `1 / 8 < 2 / (4 * 2)`.
example (h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3) :
    ∀ M' : (⊤ : SimpleGraph (Fin 4)).Subgraph, M'.IsMatching →
      matchingWeight (fun e => (wPath e : ℝ≥0)) M' ≤
        matchingWeight (fun e => (wPath e : ℝ≥0))
          ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
            (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) := by
  have hopt4 : (matchingWeight (fun e => (wPath e : ℝ≥0))
      ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
        (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) : ℝ) = 4 := by
    rw [weight_opt h01 h23]
    norm_num
  have hMopt : ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
      (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23).IsMatching := by
    apply SimpleGraph.Subgraph.IsMatching.sup
    · exact SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h01
    · exact SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h23
    · rw [SimpleGraph.support_subgraphOfAdj, SimpleGraph.support_subgraphOfAdj,
        Set.disjoint_left]
      rintro x (rfl | rfl) <;> decide
  have happrox : IsApproximateMaximumWeightMatching (fun e => (wPath e : ℝ≥0))
      (1 / 8 : ℝ) ((⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h01 ⊔
        (⊤ : SimpleGraph (Fin 4)).subgraphOfAdj h23) := by
    refine ⟨hMopt, by norm_num, by norm_num, fun M' hM' => ?_⟩
    have hb := (integer_weight_approximation_is_optimal (⊤ : SimpleGraph (Fin 4))
      wPath 2 hwPath).1 M' hM'
    rw [Nat.card_fin] at hb
    norm_num at hb
    rw [hopt4]
    linarith
  have hε : (1 / 8 : ℝ) < 2 / ((Nat.card (Fin 4) : ℝ) * (2 : ℝ)) := by
    rw [Nat.card_fin]
    norm_num
  exact (integer_weight_approximation_is_optimal (⊤ : SimpleGraph (Fin 4))
    wPath 2 hwPath).2 (1 / 8 : ℝ) _ happrox hε

end MathlibExtTest.GraphTheory.ApproximateMaximumWeightMatchings
