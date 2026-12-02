/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Finset.CastCard

/-!
# Removing cliques from graphs with a forbidden subgraph

Béla Bollobás and Vladimir Nikiforov quote this result as Theorem 6 in *Degree powers in graphs
with forbidden subgraphs* (arXiv:math/0405001v1, Section 5, p. 7). They cite B. Bollobás,
*Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer-Verlag, New York (1998),
Theorem 33, p. 132, for a proof.

The Lean proof is promoted from this repository's FormalizedPapers formalization,
`BollobasNikiforov2004.DegreePowers.exists_cliqueFree_subgraph_of_free` in
`FormalizedPapers.Combinatorics.BollobasNikiforov2004.DegreePowers.Main`.
-/

open Finset

universe v

namespace SimpleGraph

private noncomputable def badSet {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℝ) (s t : Finset V) : Finset V := by
  classical
  exact {x ∈ s | (#{y ∈ t | G.Adj x y} : ℝ) < b * #t}

private lemma card_badSet_le {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {e b : ℝ} {s t u : Finset V}
    (hb : 0 ≤ b) (hu : u ⊆ t) (hus : (#t : ℝ) * e ≤ #u)
    (hreg : G.IsUniform e s t) (hden : b + e ≤ G.edgeDensity s t) :
    (#(badSet G b s u) : ℝ) ≤ #s * e := by
  classical
  have hedges : (#(G.interedges (badSet G b s u) u) : ℝ) ≤
      #(badSet G b s u) * #u * b := by
    refine (Nat.cast_le.mpr
      ((card_le_card (subset_of_eq (Rel.interedges_eq_biUnion _))).trans
        card_biUnion_le)).trans ?_
    simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc,
      mul_comm (#u : ℝ)]
    apply sum_le_card_nsmul
    intro x hx
    simpa only [badSet, mem_filter] using (mem_filter.mp hx).2.le
  have hd : (G.edgeDensity (badSet G b s u) u : ℝ) ≤ b := by
    rw [edgeDensity_def]
    push_cast
    apply div_le_of_le_mul₀ (by positivity) hb
    simpa [mul_comm, mul_left_comm, mul_assoc] using hedges
  by_contra! h
  have he := hreg (show badSet G b s u ⊆ s from filter_subset _ _) hu h.le hus
  rw [abs_sub_lt_iff] at he
  linarith

private lemma isContained_of_uniform_aux {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℕ) {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (he : 0 < e) (heM : 2 * (M + 1 : ℝ) * e ≤ b ^ M) :
    ∀ (m k : ℕ), m + k ≤ M →
    ∀ (J : SimpleGraph (Fin m)) (A S : Fin m → Finset V) (F : Finset V),
    #F ≤ k →
    (∀ i, S i ⊆ A i) →
    (∀ i, b ^ k * #(A i) ≤ (#(S i) : ℝ)) →
    (∀ i, 2 * (M + 1 : ℝ) < b ^ M * #(A i)) →
    (∀ i j, J.Adj i j → G.IsUniform e (A i) (A j)) →
    (∀ i j, J.Adj i j → b + e ≤ G.edgeDensity (A i) (A j)) →
    ∃ f : Fin m → V, Function.Injective f ∧
      (∀ i, f i ∈ S i ∧ f i ∉ F) ∧
      (∀ i j, J.Adj i j → G.Adj (f i) (f j)) := by
  classical
  -- Choose one vertex, then restrict the candidate sets for its neighbors.
  intro m
  induction m with
  | zero =>
    intro k hk J A S F hF hSA hS hA hreg hden
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
  | succ m ih =>
    intro k hk J A S F hF hSA hS hA hreg hden
    have hkm : k ≤ M := by omega
    have hmm : m ≤ M := by omega
    have hpow : b ^ M ≤ b ^ k := pow_le_pow_of_le_one hb.le hb1 hkm
    have heb : e ≤ b ^ M := by
      have hM : (1 : ℝ) ≤ 2 * (M + 1 : ℝ) := by have := Nat.cast_nonneg (α := ℝ) M; linarith
      exact (le_mul_of_one_le_left he.le hM).trans heM
    let B : Fin m → Finset V := fun j =>
      if J.Adj 0 j.succ then badSet G b (A 0) (S j.succ) else ∅
    have hB (j : Fin m) : (#(B j) : ℝ) ≤ #(A 0) * e := by
      dsimp [B]
      split_ifs with hj
      · apply card_badSet_le G hb.le (hSA j.succ) _ (hreg _ _ hj) (hden _ _ hj)
        calc
          (#(A j.succ) : ℝ) * e ≤ b ^ k * #(A j.succ) := by
            simpa [mul_comm] using mul_le_mul_of_nonneg_right (heb.trans hpow)
              (Nat.cast_nonneg #(A j.succ))
          _ ≤ _ := hS _
      · simp only [card_empty, Nat.cast_zero]
        positivity
    let D := F ∪ univ.biUnion B
    have hD : (#D : ℝ) ≤ k + m * (#(A 0) * e) := by
      calc
        (#D : ℝ) ≤ #F + #(univ.biUnion B) := by exact_mod_cast card_union_le F _
        _ ≤ k + ∑ j : Fin m, (#(B j) : ℝ) := by
          apply add_le_add (by exact_mod_cast hF)
          exact_mod_cast card_biUnion_le
        _ ≤ k + m * (#(A 0) * e) := by
          gcongr
          simpa using sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin m))) => hB j)
    have hDlt : #D < #(S 0) := by
      have hkR : (k : ℝ) ≤ M := by exact_mod_cast hkm
      have hmR : (m : ℝ) ≤ M := by exact_mod_cast hmm
      have hprod := mul_le_mul_of_nonneg_right heM (Nat.cast_nonneg #(A 0))
      have hbig := hA 0
      have hS0 := (mul_le_mul_of_nonneg_right hpow
        (Nat.cast_nonneg #(A 0))).trans (hS 0)
      have hmprod := mul_le_mul_of_nonneg_right hmR
        (mul_nonneg (Nat.cast_nonneg #(A 0)) he.le)
      exact_mod_cast (show (#D : ℝ) < #(S 0) by nlinarith)
    obtain ⟨x, hxS, hxD⟩ := exists_mem_notMem_of_card_lt_card hDlt
    have hxF : x ∉ F := fun hx => hxD (mem_union_left _ hx)
    have hxB (j : Fin m) : x ∉ B j := fun hx =>
      hxD (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hx⟩))
    let S' : Fin m → Finset V := fun j =>
      if J.Adj 0 j.succ then {y ∈ S j.succ | G.Adj x y} else S j.succ
    have hS'sub (j : Fin m) : S' j ⊆ S j.succ := by
      dsimp [S']; split_ifs
      · exact filter_subset _ _
      · exact Subset.rfl
    have hS' (j : Fin m) : b ^ (k + 1) * #(A j.succ) ≤ (#(S' j) : ℝ) := by
      have hbase := mul_le_mul_of_nonneg_left (hS j.succ) hb.le
      dsimp [S']
      split_ifs with hj
      · have hgood : b * #(S j.succ) ≤ (#{y ∈ S j.succ | G.Adj x y} : ℝ) := by
          have h := hxB j
          simp only [B, ite_eq_left hj, badSet, mem_filter, not_and, not_lt] at h
          exact h (hSA 0 hxS)
        calc
          _ = b * (b ^ k * #(A j.succ)) := by rw [pow_succ]; ring
          _ ≤ b * #(S j.succ) := hbase
          _ ≤ _ := hgood
      · calc
          _ = b * (b ^ k * #(A j.succ)) := by rw [pow_succ]; ring
          _ ≤ b * #(S j.succ) := hbase
          _ ≤ #(S j.succ) := mul_le_of_le_one_left (by positivity) hb1
    obtain ⟨f, hf, hfmem, hfadj⟩ := ih (k + 1) (by omega)
      (J.comap Fin.succ) (fun j => A j.succ) S' (insert x F)
      ((card_insert_le x F).trans (by omega))
      (fun j => (hS'sub j).trans (hSA j.succ)) hS' (fun j => hA j.succ)
      (fun i j hij => hreg i.succ j.succ hij)
      (fun i j hij => hden i.succ j.succ hij)
    refine ⟨Fin.cons x f, Fin.cons_injective_of_injective ?_ hf, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact (hfmem i).2 (mem_insert.mpr (Or.inl hi))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hxS, hxF⟩
      · exact ⟨hS'sub j (hfmem j).1, fun h => (hfmem j).2 (mem_insert_of_mem h)⟩
    · have hxf (j : Fin m) (hj : J.Adj 0 j.succ) : G.Adj x (f j) := by
        have h := (hfmem j).1
        simp only [S', ite_eq_left hj, mem_filter] at h
        exact h.2
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' hj => hxf j' hj) j
        exact fun hj => (J.irrefl hj).elim
      · refine Fin.cases (fun hj => (hxf i' hj.symm).symm) (fun j' hj => hfadj i' j' hj) j

private lemma isContained_of_uniform {V W : Type*} [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    {b e : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (he : 0 < e)
    (heM : 2 * (Fintype.card W + 1 : ℝ) * e ≤ b ^ Fintype.card W)
    (A : W → Finset V)
    (hA : ∀ i, 2 * (Fintype.card W + 1 : ℝ) < b ^ Fintype.card W * #(A i))
    (hreg : ∀ i j, H.Adj i j → G.IsUniform e (A i) (A j))
    (hden : ∀ i j, H.Adj i j → b + e ≤ G.edgeDensity (A i) (A j)) :
    H.IsContained G := by
  classical
  let q := (Fintype.equivFin W).symm
  obtain ⟨f, hf, -, hfadj⟩ := isContained_of_uniform_aux G (Fintype.card W)
    hb hb1 he heM (Fintype.card W) 0 (by omega) (H.comap q)
    (A ∘ q) (A ∘ q) ∅ (by simp) (fun _ => Subset.rfl)
    (by simp) (fun i => hA (q i))
    (fun i j hij => hreg (q i) (q j) hij)
    (fun i j hij => hden (q i) (q j) hij)
  refine ⟨⟨⟨f ∘ q.symm, ?_⟩, hf.comp q.symm.injective⟩⟩
  intro i j hij
  exact hfadj _ _ (by simpa using hij)

private lemma unreduced_subset {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) (e d : ℝ) :
    (univ ×ˢ univ).filter
        (fun xy : V × V => G.Adj xy.1 xy.2 ∧ ¬(G.regularityReduced P e d).Adj xy.1 xy.2) ⊆
      (P.nonUniforms G e).biUnion (fun UV => UV.1 ×ˢ UV.2) ∪
        P.parts.biUnion offDiag ∪
        (P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2) := by
  rintro ⟨x, y⟩ h
  obtain ⟨_, hxy, hnot⟩ := mem_filter.mp h
  let U := P.part x
  let T := P.part y
  have hU : U ∈ P.parts := P.part_mem.mpr (mem_univ x)
  have hT : T ∈ P.parts := P.part_mem.mpr (mem_univ y)
  have hx : x ∈ U := P.mem_part (mem_univ x)
  have hy : y ∈ T := P.mem_part (mem_univ y)
  by_cases hUT : U = T
  · apply mem_union_left
    apply mem_union_right
    apply mem_biUnion.mpr
    exact ⟨T, hT, mem_offDiag.mpr ⟨hUT ▸ hx, hy, hxy.ne⟩⟩
  by_cases hu : G.IsUniform e U T
  · have hd : G.edgeDensity U T < d := by
      by_contra! hd
      exact hnot ⟨hxy, U, hU, T, hT, hx, hy, hUT, hu, hd⟩
    apply mem_union_right
    exact mem_biUnion.mpr ⟨(U, T), (P.mk_mem_sparsePairs G U T d).mpr
      ⟨hU, hT, hUT, hd⟩, (G.mem_interedges_iff).mpr ⟨hx, hy, hxy⟩⟩
  · apply mem_union_left
    apply mem_union_left
    exact mem_biUnion.mpr ⟨(U, T), (P.mk_mem_nonUniforms G).mpr
      ⟨hU, hT, hUT, hu⟩, mem_product.mpr ⟨hx, hy⟩⟩

private lemma card_sub_regularityReduced_lt {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V))
    {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (heδ : e ≤ δ / 8)
    (hP : P.IsEquipartition) (hPu : P.IsUniform G e)
    (hPl : 4 / δ ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P e (δ / 4)).edgeFinset : ℝ) <
      δ * Fintype.card V ^ 2 := by
  -- Charge deletions to irregular pairs, edges within parts, or sparse pairs.
  let A := (P.nonUniforms G e).biUnion fun UV => UV.1 ×ˢ UV.2
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (δ / 4)).biUnion fun UV => G.interedges UV.1 UV.2
  have hh : 2 * (#G.edgeFinset - #(G.regularityReduced P e (δ / 4)).edgeFinset : ℝ)
      < 2 * δ * Fintype.card V ^ 2 := by
    calc
      _ = (#((univ ×ˢ univ).filter fun xy : V × V =>
          G.Adj xy.1 xy.2 ∧ ¬(G.regularityReduced P e (δ / 4)).Adj xy.1 xy.2) : ℝ) := by
        rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
        · norm_cast
          rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
        · gcongr with xy _
          exact fun hxy => regularityReduced_le hxy
      _ ≤ #(A ∪ B ∪ C) := by
        exact_mod_cast card_le_card (unreduced_subset G P e (δ / 4))
      _ ≤ #(A ∪ B) + #C := by exact_mod_cast card_union_le _ _
      _ ≤ #A + #B + #C := by gcongr; exact_mod_cast card_union_le _ _
      _ < 4 * e * Fintype.card V ^ 2 + #B + #C := by
        gcongr
        simpa using hP.sum_nonUniforms_lt univ_nonempty he hPu
      _ ≤ 4 * (δ / 8) * Fintype.card V ^ 2 +
          δ / 2 * Fintype.card V ^ 2 + 4 * (δ / 4) * Fintype.card V ^ 2 := by
        gcongr
        · simpa using hP.card_biUnion_offDiag_le hδ hPl
        · simpa using hP.card_interedges_sparsePairs_le (G := G) (ε := δ / 4) (by positivity)
      _ = _ := by ring
  linarith

private lemma uniform_and_dense_of_reduced_adj {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {e d : ℝ} {x y : V}
    (h : (G.regularityReduced P e d).Adj x y) :
    G.IsUniform e (P.part x) (P.part y) ∧
      d ≤ G.edgeDensity (P.part x) (P.part y) := by
  obtain ⟨_, U, hU, T, hT, hx, hy, _, hu, hd⟩ := h
  rw [P.part_eq_of_mem hU hx, P.part_eq_of_mem hT hy]
  exact ⟨hu, hd⟩

private lemma exists_cliqueFree_subgraph_of_free_of_colorable {W : Type*} [Finite W] (H : SimpleGraph W)
    {t : ℕ} (hc : H.Colorable t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type v) [Fintype V], N ≤ Fintype.card V →
      ∀ G : SimpleGraph V, H.Free G →
        ∃ F ≤ G, F.CliqueFree t ∧
          ((Nat.card G.edgeSet : ℝ) - Nat.card F.edgeSet) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  let : Fintype W := Fintype.ofFinite W
  classical
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let b := δ / 8
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by have := min_le_right ε 1; dsimp [b, δ]; linarith
  let M := Fintype.card W
  let e := min b (b ^ M / (2 * (M + 1 : ℝ)))
  have he : 0 < e := by dsimp [e]; positivity
  have heb : e ≤ b := min_le_left _ _
  have heM : 2 * (M + 1 : ℝ) * e ≤ b ^ M := by
    exact (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let l : ℕ := ⌈4 / δ⌉₊
  let T := SzemerediRegularity.bound e l
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (M + 1 : ℝ) / b ^ M)
  have hK' : 2 * (M + 1 : ℝ) < b ^ M * K :=
    (div_lt_iff₀' (pow_pos hb _)).mp hK
  refine ⟨max l (K * T), ?_⟩
  intro V _ hn G hG
  let n := Fintype.card V
  have hln : l ≤ n := (le_max_left _ _).trans hn
  have hKn : K * T ≤ n := (le_max_right _ _).trans hn
  have hl : 4 / δ ≤ (l : ℝ) := Nat.le_ceil _
  have hlpos : 0 < l := by
    exact_mod_cast (lt_of_lt_of_le (div_pos (by norm_num) hδ) hl)
  have hnpos : 0 < n := hlpos.trans_le hln
  let : Nonempty V := Fintype.card_pos_iff.mp hnpos
  obtain ⟨P, hP, hPl, hPT, hPu⟩ := szemeredi_regularity G he hln
  have hPpos : 0 < #P.parts := hlpos.trans_le hPl
  have hparts (U : Finset V) (hU : U ∈ P.parts) :
      2 * (M + 1 : ℝ) < b ^ M * #U := by
    have hKU : K ≤ #U := by
      apply le_trans ((Nat.le_div_iff_mul_le hPpos).mpr ?_) (hP.average_le_card_part hU)
      simpa using (Nat.mul_le_mul_left K hPT).trans hKn
    exact hK'.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hKU) (pow_pos hb M).le)
  let F := G.regularityReduced P e (δ / 4)
  have hF : F.CliqueFree t := by
    -- A clique in the reduced graph would supply parts for an embedding of H.
    by_contra hF
    obtain ⟨q⟩ := (not_cliqueFree_iff_top_isContained t).mp hF
    obtain ⟨c⟩ := hc
    let A : W → Finset V := fun i => P.part (q (c i))
    apply hG
    apply isContained_of_uniform G H hb hb1 he heM A
    · intro i
      exact hparts _ (P.part_mem.mpr (mem_univ _))
    · intro i j hij
      exact (uniform_and_dense_of_reduced_adj G P (q.toHom.map_adj (c.map_adj hij))).1
    · intro i j hij
      have h := (uniform_and_dense_of_reduced_adj G P (q.toHom.map_adj (c.map_adj hij))).2
      have hbe : b + e ≤ δ / 4 := by dsimp [b] at heb ⊢; linarith
      exact hbe.trans h
  refine ⟨F, regularityReduced_le, hF, ?_⟩
  have hbound := card_sub_regularityReduced_lt G P he hδ heb hP hPu
    (hl.trans (by exact_mod_cast hPl))
  have hbound' : (#G.edgeFinset - #F.edgeFinset : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    exact hbound.le
  have hbound'' := hbound'.trans (mul_le_mul_of_nonneg_right (min_le_left ε 1) (sq_nonneg _))
  simpa only [Nat.card_eq_fintype_card, card_edgeSet] using hbound''

/-- For a finite graph `H` of chromatic number `r + 1` and every `ε > 0`, every sufficiently
large `H`-free graph `G` has a spanning subgraph `F` with no `(r + 1)`-cliques. The number of
edges deleted is at most `ε` times the square of the vertex count. -/
public theorem exists_cliqueFree_subgraph_of_free {W : Type*} [Finite W] (H : SimpleGraph W)
    {r : ℕ} (hH : H.chromaticNumber = (r : ℕ∞) + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type v) [Fintype V], N ≤ Fintype.card V →
      ∀ G : SimpleGraph V, H.Free G →
        ∃ F ≤ G, F.CliqueFree (r + 1) ∧
          ((Nat.card G.edgeSet : ℝ) - Nat.card F.edgeSet) ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
  exists_cliqueFree_subgraph_of_free_of_colorable H
    (chromaticNumber_eq_iff_colorable_not_colorable.mp hH).1 hε

end SimpleGraph
