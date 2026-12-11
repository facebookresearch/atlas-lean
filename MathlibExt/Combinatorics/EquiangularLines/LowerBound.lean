/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.GraphSpectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real

/-!
# The lower-bound construction

Let $\mu > 0$ and let $H$ be a graph on $k$ vertices with spectral radius $\mu$. For $d \ge 1$,
the disjoint union of $\lfloor (d-1)/(k-1) \rfloor$ copies of $H$ and enough isolated vertices
to reach $(d - 1) + \lfloor (d-1)/(k-1) \rfloor$ vertices has a positive semidefinite matrix
$\mu I - A_G + J/2$ of rank at most $d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Proposition 3.2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

section Construction

variable {k : ℕ}

/-- Adjacency of `copies H q m`: two vertices are adjacent when they lie in the same copy of
`H` and are adjacent in `H`. -/
private def copiesAdj (H : SimpleGraph (Fin k)) (q m : ℕ) :
    (Fin q × Fin k) ⊕ Fin m → (Fin q × Fin k) ⊕ Fin m → Prop
  | .inl a, .inl b => a.1 = b.1 ∧ H.Adj a.2 b.2
  | _, _ => False

/-- The disjoint union of `q` copies of `H` and `m` isolated vertices. -/
private def copies (H : SimpleGraph (Fin k)) (q m : ℕ) :
    SimpleGraph ((Fin q × Fin k) ⊕ Fin m) where
  Adj := copiesAdj H q m
  symm := ⟨by rintro (a | a) (b | b) h <;> simp_all [copiesAdj, H.adj_comm]⟩
  loopless := ⟨by rintro (a | a) h <;> simp_all [copiesAdj]⟩

@[simp] private lemma copies_adj_inl_inl (H : SimpleGraph (Fin k)) (q m : ℕ)
    (a b : Fin q × Fin k) :
    (copies H q m).Adj (.inl a) (.inl b) ↔ a.1 = b.1 ∧ H.Adj a.2 b.2 := Iff.rfl

@[simp] private lemma copies_not_adj_inr (H : SimpleGraph (Fin k)) (q m : ℕ)
    (u : (Fin q × Fin k) ⊕ Fin m) (j : Fin m) : ¬ (copies H q m).Adj (.inr j) u := by
  cases u <;> exact id

@[simp] private lemma copies_not_adj_inr' (H : SimpleGraph (Fin k)) (q m : ℕ)
    (u : (Fin q × Fin k) ⊕ Fin m) (j : Fin m) : ¬ (copies H q m).Adj u (.inr j) := by
  cases u <;> exact id

private lemma copies_mulVec_inl (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (q m : ℕ)
    [DecidableRel (copies H q m).Adj] (v : (Fin q × Fin k) ⊕ Fin m → ℝ) (c : Fin q)
    (i : Fin k) :
    ((copies H q m).adjMatrix ℝ *ᵥ v) (.inl (c, i)) =
      (H.adjMatrix ℝ *ᵥ fun j => v (.inl (c, j))) i := by
  simp [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_and]

private lemma copies_mulVec_inr (H : SimpleGraph (Fin k)) (q m : ℕ)
    [DecidableRel (copies H q m).Adj] (v : (Fin q × Fin k) ⊕ Fin m → ℝ) (j : Fin m) :
    ((copies H q m).adjMatrix ℝ *ᵥ v) (.inr j) = 0 := by
  simp [mulVec, dotProduct, SimpleGraph.adjMatrix_apply]

/-- Subadditivity of the rank of real square matrices. -/
private lemma rank_add_le' {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The quadratic form of `μ I - A_G` is nonnegative when `μ` bounds each copy of `H`. -/
private lemma copies_quad_nonneg (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] {μ : ℝ}
    (hμ : 0 ≤ μ) (hH : ∀ y : Fin k → ℝ, adjQuad H y ≤ μ * (y ⬝ᵥ y)) (q m : ℕ)
    [DecidableRel (copies H q m).Adj] (v : (Fin q × Fin k) ⊕ Fin m → ℝ) :
    0 ≤ v ⬝ᵥ ((μ • (1 : Matrix _ _ ℝ) - (copies H q m).adjMatrix ℝ) *ᵥ v) := by
  have h1 : v ⬝ᵥ ((copies H q m).adjMatrix ℝ *ᵥ v) =
      ∑ c, adjQuad H fun j => v (.inl (c, j)) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, copies_mulVec_inl,
      copies_mulVec_inr, mul_zero, Finset.sum_const_zero, add_zero, adjQuad]
  have h2 : v ⬝ᵥ v = ∑ c, ((fun j => v (.inl (c, j))) ⬝ᵥ fun j => v (.inl (c, j))) +
      ∑ j, v (.inr j) * v (.inr j) := by
    simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, h1, h2,
    smul_eq_mul, mul_add, Finset.mul_sum]
  have h3 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
    hH fun j => v (.inl (c, j))
  have h4 : 0 ≤ μ * ∑ j, v (.inr j) * v (.inr j) :=
    mul_nonneg hμ (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  linarith

end Construction

/-- **Lower-bound graphs.** Let $\mu > 0$, let $H$ be a simple graph on $k$ vertices whose
adjacency matrix has spectral radius $\mu$, and let $d \ge 1$. There is a finite simple graph $G$
on $(d - 1) + \lfloor (d-1)/(k-1) \rfloor$ vertices whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Proposition 3.2. -/
theorem exists_graph_gramForm_of_spectralRadius {μ : ℝ} (hμ : 0 < μ) {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hH : spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = (d - 1) + (d - 1) / (k - 1) ∧ (gramForm G μ).PosSemidef ∧
        (gramForm G μ).rank ≤ d := by
  classical
  have hμH : topEig H Set.univ = μ := by
    rw [spectralRadius_adjMatrix H] at hH
    exact (ENNReal.ofReal_eq_ofReal_iff (topEig_nonneg H _) hμ.le).mp hH
  set q := (d - 1) / (k - 1) with hq
  set m := (d - 1) - (k - 1) * q with hm
  have hquad : ∀ y : Fin k → ℝ, adjQuad H y ≤ μ * (y ⬝ᵥ y) := fun y => by
    simpa [hμH] using
      adjQuad_le_topEig H (S := Set.univ) (x := y) fun v hv => absurd (Set.mem_univ v) hv
  have hcard : Fintype.card ((Fin q × Fin k) ⊕ Fin m) = (d - 1) + q := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : q * (k - 1) ≤ d - 1 := Nat.div_mul_le_self _ _
    rcases k with _ | k
    · simp [hq, hm]
    · simp only [Nat.add_sub_cancel] at h1 hm ⊢
      rw [hm, mul_add, mul_one, Nat.mul_comm k q]
      generalize q * k = a at h1 ⊢
      omega
  let G := copies H q m
  let M : Matrix ((Fin q × Fin k) ⊕ Fin m) ((Fin q × Fin k) ⊕ Fin m) ℝ :=
    μ • (1 : Matrix _ _ ℝ) - G.adjMatrix ℝ
  have hMh : M.IsHermitian := by
    simp [M, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      SimpleGraph.transpose_adjMatrix]
  have hMpsd : M.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hMh fun v => by
    simpa [M] using copies_quad_nonneg H hμ.le hquad q m v
  have hJ : (1 / 2 : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) :
      Matrix ((Fin q × Fin k) ⊕ Fin m) ((Fin q × Fin k) ⊕ Fin m) ℝ) =
      vecMulVec (fun _ => 1 / 2) 1 := by
    ext; simp [vecMulVec]
  have hJpsd : (Matrix.of fun _ _ => (1 : ℝ) :
      Matrix ((Fin q × Fin k) ⊕ Fin m) ((Fin q × Fin k) ⊕ Fin m) ℝ).PosSemidef := by
    have : (Matrix.of fun _ _ => (1 : ℝ) :
        Matrix ((Fin q × Fin k) ⊕ Fin m) ((Fin q × Fin k) ⊕ Fin m) ℝ) = vecMulVec 1 (star 1) := by
      ext; simp [vecMulVec]
    rw [this]
    exact posSemidef_vecMulVec_self_star 1
  have hMrank : M.rank ≤ d - 1 := by
    rcases Nat.eq_zero_or_pos q with h0 | hqpos
    · have := M.rank_le_card_width
      omega
    have hk : 2 ≤ k := by
      by_contra hk
      have : k - 1 = 0 := by omega
      rw [hq, this, Nat.div_zero] at hqpos
      exact lt_irrefl 0 hqpos
    obtain ⟨x, hxS, -, hx1, hxq⟩ :=
      exists_nonneg_eq_topEig H (S := Set.univ) ⟨⟨0, by omega⟩, trivial⟩
    have heig := mulVec_eq_topEig_smul H hxS (by rw [hx1, mul_one, hxq])
    rw [hμH] at heig
    obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      simp [dotProduct, h] at hx1
    let B : Matrix ((Fin q × Fin k) ⊕ Fin m) (Fin q) ℝ :=
      Matrix.of fun u c => Sum.elim (fun p => if p.1 = c then x p.2 else 0) 0 u
    have hMB : M * B = 0 := by
      ext u c
      have : (M * B) u c = (M *ᵥ fun w => B w c) u := rfl
      rw [this]
      simp only [M, G, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply]
      rcases u with ⟨c', i⟩ | j
      · rw [copies_mulVec_inl]
        by_cases hc : c' = c
        · subst hc
          simp [B, heig]
        · simp [B, hc]
      · rw [copies_mulVec_inr]
        simp [B]
    have hB : q ≤ B.rank := by
      have := rank_submatrix_le B (fun c => Sum.inl (c, j0)) id
      have hsub : B.submatrix (fun c => Sum.inl (c, j0)) id = diagonal fun _ => x j0 := by
        ext c c'
        simp [B, diagonal, eq_comm]
      rw [hsub, rank_diagonal] at this
      simpa [hj0] using this
    have := rank_add_rank_le_card_of_mul_eq_zero hMB
    omega
  refine ⟨(Fin q × Fin k) ⊕ Fin m, inferInstance, inferInstance, G, inferInstance, hcard, ?_, ?_⟩
  · exact hMpsd.add (hJpsd.smul (by norm_num))
  · calc (gramForm G μ).rank ≤ M.rank + ((1 / 2 : ℝ) • (Matrix.of fun _ _ => (1 : ℝ) :
          Matrix ((Fin q × Fin k) ⊕ Fin m) ((Fin q × Fin k) ⊕ Fin m) ℝ)).rank :=
          rank_add_le' _ _
      _ ≤ (d - 1) + 1 := by
          rw [hJ]
          exact add_le_add hMrank (rank_vecMulVec_le _ _)
      _ = d := by omega

end MathlibExt.Combinatorics.EquiangularLines
