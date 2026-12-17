/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-! # Minimum-rank positive semidefinite completion of two overlapping blocks

Realize both blocks as Gram matrices in the same Euclidean space of the larger block rank.
The overlap Gram matrices coincide, so an isometry aligns the shared vectors, even when they
are dependent or zero. Joining the two vector families now fills the unspecified corner.
-/

public section

open Module LinearMap InnerProductSpace
open scoped MatrixOrder

namespace Matrix
namespace TwoClique

private abbrev Eucl (r : ℕ) := EuclideanSpace ℝ (Fin r)

private lemma realize {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (r : ℕ) (hr : A.rank ≤ r) : ∃ f : ι → Eucl r, gram ℝ f = A := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change A = Sᴴ * S at hS
  let F := S.toEuclideanLin
  let V := LinearMap.range F
  let b := EuclideanSpace.basisFun ι ℝ
  let col (i : ι) : V := ⟨F (b i), LinearMap.mem_range_self F _⟩
  have dim : finrank ℝ V ≤ r := by
    have eq : S.rank = finrank ℝ V := S.rank_eq_finrank_range_toLin b.toBasis b.toBasis
    rw [← eq, ← S.rank_conjTranspose_mul_self, ← hS]; exact hr
  let pad : Eucl (finrank ℝ V) →ₗᵢ[ℝ] Eucl r := LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    ⟨Fin.castLE dim, Fin.castLE_injective dim⟩
  let e := pad.comp (stdOrthonormalBasis ℝ V).repr.toLinearIsometry
  refine ⟨fun i ↦ e (col i), ?_⟩
  ext i j : 1; rw [gram_apply, e.inner_map_map, hS]
  change inner ℝ (F (b i)) (F (b j)) = _
  have hc (i : ι) : F (b i) = WithLp.toLp 2 (Sᵀ i) := by
    ext j; simp [F, b, toLpLin_apply, EuclideanSpace.basisFun_apply, transpose_apply]
  rw [hc, hc]; exact inner_matrix_col_col S S i j

private lemma align {ι : Type*} [Finite ι] {r : ℕ} (f g : ι → Eucl r)
    (h : gram ℝ f = gram ℝ g) : ∃ U : Eucl r →ₗᵢ[ℝ] Eucl r, ∀ i, U (f i) = g i := by
  classical
  let := Fintype.ofFinite ι
  let F := Fintype.linearCombination ℝ f
  let G := Fintype.linearCombination ℝ g
  have pair (u v : ι → ℝ) : inner ℝ (F u) (F v) = inner ℝ (G u) (G v) := by
    change inner ℝ (∑ i, u i • f i) (∑ i, v i • f i) = inner ℝ (∑ i, u i • g i) (∑ i, v i • g i)
    rw [← star_dotProduct_gram_mulVec, ← star_dotProduct_gram_mulVec, h]
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have fs (y : LinearMap.range F) : F (s y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let T : LinearMap.range F →ₗ[ℝ] Eucl r := G.comp s
  let L : LinearMap.range F →ₗᵢ[ℝ] Eucl r := T.isometryOfInner (fun x y ↦ by
    change inner ℝ (G (s x)) (G (s y)) = inner ℝ x.val y.val; rw [← pair, fs, fs])
  have compatible (x y : ι → ℝ) (e : F x = F y) : G x = G y := by
    apply sub_eq_zero.mp; rw [← map_sub, ← inner_self_eq_zero (𝕜 := ℝ), ← pair, map_sub, e]
    simp
  refine ⟨L.extend, fun i ↦ ?_⟩
  let c : ι → ℝ := Pi.single i 1
  have hf : F c = f i := by simp [F, c]
  have hg : G c = g i := by simp [G, c]
  have ev := L.extend_apply (F.rangeRestrict c)
  change L.extend (F c) = G (s (F.rangeRestrict c)) at ev
  exact hf ▸ hg ▸ ev.trans (compatible _ _ (fs _))

private lemma bounded {ι : Type*} [Fintype ι] {r : ℕ} (f : ι → Eucl r) :
    (gram ℝ f).rank ≤ r := by
  let V : Matrix (Fin r) ι ℝ := of fun i j ↦ f j i
  have e : gram ℝ f = Vᴴ * V := gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin r) ℝ) f
  rw [e, rank_conjTranspose_mul_self]; simpa using V.rank_le_card_height

end TwoClique

/-- **Minimum rank for a positive semidefinite completion of two overlapping blocks.**
Suppose that real positive semidefinite principal blocks $L$ on $I\sqcup S$ and $R$ on
$S\sqcup J$ agree on $S$. Among the positive semidefinite matrices on $I\sqcup S\sqcup J$
with these prescribed principal blocks, the least attainable rank is
$\max(\operatorname{rank}L,\operatorname{rank}R)$. The cross entries between $I$ and $J$
are free, not prescribed to be zero. The overlap block may be singular or zero.

Source: X. Jiang, Y. Sun, M. S. Andersen and L. Vandenberghe, *Minimum-rank positive semidefinite
matrix completion with chordal patterns and applications to semidefinite relaxations*, Applied
Set-Valued Analysis and Optimization 5 (2023), 265–283, §3.2, p. 271,
doi:10.23952/asvao.5.2023.2.10 (https://asvao.biemdas.com/issues/ASVAO2023-2-10.pdf), for the
real two-block minimum and alignment of Gram factors. Empty index sets are included here. -/
theorem isLeast_rank_posSemidef_two_cliques {I S J : Type*} [Fintype I] [Fintype S] [Fintype J]
    (L : Matrix (I ⊕ S) (I ⊕ S) ℝ) (R : Matrix (S ⊕ J) (S ⊕ J) ℝ)
    (hL : L.PosSemidef) (hR : R.PosSemidef) (hS : L.toBlocks₂₂ = R.toBlocks₁₁) :
    IsLeast {d | ∃ M : Matrix (I ⊕ S ⊕ J) (I ⊕ S ⊕ J) ℝ, M.PosSemidef ∧
      M.submatrix (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
        (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) = L ∧ M.toBlocks₂₂ = R ∧ M.rank = d}
      (max L.rank R.rank) := by
  classical
  let incl : I ⊕ S → I ⊕ S ⊕ J := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have lower (M : Matrix (I ⊕ S ⊕ J) (I ⊕ S ⊕ J) ℝ) (hl : M.submatrix incl incl = L)
      (hr : M.toBlocks₂₂ = R) : max L.rank R.rank ≤ M.rank :=
    max_le (hl ▸ M.rank_submatrix_le incl incl) (hr ▸ M.rank_submatrix_le Sum.inr Sum.inr)
  let r := max L.rank R.rank
  obtain ⟨f, hf⟩ := TwoClique.realize L hL r (le_max_left ..)
  obtain ⟨g, hg⟩ := TwoClique.realize R hR r (le_max_right ..)
  have agree : gram ℝ (f ∘ Sum.inr) = gram ℝ (g ∘ Sum.inl) := by
    ext i j : 1
    exact (congrArg (fun N ↦ N (Sum.inr i) (Sum.inr j)) hf).trans
      ((congrFun (congrFun hS i) j).trans (congrArg (fun N ↦ N (Sum.inl i) (Sum.inl j)) hg).symm)
  obtain ⟨U, hu⟩ := TwoClique.align _ _ agree
  let v : I ⊕ S ⊕ J → TwoClique.Eucl r := Sum.elim (fun i ↦ U (f (Sum.inl i))) g
  have vl (i : I ⊕ S) : v (incl i) = U (f i) := by cases i <;> first | rfl | exact (hu _).symm
  have hl : (gram ℝ v).submatrix incl incl = L := by
    ext i j : 1; change inner ℝ (v (incl i)) (v (incl j)) = L i j
    rw [vl, vl, U.inner_map_map]; exact congrFun (congrFun hf i) j
  have hr : (gram ℝ v).toBlocks₂₂ = R := hg
  exact ⟨⟨gram ℝ v, posSemidef_gram ℝ v, hl, hr,
    le_antisymm (TwoClique.bounded v) (lower _ hl hr)⟩,
    by rintro d ⟨M, _, hm, hn, rfl⟩; exact lower M hm hn⟩

end Matrix
