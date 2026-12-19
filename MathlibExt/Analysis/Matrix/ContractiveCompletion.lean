/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import MathlibExt.LinearAlgebra.Matrix.GramIsometry

/-!
# Parrott's one-corner contractive completion theorem

A block row and a block column of norm at most one, agreeing at their common corner, extend to a
contraction. We use Gram matrices of the two defect operators; neither one has to be invertible.
-/

namespace Matrix
namespace ContractiveCompletion

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Submodule

private lemma norm_iff_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℂ) : ‖A‖ ≤ 1 ↔ Aᴴ * A ≤ 1 := by
  have p := (posSemidef_conjTranspose_mul_self A).nonneg
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ p, l2_opNorm_conjTranspose_mul_self]
  constructor <;> intro h <;> nlinarith [norm_nonneg A, sq_nonneg (‖A‖ - 1)]

private lemma row_gram {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (A : Matrix κ ι ℂ) (B : Matrix ν ι ℂ) :
    (fromRows A B)ᴴ * fromRows A B = Aᴴ * A + Bᴴ * B := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

-- Equal column Grams give a contraction matching the columns, even in different ambient spaces.
private lemma match_columns {ι κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (A : Matrix κ ι ℂ) (B : Matrix ν ι ℂ) (eq : Aᴴ * A = Bᴴ * B) :
    ∃ K : Matrix ν κ ℂ, ‖K‖ ≤ 1 ∧ K * A = B := by
  classical
  let u (j : ι) := WithLp.toLp 2 (A.col j)
  let v (j : ι) := WithLp.toLp 2 (B.col j)
  have g : gram ℂ u = gram ℂ v := by
    ext i j; change inner ℂ (u i) (u j) = inner ℂ (v i) (v j)
    simp only [u, v, EuclideanSpace.inner_toLp_toLp]
    rw [dotProduct_comm (A.col j), dotProduct_comm (B.col j)]
    exact congrFun (congrFun eq i) j
  obtain ⟨e, he⟩ := (gram_eq_iff_exists_linearIsometryEquiv_span u v).mp g
  let S := span ℂ (Set.range u)
  let T := span ℂ (Set.range v)
  let F := (T.subtypeL.comp e.toLinearIsometry.toContinuousLinearMap).comp
    S.orthogonalProjectionOnto
  let L := (toEuclideanLin (𝕜 := ℂ) (m := ν) (n := κ)).trans LinearMap.toContinuousLinearMap
  let K := L.symm F
  have kF : L K = F := L.apply_symm_apply F
  refine ⟨K, ?_, ?_⟩
  · change ‖L K‖ ≤ 1; rw [kF]
    apply F.opNorm_le_bound zero_le_one; intro x
    change ‖e (S.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [e.norm_map, one_mul]; exact S.norm_orthogonalProjectionOnto_apply_le x
  · ext a j
    let uj : S := ⟨u j, subset_span (Set.mem_range_self j)⟩
    have hF : F (u j) = v j := by
      change (e (S.orthogonalProjectionOnto (uj : EuclideanSpace ℂ κ)) : EuclideanSpace ℂ ν) = v j
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]; exact he j
    have h := congrArg (fun f : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ν ↦ f (u j)) kF
    rw [hF] at h
    exact congrArg (fun x : EuclideanSpace ℂ ν ↦ x a) h

-- Left multiplication by a contraction decreases every column Gram in the Loewner order.
private lemma gram_mul_le {ι κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (K : Matrix ν κ ℂ) (X : Matrix κ ι ℂ) (hk : ‖K‖ ≤ 1) :
    (K * X)ᴴ * (K * X) ≤ Xᴴ * X := by
  have h : (1 - Kᴴ * K).PosSemidef := nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr ((norm_iff_gram K).mp hk))
  have p := h.conjTranspose_mul_mul_same X
  apply sub_nonneg.mp
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc]
    using p.nonneg

private lemma gram_comp {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    (Z : Matrix μ κ ℂ) (J : Matrix κ ι ℂ) :
    (Z * J)ᴴ * (Z * J) = Jᴴ * (Zᴴ * Z) * J := by
  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

end ContractiveCompletion

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder in
open ContractiveCompletion in
/-- **Parrott's contractive completion theorem.** Three complex rectangular blocks $A,B,C$ have
a fourth block $X$ making the full matrix a contraction precisely when both the top row $[A\ B]$
and the left column $[A;C]$ are contractions. The norms are Euclidean operator norms.

Source: R. Gupta, *The Carathéodory-Fejér Interpolation Problems and the von-Neumann Inequality*,
IISc dissertation (2015), [Theorem 1.9, p. 7](https://arxiv.org/pdf/1508.07199v2#page=19).
Gupta states existence for Hilbert spaces with the upper-right block missing and credits Parrott
(original not read). The relocation to the lower-right corner and the necessity direction are
proved here. -/
public theorem exists_contractive_fromBlocks_iff {ι κ μ ν : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype ν] [DecidableEq ι] [DecidableEq μ]
    (A : Matrix κ ι ℂ) (B : Matrix κ μ ℂ) (C : Matrix ν ι ℂ) :
    (∃ X : Matrix ν μ ℂ, ‖fromBlocks A B C X‖ ≤ 1) ↔
      ‖fromCols A B‖ ≤ 1 ∧ ‖fromRows A C‖ ≤ 1 := by
  classical
  let R := fromCols A B
  let J : Matrix (ι ⊕ μ) ι ℂ := fromRows 1 0
  have jg : Jᴴ * J = 1 := by simp [J, row_gram]
  have jn : ‖J‖ ≤ 1 := (norm_iff_gram J).mpr jg.le
  constructor
  · rintro ⟨X, hx⟩
    let G := fromCols C X
    change ‖fromRows R G‖ ≤ 1 at hx
    have h := (norm_iff_gram _).mp hx
    rw [row_gram] at h
    refine ⟨(norm_iff_gram R).mpr ((le_add_of_nonneg_right
      (posSemidef_conjTranspose_mul_self G).nonneg).trans h), ?_⟩
    have proj : fromBlocks A B C X * J = fromRows A C := by
      simp [J, fromBlocks_mul_fromRows]
    rw [← proj]; exact (l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right hx (norm_nonneg J)).trans (by rwa [one_mul]))
  · rintro ⟨hr, hc⟩
    let D := CFC.sqrt (1 - Rᴴ * R)
    have dg : Dᴴ * D = 1 - Rᴴ * R := by
      rw [show Dᴴ = D from (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
      exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr ((norm_iff_gram R).mp hr))
    let E := CFC.sqrt (1 - (fromRows A C)ᴴ * fromRows A C)
    have eg : Eᴴ * E = 1 - (fromRows A C)ᴴ * fromRows A C := by
      rw [show Eᴴ = E from (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
      exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr ((norm_iff_gram _).mp hc))
    have rj : R * J = A := by simp [R, J, fromCols_mul_fromRows]
    -- On the common input summand both Grams are `1 - Aᴴ * A`. Matching these columns imposes
    -- the prescribed lower-left block without dividing by a possibly singular defect.
    have common : (D * J)ᴴ * (D * J) = (fromRows C E)ᴴ * fromRows C E := by
      rw [gram_comp D J, dg, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, jg,
        ← gram_comp R J, rj, row_gram, eg, row_gram]; abel
    obtain ⟨K, hk, match'⟩ := match_columns (D * J) (fromRows C E) common
    let Y := (K * D).toRows₁
    have matchY : Y.toCols₁ = C := by
      have a := congrArg toRows₁ match'; rw [← Matrix.mul_assoc] at a
      change (K * D * J).toRows₁ = C at a
      have first (Z : Matrix (ν ⊕ ι) (ι ⊕ μ) ℂ) : Z * J = Z.toCols₁ := by
        calc Z * J = fromCols Z.toCols₁ Z.toCols₂ * J := by rw [fromCols_toCols]
             _ = _ := by rw [show J = fromRows 1 0 from rfl, fromCols_mul_fromRows]; simp
      rw [first] at a
      exact a
    refine ⟨Y.toCols₂, ?_⟩
    have gK := gram_mul_le K D hk
    have gY : Yᴴ * Y ≤ (K * D)ᴴ * (K * D) := by
      conv_rhs => rw [← fromRows_toRows (K * D), row_gram]
      exact le_add_of_nonneg_right (posSemidef_conjTranspose_mul_self _).nonneg
    have rep : fromBlocks A B C Y.toCols₂ = fromRows R Y := by
      rw [← matchY, ← fromRows_fromCols_eq_fromBlocks, fromCols_toCols]
    rw [rep, norm_iff_gram, row_gram]
    calc _ ≤ Rᴴ * R + Dᴴ * D := add_le_add_right (gY.trans gK) _
         _ = 1 := by rw [dg]; abel

end Matrix
