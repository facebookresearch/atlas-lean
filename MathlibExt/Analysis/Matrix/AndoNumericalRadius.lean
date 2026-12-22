/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
import MathlibExt.Analysis.InnerProductSpace.GramEquivalence
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Basis

/-!
# Ando's positive block completion for the numerical radius

The dual test matrices are positive with equal diagonal blocks. Equal Gram matrices give a
unitary between their two families of Gram vectors. Diagonalizing that unitary decomposes the
test into vectors whose two components differ only by a phase.
-/

namespace Matrix
namespace Ando

open MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate InnerProductSpace

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev block {ι : Type*} [DecidableEq ι] (A H : M ι) := fromBlocks (1 + H) A Aᴴ (1 - H)
private abbrev q {ι : Type*} [Fintype ι] (A : M ι) (x : ι → ℂ) := star x ⬝ᵥ (A *ᵥ x)
private abbrev pair {ι : Type*} (x : ι → ℂ) (t : ℂ) := Sum.elim x (t • x)

private lemma norm_q {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι) (x : ι → ℂ) :
    ‖q A x‖ = ‖inner ℂ (toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 x)) (WithLp.toLp 2 x)‖ := by
  rw [norm_inner_symm, toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

private lemma radius_test {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι) :
    numericalRadius (toEuclideanCLM (𝕜 := ℂ) A) ≤ 1 ↔
      ∀ x : ι → ℂ, ‖q A x‖ ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
  let F := toEuclideanCLM (𝕜 := ℂ) A
  constructor
  · intro h x
    by_cases hx : x = 0
    · subst x; simp [q]
    let v := WithLp.toLp 2 x
    have hv : v ≠ 0 := by simpa [v] using hx
    have b := (le_numericalRadius (T := F) (norm_normalize hv)).trans h
    rw [quadForm_scale, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at b
    rw [norm_q]; change ‖inner ℂ (F v) v‖ ≤ ‖v‖ ^ 2
    have pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
    apply (div_le_one pos).mp; simpa only [div_eq_inv_mul] using b
  · intro h; apply numericalRadius_le zero_le_one; intro v hv
    simpa only [norm_q, WithLp.toLp_ofLp, hv, one_pow] using h v.ofLp

private lemma quad_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (A H : M ι) (x : ι → ℂ)
    (t : ℂ) (ht : ‖t‖ = 1) :
    (q (block A H) (pair x t)).re = 2 * (‖WithLp.toLp 2 x‖ ^ 2 + (t * q A x).re) := by
  have tt : star t * t = 1 := by
    simp [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ht]
  have norm : star x ⬝ᵥ x = (‖WithLp.toLp 2 x‖ : ℂ) ^ 2 := by
    simpa only [EuclideanSpace.inner_toLp_toLp, RCLike.ofReal_eq_complex_ofReal,
      dotProduct_comm] using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x)
  have adj : q Aᴴ x = star (q A x) := by
    symm; change star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ Aᴴ *ᵥ x
    rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
  have sp : star (pair x t) = Sum.elim (star x) (star t • star x) := by
    funext i; cases i <;> simp [pair]
  have e : q (block A H) (pair x t) =
      2 * (star x ⬝ᵥ x) + (t * q A x + star (t * q A x)) := by
    simp only [q, block, sp, fromBlocks_mulVec, pair, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, one_mulVec, mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    dsimp only [q] at adj
    rw [adj, star_mul]; linear_combination (star x ⬝ᵥ x - star x ⬝ᵥ (H *ᵥ x)) * tt
  rw [e, norm]; simp [RCLike.star_def, Complex.add_re, ← Complex.ofReal_pow]; ring

private lemma pairs_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A H : M ι) :
    numericalRadius (toEuclideanCLM (𝕜 := ℂ) A) ≤ 1 ↔
      ∀ x t, ‖t‖ = 1 → 0 ≤ (q (block A H) (pair x t)).re := by
  rw [radius_test]; constructor
  · intro h x t ht; rw [quad_pair _ _ _ _ ht]
    have b := (abs_le.mp (Complex.abs_re_le_norm (t * q A x))).1
    rw [norm_mul, ht, one_mul] at b; linarith [h x]
  · intro h x
    by_cases he : q A x = 0
    · simp [he]
    let t : ℂ := -(‖q A x‖ : ℂ) / q A x
    have ht : ‖t‖ = 1 := by simp [t, norm_ne_zero_iff.mpr he]
    have b := h x t ht; rw [quad_pair _ _ _ _ ht, div_mul_cancel₀ _ he] at b
    simp only [Complex.neg_re, Complex.ofReal_re] at b; linarith

-- Equal diagonal blocks mean equal Gram matrices for the two column families of a square root.
private lemma gram_unitary {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (X Y : Matrix κ ι ℂ) (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U : unitaryGroup κ ℂ, U.val * X = Y := by
  classical
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let v (i : Fin (Fintype.card ι)) := WithLp.toLp 2 (X.col (e i))
  let w (i : Fin (Fintype.card ι)) := WithLp.toLp 2 (Y.col (e i))
  have gram (Z : Matrix κ ι ℂ) (i j : ι) :
      inner ℂ (WithLp.toLp 2 (Z.col i)) (WithLp.toLp 2 (Z.col j)) = (Zᴴ * Z) i j := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  obtain ⟨L, eq⟩ := LinearIsometryEquiv.exists_apply_eq_of_inner_eq v w (fun i j ↦ by
    simp only [v, w, gram, h])
  let b := EuclideanSpace.basisFun κ ℂ
  let U : unitaryGroup κ ℂ := ⟨L.toMatrix b.toBasis b.toBasis, L.toMatrix_mem_unitaryGroup b b⟩
  refine ⟨U, ?_⟩; ext i j
  have col := L.toLinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (v (e.symm j))
  change U.val *ᵥ (v (e.symm j)).ofLp = (L (v (e.symm j))).ofLp at col
  rw [eq] at col
  have k := congrFun col i
  change (U.val *ᵥ X.col j) i = Y.col j i
  simpa only [v, w, Equiv.apply_symm_apply, WithLp.ofLp_toLp] using k

private lemma trace_gram {κ ι : Type*} [Fintype κ] [Fintype ι] (G : M ι) (B : Matrix κ ι ℂ) :
    (G * (Bᴴ * B)).trace = ∑ j, q G (star (B j)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm]
  apply Finset.sum_congr rfl; intro j _
  change (B * (G * Bᴴ)) j j = _
  rw [← Matrix.mul_assoc]; change (B j ᵥ* G) ⬝ᵥ star (B j) = _
  simp only [q, star_star, dotProduct_mulVec]

private lemma balanced_positive {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι)
    (test : ∀ x t, ‖t‖ = 1 → 0 ≤ (q (block A 0) (pair x t)).re)
    (B : M (ι ⊕ ι)) (pos : B.PosSemidef) (bal : B.toBlocks₁₁ = B.toBlocks₂₂) :
    0 ≤ ((block A 0 * B).trace).re := by
  classical
  let T := CFC.sqrt B
  have sa : Tᴴ = T := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hT : B = Tᴴ * T := by rw [sa]; exact (CFC.sqrt_mul_sqrt_self _ pos.nonneg).symm
  let X := T.submatrix id Sum.inl
  let Y := T.submatrix id Sum.inr
  have g : Xᴴ * X = Yᴴ * Y := by
    rw [hT] at bal; exact bal
  obtain ⟨U, hu⟩ := gram_unitary X Y g
  obtain ⟨P, p, d, diag⟩ :=
    exists_unitary_diagonal_of_isStarNormal (isStarNormal_of_mem_unitary U.prop)
  have pp : P * Pᴴ = 1 := mem_unitaryGroup_iff.mp p
  have norm (j) : ‖d j‖ = 1 := by
    let V : unitaryGroup _ ℂ := ⟨P, p⟩
    have dU : diagonal d ∈ unitaryGroup _ ℂ := by rw [← diag]; exact (star V * U * V).prop
    have a := congrFun (congrFun (mem_unitaryGroup_iff'.mp dU) j) j
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, Pi.star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Matrix.one_apply_eq] at a
    have e : ‖d j‖ ^ 2 = 1 := by exact_mod_cast a
    nlinarith [norm_nonneg (d j)]
  let Z := Pᴴ * T
  have zz : B = Zᴴ * Z := by
    rw [hT, show Zᴴ = Tᴴ * P by simp [Z], Matrix.mul_assoc, ← Matrix.mul_assoc P, pp,
      Matrix.one_mul]
  have intertw : Pᴴ * Y = diagonal d * (Pᴴ * X) := by
    rw [← hu, ← diag]; change _ = Pᴴ * U.val * P * (Pᴴ * X)
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc P, pp]
  have row (j) : star (Z j) = pair (fun i ↦ star (Z j (.inl i))) (star (d j)) := by
    funext i; cases i with
    | inl i => rfl
    | inr i =>
      have e := congrFun (congrFun intertw j) i
      rw [diagonal_mul] at e
      change star ((Pᴴ * Y) j i) = star (d j) * star ((Pᴴ * X) j i)
      rw [e, star_mul, mul_comm]
  rw [zz, trace_gram, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ ↦ by rw [row]; exact test _ _ (by simp [norm j])

-- A real functional on complex matrices can be represented by the real trace pairing.
private lemma represent {κ : Type*} [Fintype κ] (g : M κ →ₗ[ℝ] ℝ) :
    ∃ D : M κ, ∀ X, g X = (D * X).trace.re := by
  classical
  let f : M κ →ₗ[ℂ] ℂ := Module.Dual.extendRCLike g
  let D : M κ := fun i j ↦ f (single j i 1)
  have rep (X : M κ) : f X = (D * X).trace := by
    have b (i j : κ) (z : ℂ) : f (single i j z) = (D * single i j z).trace := by
      rw [show single i j z = z • (single i j 1 : M κ) by rw [smul_single]; simp,
        map_smul, Matrix.mul_smul, trace_smul, trace_mul_single]; simp [D]
    conv_lhs => rw [matrix_eq_sum_single X]
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, Matrix.mul_sum, trace_sum, b]
  exact ⟨D, fun X ↦ (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) g X).symm.trans
    (congrArg Complex.re (rep X))⟩

private lemma re_trace_part {κ : Type*} [Fintype κ] (S X : M κ) (h : S.IsHermitian) :
    (S * (realPart X : M κ)).trace.re = (S * X).trace.re := by
  have e : (S * star X).trace = star (S * X).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, h.eq, trace_mul_comm]; rfl
  rw [realPart_apply_coe, Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, e]
  simp [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.star_def, Complex.add_re]; ring

private def balanced (ι : Type*) : Submodule ℝ (M (ι ⊕ ι)) where
  carrier := {B | B.toBlocks₁₁ = B.toBlocks₂₂}
  zero_mem' := rfl
  add_mem' {_ _} a b := (congrArg₂ (· + ·) a b : _)
  smul_mem' r _ a := (congrArg (r • ·) a : _)

private lemma part_bal {ι : Type*} (X : M (ι ⊕ ι)) (h : X ∈ balanced ι) :
    (realPart X : M (ι ⊕ ι)) ∈ balanced ι := by
  change X.toBlocks₁₁ = X.toBlocks₂₂ at h
  ext i j
  have a := congrFun (congrFun h i) j
  have b := congrFun (congrFun h j) i
  change X (.inl i) (.inl j) = X (.inr i) (.inr j) at a
  change X (.inl j) (.inl i) = X (.inr j) (.inr i) at b
  change (realPart X : M (ι ⊕ ι)) (.inl i) (.inl j) = (realPart X : M (ι ⊕ ι)) (.inr i) (.inr j)
  rw [realPart_apply_coe]; simp only [Matrix.smul_apply, Matrix.add_apply, star_eq_conjTranspose,
    conjTranspose_apply, a, b]

private lemma extend_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι)
    (test : ∀ x t, ‖t‖ = 1 → 0 ≤ (q (block A 0) (pair x t)).re) :
    ∃ D : M (ι ⊕ ι), (∀ X : M (ι ⊕ ι), X.PosSemidef → 0 ≤ (D * X).trace.re) ∧
      ∀ X ∈ balanced ι, (D * X).trace = (block A 0 * X).trace := by
  classical
  let E := M (ι ⊕ ι)
  let G := block A 0
  have hg : G.IsHermitian := by simp [G, block, IsHermitian, fromBlocks_conjTranspose]
  -- Positive trace tests on equal-block matrices extend to the whole matrix space. The real
  -- part lets us apply the real M. Riesz extension theorem without changing complex coordinates.
  let cone : PointedCone ℝ E := {
    carrier := {X | (realPart X : E).PosSemidef}
    zero_mem' := by simp [PosSemidef.zero]
    add_mem' := by intro x y hx hy; simpa using (hx.add hy)
    smul_mem' := by rintro ⟨r, hr⟩ X hx; simpa using (hx.smul hr) }
  let f : E →ₗ.[ℝ] ℝ := ⟨balanced ι, {
    toFun := fun X ↦ (G * X.val).trace.re
    map_add' := by
      intro x y; change (G * (x.val + y.val)).trace.re = _
      rw [Matrix.mul_add, trace_add, Complex.add_re]
    map_smul' := by
      intro r x; change (G * (r • x.val)).trace.re = r * (G * x.val).trace.re
      rw [Matrix.mul_smul, trace_smul, Complex.smul_re]; rfl }⟩
  have pos (X : f.domain) (hx : (X : E) ∈ cone) : 0 ≤ f X := by
    change 0 ≤ (G * X.val).trace.re
    rw [← re_trace_part _ _ hg]
    exact balanced_positive A test _ hx (part_bal _ X.property)
  have dense (Y : E) : ∃ X : f.domain, X.val + Y ∈ cone := by
    let r := ‖(realPart Y : E)‖
    let D := algebraMap ℝ E r
    have hd : D ∈ balanced ι := by
      ext i j; change D (.inl i) (.inl j) = D (.inr i) (.inr j)
      dsimp only [D]; rw [Algebra.algebraMap_eq_smul_one]
      change r • ((1 : M (ι ⊕ ι)) (.inl i) (.inl j)) = r • ((1 : M (ι ⊕ ι)) (.inr i) (.inr j))
      simp only [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]
    refine ⟨⟨D, hd⟩, ?_⟩
    have sa : IsSelfAdjoint D := by simp [D, Algebra.algebraMap_eq_smul_one, IsSelfAdjoint]
    have lo := IsSelfAdjoint.neg_algebraMap_norm_le_self (realPart Y : E) (realPart Y).property
    have low : 0 ≤ D + (realPart Y : E) := by rw [add_comm, ← neg_le_iff_add_nonneg]; exact lo
    change (realPart (D + Y) : E).PosSemidef
    rw [map_add]; change ((realPart D : E) + (realPart Y : E)).PosSemidef
    rw [IsSelfAdjoint.coe_realPart sa]; exact nonneg_iff_posSemidef.mp low
  obtain ⟨g, agree, nonneg⟩ := riesz_extension cone f pos dense
  obtain ⟨D, rep⟩ := represent g
  refine ⟨D, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [← rep]; apply nonneg; change (realPart X : E).PosSemidef
    rw [IsSelfAdjoint.coe_realPart hX.isHermitian.isSelfAdjoint]; exact hX
  · have eq (Y : E) (hY : Y ∈ balanced ι) : (D * Y).trace.re = (G * Y).trace.re :=
      (rep Y).symm.trans (agree ⟨Y, hY⟩)
    apply Complex.ext (eq X hX)
    have iX : Complex.I • X ∈ balanced ι := by
      change X.toBlocks₁₁ = X.toBlocks₂₂ at hX
      exact congrArg (Complex.I • ·) hX
    have b := eq (Complex.I • X) iX
    simpa [Matrix.mul_smul, trace_smul, Complex.mul_re] using b

-- Recover the two off-diagonal blocks and the sum of the diagonal blocks from the trace tests.
private lemma recover {ι : Type*} [Fintype ι] [DecidableEq ι] (A : M ι) (D : M (ι ⊕ ι))
    (pos : ∀ X : M (ι ⊕ ι), X.PosSemidef → 0 ≤ (D * X).trace.re)
    (agree : ∀ X ∈ balanced ι, (D * X).trace = (block A 0 * X).trace) :
    ∃ H : M ι, H.IsHermitian ∧ (block A H).PosSemidef := by
  classical
  let S : M (ι ⊕ ι) := realPart D
  have sa : S.IsHermitian := (realPart D).property
  have ps : S.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨sa, fun v ↦ Complex.nonneg_iff.mpr ⟨?_, (sa.im_star_dotProduct_mulVec_self v).symm⟩⟩
    let X := vecMulVec v (star v)
    have xp := posSemidef_vecMulVec_self_star v
    have eq : (S * X).trace.re = (D * X).trace.re := by
      rw [trace_mul_comm S, trace_mul_comm D]; exact re_trace_part X D xp.isHermitian
    have h := pos X xp; rw [← eq] at h
    simpa [X, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] using h
  have off (i j : ι) : D (.inl i) (.inr j) = A i j := by
    let X : M (ι ⊕ ι) := single (.inr j) (.inl i) 1
    have h := agree X (by ext a b; simp [X, toBlocks₁₁, toBlocks₂₂])
    simpa [X, trace_mul_single, block] using h
  have off' (i j : ι) : D (.inr i) (.inl j) = Aᴴ i j := by
    let X : M (ι ⊕ ι) := single (.inl j) (.inr i) 1
    have h := agree X (by ext a b; simp [X, toBlocks₁₁, toBlocks₂₂])
    simpa [X, trace_mul_single, block] using h
  have both : D.toBlocks₁₁ + D.toBlocks₂₂ = (1 : M ι) + 1 := by
    ext i j
    let X : M (ι ⊕ ι) := single (.inl j) (.inl i) 1 + single (.inr j) (.inr i) 1
    have h := agree X (by ext a b; simp [X, toBlocks₁₁, toBlocks₂₂, Matrix.add_apply, single_apply])
    simpa [X, Matrix.mul_add, trace_add, trace_mul_single, block, Matrix.add_apply, toBlocks₁₁,
      toBlocks₂₂] using h
  have split : D = fromBlocks D.toBlocks₁₁ A Aᴴ D.toBlocks₂₂ := by
    rw [← fromBlocks_toBlocks D]; congr 1 <;> ext i j <;> first | exact off i j | exact off' i j
  let H := (realPart D.toBlocks₁₁ : M ι) - 1
  refine ⟨H, (show IsHermitian (realPart D.toBlocks₁₁ : M ι) from (realPart _).property).sub
    isHermitian_one, ?_⟩
  have sums : (realPart D.toBlocks₁₁ : M ι) + (realPart D.toBlocks₂₂ : M ι) = 1 + 1 := by
    have h := congrArg (fun x : M ι ↦ (realPart x : M ι)) both
    simpa only [map_add, AddSubgroup.coe_add,
      IsSelfAdjoint.coe_realPart (show IsSelfAdjoint (1 : M ι) from star_one (M ι))] using h
  have rel : S = block A H := by
    change (realPart D : M (ι ⊕ ι)) = _
    conv_lhs => rw [split, realPart_apply_coe]
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_conjTranspose,
      fromBlocks_add, fromBlocks_smul]
    apply fromBlocks_inj.mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (realPart D.toBlocks₁₁ : M ι) = 1 + H; dsimp [H]; abel
    · module
    · module
    · change (realPart D.toBlocks₂₂ : M ι) = 1 - H
      calc _ = ((realPart D.toBlocks₁₁ : M ι) + (realPart D.toBlocks₂₂ : M ι)) -
                 (realPart D.toBlocks₁₁ : M ι) := by abel
           _ = _ := by rw [sums]; dsimp [H]; abel
  rwa [← rel]

end Ando

open MathlibExt.Analysis.InnerProductSpace.NumericalRadius in
open scoped Matrix.Norms.L2Operator ComplexOrder in
/-- **Ando's numerical-radius criterion.** A complex square matrix has numerical radius at most
one if and only if there is a Hermitian matrix $H$ such that the block matrix with diagonal blocks
$I+H,I-H$ and off-diagonal blocks $A,A^*$ is positive semidefinite.

Source: S. Friedland and C.-K. Li, *On semidefinite programming characterizations of the numerical
radius and its dual norm*, preprint,
[arXiv:2308.07287v2](https://arxiv.org/pdf/2308.07287v2), (1.2), p. 2, and Theorem 3.3, p. 8.
They give the minimum feasible scalar and attribute the formulation to Lewis–Overton [13,
Theorem 1.2], essentially Ando [2, Lemma 1]; see also Mathias [14, Theorem 2.1] (none read).
The form with the scalar fixed at one, including equality, is proved here. -/
public theorem numericalRadius_le_one_iff_posSemidef_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : numericalRadius (toEuclideanCLM (𝕜 := ℂ) A) ≤ 1 ↔
      ∃ H : Matrix ι ι ℂ, H.IsHermitian ∧ (fromBlocks (1 + H) A Aᴴ (1 - H)).PosSemidef := by
  constructor
  · intro h
    obtain ⟨D, hp, he⟩ := Ando.extend_pos A ((Ando.pairs_iff A 0).mp h)
    exact Ando.recover A D hp he
  · rintro ⟨H, _, hp⟩
    apply (Ando.pairs_iff A H).mpr
    intro x t _; exact (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (Ando.pair x t))).1

end Matrix
