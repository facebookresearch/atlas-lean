/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Hermitian
import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Convex.Combination

/-!
# Simultaneous unitary hollowization

A matrix is hollow when every diagonal entry is zero. Two traceless Hermitian matrices over the
complex numbers can be made hollow in the same orthonormal basis. The unitary is common to the
two matrices; it need not diagonalize either of them.
-/

open MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted
open scoped BigOperators

/-- A trace-zero complex endomorphism in positive finite dimension has a unit vector
on which its quadratic form vanishes. -/
private theorem LinearMap.exists_norm_eq_one_inner_eq_zero_of_trace_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (hdim : 0 < Module.finrank ℂ E) (hT : T.trace ℂ E = 0) :
    ∃ x : E, ‖x‖ = 1 ∧ inner ℂ x (T x) = 0 := by
  classical
  let b := stdOrthonormalBasis ℂ E
  let z := fun i : Fin (Module.finrank ℂ E) ↦ inner ℂ (T (b i)) (b i)
  have hdiag : ∑ i, inner ℂ (b i) (T (b i)) = 0 := (T.trace_eq_sum_inner b).symm.trans hT
  have hsum : ∑ i, z i = 0 := by
    simpa only [z, map_sum, inner_conj_symm, map_zero] using congrArg (starRingEnd ℂ) hdiag
  have hpos : 0 < ∑ _i : Fin (Module.finrank ℂ E), (1 : ℝ) := by
    simpa using (Nat.cast_pos.mpr hdim : (0 : ℝ) < Module.finrank ℂ E)
  have hmean := (toeplitz_hausdorff_general T.toContinuousLinearMap).centerMass_mem
    (t := Finset.univ) (z := z) (fun _ _ ↦ zero_le_one) hpos
    (fun i _ ↦ inner_mem_numericalRange T.toContinuousLinearMap (b.orthonormal.norm_eq_one i))
  have hzero : (0 : ℂ) ∈ numericalRange T.toContinuousLinearMap := by
    simpa only [Finset.centerMass, one_smul, hsum, smul_zero] using hmean
  obtain ⟨x, hx, hTx⟩ := hzero
  exact ⟨x, hx, by simpa using congrArg (starRingEnd ℂ) hTx⟩

open Module Submodule

namespace OrthonormalBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n : ℕ} (x : E) (hx : ‖x‖ = 1) (b : OrthonormalBasis (Fin n) ℂ (ℂ ∙ x)ᗮ)
  (hd : finrank ℂ E = n + 1)

/-- Prepend a unit vector to a specified orthonormal basis of its orthogonal complement. -/
private noncomputable def consUnit : OrthonormalBasis (Fin (n + 1)) ℂ E := by
  let v := Matrix.vecCons x (fun i => (b i : E))
  have hv : Orthonormal ℂ v := orthonormal_vecCons_iff.mpr
    ⟨hx, fun i => mem_orthogonal_singleton_iff_inner_right.mp (b i).property,
      b.orthonormal.comp_linearIsometry (ℂ ∙ x)ᗮ.subtypeₗᵢ⟩
  exact OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simpa only [Fintype.card_fin] using hd.symm)).ge

private theorem consUnit_zero : consUnit x hx b hd 0 = x := by
  simp [consUnit]

private theorem consUnit_succ (i : Fin n) : consUnit x hx b hd i.succ = (b i : E) := by
  simp [consUnit]

end OrthonormalBasis

open Submodule

namespace OrthogonalCompression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Compress `T` to `V` by inclusion followed by `T` and orthogonal projection. -/
private noncomputable abbrev compress (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    (T : E →ₗ[ℂ] E) : V →ₗ[ℂ] V :=
  V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ V.subtype

/-- Even the mixed matrix coefficients agree on the subspace. -/
private theorem inner_compress (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    (T : E →ₗ[ℂ] E) (y z : V) :
    inner ℂ y (compress V T z) = inner ℂ (y : E) (T (z : E)) :=
  V.inner_orthogonalProjectionOnto_eq_of_mem_left y _

variable [FiniteDimensional ℂ E]

/-- Compressing away a unit vector removes exactly its diagonal coefficient from the trace. -/
private theorem trace_compress (T : E →ₗ[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    LinearMap.trace ℂ (ℂ ∙ x)ᗮ (compress (ℂ ∙ x)ᗮ T) =
      LinearMap.trace ℂ E T - inner ℂ x (T x) := by
  let V := (ℂ ∙ x)ᗮ
  have h : (T ∘ₗ V.subtype) ∘ₗ V.orthogonalProjectionOnto.toLinearMap =
      T - (InnerProductSpace.rankOne ℂ (T x) x).toLinearMap := by
    ext w
    change T ((ℂ ∙ x)ᗮ.starProjection w) = T w - inner ℂ x w • T x
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℂ hx,
      map_sub, map_smul]
  change LinearMap.trace ℂ V (V.orthogonalProjectionOnto.toLinearMap ∘ₗ (T ∘ₗ V.subtype)) = _
  rw [LinearMap.trace_comp_comm', h, map_sub, InnerProductSpace.trace_rankOne]

/-- The smaller space, its trace-zero operator and its diagonal identity, ready for induction. -/
private theorem inductionStep (T : E →ₗ[ℂ] E) {x : E} {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (hT : LinearMap.trace ℂ E T = 0) (hx : ‖x‖ = 1) (hdiag : inner ℂ x (T x) = 0) :
    let V := (ℂ ∙ x)ᗮ
    let C := V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ V.subtype
    Module.finrank ℂ V = n ∧ LinearMap.trace ℂ V C = 0 ∧
      ∀ y : V, inner ℂ y (C y) = inner ℂ (y : E) (T (y : E)) := by
  let _ : Fact (Module.finrank ℂ E = n + 1) := ⟨hd⟩
  have hx₀ : x ≠ 0 := by
    intro h
    simp [h] at hx
  refine ⟨Submodule.finrank_orthogonal_span_singleton hx₀, ?_, fun y => inner_compress _ T y y⟩
  simpa only [hT, hdiag, sub_zero] using trace_compress T hx

end OrthogonalCompression

namespace UnitaryHollow

private theorem hollow_basis (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E)
    (ht : LinearMap.trace ℂ E T = 0) :
    ∃ b : OrthonormalBasis (Fin n) ℂ E, ∀ i, inner ℂ (b i) (T (b i)) = 0 := by
  classical
  induction n generalizing E with
  | zero => exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hd), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, hdiag⟩ := T.exists_norm_eq_one_inner_eq_zero_of_trace_eq_zero (by omega) ht
    let V := (ℂ ∙ x)ᗮ
    let C := OrthogonalCompression.compress V T
    obtain ⟨hdV, hC, hinner⟩ := OrthogonalCompression.inductionStep T hd ht hx hdiag
    obtain ⟨b, hb⟩ := ih (E := V) hdV C hC
    refine ⟨OrthonormalBasis.consUnit x hx b hd, Fin.cases ?_ (fun i => ?_)⟩
    · simpa only [OrthonormalBasis.consUnit_zero] using hdiag
    · simpa only [OrthonormalBasis.consUnit_succ] using (hinner (b i)).symm.trans (hb i)

end UnitaryHollow

open Matrix
open scoped Matrix

namespace Matrix

variable {n : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The unitary with columns the vectors of `b` in standard coordinates. -/
private noncomputable def basisUnitary (b : OrthonormalBasis (Fin n) ℂ E) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩

private theorem basisUnitary_col (b : OrthonormalBasis (Fin n) ℂ E) (j : Fin n) :
    ((basisUnitary b : Mat).col j) = (b j).ofLp := by
  funext k
  exact (EuclideanSpace.basisFun (Fin n) ℂ).coe_toBasis_repr_apply (b j) k

/-- `(i,j)` of `Uᴴ M U` is the inner product of basis vector `i` with the image of vector `j`. -/
private theorem basisUnitary_entry (b : OrthonormalBasis (Fin n) ℂ E) (M : Mat) (i j : Fin n) :
    ((basisUnitary b : Mat)ᴴ * M * (basisUnitary b : Mat)) i j =
      inner ℂ (b i) (M.toEuclideanLin (b j)) := by
  rw [Matrix.mul_assoc]
  change star ((basisUnitary b : Mat).col i) ⬝ᵥ (M * (basisUnitary b : Mat)).col j = _
  rw [Matrix.col_mul_eq_mulVec_col, basisUnitary_col, basisUnitary_col,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- The standard orthonormal basis identifies the operator trace with the matrix trace. -/
private theorem trace_toEuclideanLin (M : Mat) : LinearMap.trace ℂ E M.toEuclideanLin = M.trace :=
  M.trace_toLin_eq (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

/-- **Unitary hollowization of a traceless complex matrix.** If a finite square complex matrix
has trace zero, there is a unitary change of basis in which its entire diagonal vanishes. No
Hermitian hypothesis is needed for this single-matrix result.

Source: T. Damm and H. Faßbender, *Simultaneous hollowization, joint numerical range, and
stabilization by noise*, SIAM J. Matrix Anal. Appl. 41 (2020), 637–656,
[DOI](https://doi.org/10.1137/19M1294265), read in
[arXiv:1910.08813v2, §2.4, Corollary 14](https://arxiv.org/pdf/1910.08813v2). The empty
matrix case is included here. -/
public theorem exists_unitary_hollow_of_trace_eq_zero (M : Mat) (hM : M.trace = 0) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ i, ((U : Mat)ᴴ * M * (U : Mat)) i i = 0 := by
  obtain ⟨b, hb⟩ := UnitaryHollow.hollow_basis n finrank_euclideanSpace_fin M.toEuclideanLin
    ((trace_toEuclideanLin M).trans hM)
  exact ⟨basisUnitary b, fun i ↦ (basisUnitary_entry b M i i).trans (hb i)⟩

/-- **Simultaneous unitary hollowization of two traceless Hermitian matrices.** For two complex
Hermitian matrices of the same size, each with trace zero, there is one unitary $U$ for which
both $U^*AU$ and $U^*BU$ have zero diagonal. No commutativity hypothesis is needed.

Source: T. Damm and H. Faßbender, *Simultaneous hollowization, joint numerical range, and
stabilization by noise*, SIAM J. Matrix Anal. Appl. 41 (2020), 637–656,
[DOI](https://doi.org/10.1137/19M1294265), read in
[arXiv:1910.08813v2, §2.4, Proposition 13(b)](https://arxiv.org/pdf/1910.08813v2). This is
the hollow pair in that proposition; no conclusion on a third matrix is asserted here. -/
public theorem exists_unitary_simultaneously_hollow (A B : Mat)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (htA : A.trace = 0) (htB : B.trace = 0) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ i,
      ((U : Mat)ᴴ * A * (U : Mat)) i i = 0 ∧ ((U : Mat)ᴴ * B * (U : Mat)) i i = 0 := by
  have ht : LinearMap.trace ℂ E (A + Complex.I • B).toEuclideanLin = 0 := by
    simp [trace_toEuclideanLin, htA, htB]
  obtain ⟨b, hb⟩ := UnitaryHollow.hollow_basis n finrank_euclideanSpace_fin _ ht
  refine ⟨basisUnitary b, fun i ↦ ?_⟩
  rw [basisUnitary_entry, basisUnitary_entry]
  let a := inner ℂ (b i) (A.toEuclideanLin (b i))
  let c := inner ℂ (b i) (B.toEuclideanLin (b i))
  change a = 0 ∧ c = 0
  have ha : a.im = 0 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).im_inner_self_apply _
  have hc : c.im = 0 := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).im_inner_self_apply _
  have h : a + Complex.I * c = 0 := by
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, a, c] using hb i
  have hra : a.re = 0 := by simpa [Complex.mul_re, hc] using congrArg Complex.re h
  have hrc : c.re = 0 := by simpa [Complex.mul_im, ha] using congrArg Complex.im h
  exact ⟨Complex.ext hra ha, Complex.ext hrc hc⟩

end Matrix
