/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp Frobenius norm bound for a matrix commutator

For arbitrary real or complex square matrices, the squared Frobenius norm of $XY-YX$ is
at most twice the product of the squared Frobenius norms. An SVD gives the sharp estimate
on the kernel of one linear functional. To pass to every matrix, write the transposed
commutator as a skew-symmetric operator on pairs of indices. Every positive eigenspace of
its Gram operator contains two independent vectors, so the largest squared norm growth is
already attained on that kernel.
-/

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix.BottcherWenzel

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable abbrev sqF {n : ℕ} (A : Mat n) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2
private noncomputable abbrev comm {n : ℕ} (A B : Mat n) := A * B - B * A

section

variable {n : ℕ}

/- The squared Frobenius norm is the sum of the squared norms of the entries. -/
private theorem frob_sq {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

private theorem sqF_eq_re_trace (A : Mat n) : sqF A = (Aᴴ * A).trace.re := by
  simp only [sqF, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact Finset.sum_comm

/- Multiplying on either side by a unitary matrix preserves the squared Frobenius norm. -/
private theorem sqF_unitary (U V : Matrix.unitaryGroup (Fin n) ℂ) (A : Mat n) :
    sqF (U.val * A * V.val) = sqF A := by
  rw [sqF_eq_re_trace, sqF_eq_re_trace]
  apply congrArg Complex.re
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hV : V.val * V.valᴴ = 1 := V.property.2
  calc
    _ = (V.valᴴ * (Aᴴ * (U.valᴴ * U.val) * A) * V.val).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by
      rw [hU, Matrix.mul_one, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

end

section

/- Two-coordinate Cauchy–Schwarz for a difference of complex products. -/
private lemma norm_sub_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z w : ℂ) :
    ‖(a : ℂ) * z - w * (b : ℂ)‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  calc
    _ ≤ (‖(a : ℂ) * z‖ + ‖w * (b : ℂ)‖) ^ 2 := by
      gcongr
      exact norm_sub_le _ _
    _ = (a * ‖z‖ + ‖w‖ * b) ^ 2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := by nlinarith only [sq_nonneg (a * ‖w‖ - b * ‖z‖)]

private lemma pair_sq_le_sum {n : ℕ} (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    s i ^ 2 + s j ^ 2 ≤ ∑ k, s k ^ 2 := by
  calc
    _ = ∑ k ∈ ({i, j} : Finset (Fin n)), s k ^ 2 := by simp [hij]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro k _ _
      exact sq_nonneg _)

/- The common top-left entry cancels, so the squared Frobenius norm of `D * B - C * D`
is bounded by the diagonal energy times the combined energy of `B` and `C`. -/
private theorem sqF_diagonal_mul_sub_mul_diagonal_le {n : ℕ} [NeZero n] (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (B C : Mat n) (h : B 0 0 = C 0 0) :
    let D : Mat n := diagonal fun i ↦ (s i : ℂ)
    sqF (D * B - C * D) ≤ (∑ i, s i ^ 2) * (sqF B + sqF C) := by
  let D : Mat n := diagonal fun i ↦ (s i : ℂ)
  change sqF (D * B - C * D) ≤ _
  have entry (i j : Fin n) : ‖(D * B - C * D) i j‖ ^ 2 ≤
      (∑ k, s k ^ 2) * (‖B i j‖ ^ 2 + ‖C i j‖ ^ 2) := by
    change ‖(D * B) i j - (C * D) i j‖ ^ 2 ≤ _
    rw [Matrix.diagonal_mul (fun k ↦ (s k : ℂ)) B i j,
      Matrix.mul_diagonal (fun k ↦ (s k : ℂ)) C i j]
    by_cases htop : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := htop
      rw [h, mul_comm (s 0 : ℂ), sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · apply (norm_sub_sq_le (hs i) (hs j) _ _).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases hij : i = j
      · subst j
        have hi : (0 : Fin n) ≠ i := fun e ↦ htop ⟨e.symm, e.symm⟩
        have hsq : s i ^ 2 ≤ s 0 ^ 2 :=
          pow_le_pow_left₀ (hs i) (hs_anti (Fin.zero_le i)) 2
        exact (add_le_add_left hsq _).trans (by simpa [add_comm] using pair_sq_le_sum s hi)
      · exact pair_sq_le_sum s hij
  calc
    sqF (D * B - C * D) ≤ ∑ i, ∑ j, (∑ k, s k ^ 2) * (‖B i j‖ ^ 2 + ‖C i j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ entry i j
    _ = _ := by simp only [sqF, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

end

section

variable {n : ℕ}

/- The leading diagonal entry after a unitary change of basis. -/
private noncomputable def leadingEntry [NeZero n] (U : unitaryGroup (Fin n) ℂ) :
    Mat n →ₗ[ℂ] ℂ where
  toFun Z := (star U.val * Z * U.val) 0 0
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp

private theorem sqF_diagonal_real (s : Fin n → ℝ) :
    sqF (diagonal (fun i ↦ (s i : ℂ))) = ∑ i, s i ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro j _ hji
    simp [diagonal_apply_ne _ hji.symm]
  · simp

/- The diagonal estimate on equal leading entries gives a commutator estimate
on the kernel of one complex-linear functional. -/
private theorem exists_linearFunctional_comm_bound [NeZero n] (X : Mat n) :
    ∃ l : Mat n →ₗ[ℂ] ℂ, ∀ Z : Mat n, l Z = 0 → sqF (comm X Z) ≤ 2 * sqF X * sqF Z := by
  classical
  obtain ⟨U, V, s, hs, hanti, -, hX⟩ := exists_unitaryGroup_rectangularDiagonal_antitone n n X
  let D : Mat n := diagonal fun i ↦ (s i : ℂ)
  have hD : Matrix.of (fun i j : Fin n ↦ if i.val = j.val then (s j : ℂ) else 0) = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, diagonal_apply_ne _ hij, (Fin.val_ne_of_ne hij)]
  rw [hD] at hX
  have hsX : sqF X = ∑ i, s i ^ 2 := by
    rw [hX]
    exact (sqF_unitary U V⁻¹ D).trans (sqF_diagonal_real s)
  refine ⟨leadingEntry V - leadingEntry U, ?_⟩
  intro Z hl
  let B := star V.val * Z * V.val
  let C := star U.val * Z * U.val
  have hBC : B 0 0 = C 0 0 := sub_eq_zero.mp hl
  have hcomm : star U.val * comm X Z * V.val = D * B - C * D := by
    rw [comm, hX, mul_sub, sub_mul]
    simp only [B, C, mul_assoc, V.property.1, mul_one]
    rw [← mul_assoc (star U.val) U.val, U.property.1, one_mul]
  have hB : sqF B = sqF Z := sqF_unitary V⁻¹ V Z
  have hC : sqF C = sqF Z := sqF_unitary U⁻¹ U Z
  calc
    sqF (comm X Z) = sqF (D * B - C * D) :=
      (sqF_unitary U⁻¹ V (comm X Z)).symm.trans (congrArg sqF hcomm)
    _ ≤ (∑ i, s i ^ 2) * (sqF B + sqF C) := sqF_diagonal_mul_sub_mul_diagonal_le s hs hanti B C hBC
    _ = 2 * sqF X * sqF Z := by rw [hB, hC, hsX]; ring

end

section

variable {ι : Type*} [Fintype ι]

/- The squared Euclidean norm of a complex coordinate vector. -/
private noncomputable abbrev vSq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

private lemma star_dot_self (x : ι → ℂ) : star x ⬝ᵥ x = (vSq x : ℂ) := by
  simp only [vSq, dotProduct, Pi.star_apply, Complex.star_def, Complex.sq_norm,
    Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

private lemma star_dot_gram (S : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((Sᴴ * S) *ᵥ x) = (vSq (S *ᵥ x) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, star_dot_self]

/- If `S y` is nonzero, the largest eigenvalue of `Sᴴ * S` is positive and bounds the
squared norm growth at `y`. On its entire eigenspace this bound is an equality. -/
private theorem exists_top_gram (S : Matrix ι ι ℂ) (y : ι → ℂ) (hy : 0 < vSq (S *ᵥ y)) :
    ∃ (t : ℝ) (u : ι → ℂ), 0 < t ∧ u ≠ 0 ∧ (Sᴴ * S) *ᵥ u = (t : ℂ) • u ∧
      vSq (S *ᵥ y) ≤ t * vSq y ∧
      ∀ z, (Sᴴ * S) *ᵥ z = (t : ℂ) • z → vSq (S *ᵥ z) = t * vSq z := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [vSq] at hy
  let hG := isHermitian_conjTranspose_mul_self S
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ hG.eigenvalues Finset.univ_nonempty
  let t := hG.eigenvalues i
  have hle : Sᴴ * S ≤ algebraMap ℝ (Matrix ι ι ℂ) t := by
    apply le_algebraMap_of_spectrum_le (ha := hG)
    rw [hG.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨j, rfl⟩
    exact hi j (Finset.mem_univ j)
  have hbound : vSq (S *ᵥ y) ≤ t * vSq y := by
    have hp := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg y
    rw [sub_mulVec, dotProduct_sub, sub_nonneg, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec, dotProduct_smul, star_dot_self, star_dot_gram,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] at hp
    change (vSq (S *ᵥ y) : ℂ) ≤ (t : ℂ) * (vSq y : ℂ) at hp
    exact_mod_cast hp
  have ht : 0 < t := by
    apply pos_of_mul_pos_left (hy.trans_le hbound)
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨t, _, ht, (WithLp.ofLp_eq_zero 2).ne.mpr (hG.eigenvectorBasis.orthonormal.ne_zero i),
    ?_, hbound, ?_⟩
  · exact (hG.mulVec_eigenvectorBasis i).trans (RCLike.real_smul_eq_coe_smul (K := ℂ) t _)
  · intro z hz
    have heq := star_dot_gram S z
    rw [hz, dotProduct_smul, star_dot_self, smul_eq_mul] at heq
    exact_mod_cast heq.symm

end

section

variable {ι : Type*} [Fintype ι]

/- A positive eigenvalue of `Sᴴ * S` has an eigenvector independent of the given one
when `S` is skew-symmetric. The mate is the entrywise conjugate of `S *ᵥ u`. -/
private theorem exists_skewMate (S : Matrix ι ι ℂ) (hs : Sᵀ = -S) {μ : ℝ} (hμ : 0 < μ)
    {u : ι → ℂ} (hu₀ : u ≠ 0) (hu : (Sᴴ * S) *ᵥ u = (μ : ℂ) • u) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ (Sᴴ * S) *ᵥ w = (μ : ℂ) • w ∧ LinearIndependent ℂ ![u, w] := by
  let w := star (S *ᵥ u)
  have hμ₀ : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  rw [← mulVec_mulVec] at hu
  have hSu : S *ᵥ u ≠ 0 := by
    intro h
    exact (smul_ne_zero hμ₀ hu₀) (by simpa [h] using hu.symm)
  have hw : w ≠ 0 := by simpa [w] using hSu
  -- Conjugate the eigenvector equation, using the ordinary transpose to introduce the minus sign.
  have hSw : S *ᵥ w = -((μ : ℂ) • star u) := by
    suffices h : -(S *ᵥ w) = (μ : ℂ) • star u by simpa using congrArg Neg.neg h
    calc
      -(S *ᵥ w) = w ᵥ* S := by rw [← mulVec_transpose, hs, neg_mulVec]
      _ = star (Sᴴ *ᵥ S *ᵥ u) := by rw [star_mulVec, conjTranspose_conjTranspose]
      _ = (μ : ℂ) • star u := by simp [hu, star_smul]
  have hAdj : Sᴴ *ᵥ star u = -w := by
    rw [← star_vecMul, ← mulVec_transpose, hs, neg_mulVec, star_neg]
  refine ⟨w, hw, ?_, ?_⟩
  · rw [← mulVec_mulVec, hSw, mulVec_neg, mulVec_smul, hAdj, smul_neg, neg_neg]
  · have halt := dotProduct_transpose_mulVec S u u
    rw [hs, neg_mulVec, dotProduct_neg] at halt
    have hAlt : u ⬝ᵥ (S *ᵥ u) = 0 := by linear_combination -halt / 2
    have hOrth : star u ⬝ᵥ w = 0 := by
      rw [show w = star (S *ᵥ u) from rfl, star_dotProduct_star, dotProduct_comm, hAlt, star_zero]
    apply linearIndependent_fin2.mpr
    refine ⟨hw, ?_⟩
    intro c hc
    change c • w = u at hc
    apply hu₀
    apply dotProduct_star_self_eq_zero.mp
    calc
      star u ⬝ᵥ u = star u ⬝ᵥ (c • w) := congrArg (star u ⬝ᵥ ·) hc.symm
      _ = 0 := by rw [dotProduct_smul, hOrth, smul_zero]

/- Every complex linear functional vanishes on some nonzero vector in the positive
`μ`-eigenspace of `Sᴴ * S` when `S` is skew-symmetric. -/
private theorem exists_skewMate_ker (S : Matrix ι ι ℂ) (hs : Sᵀ = -S) {μ : ℝ} (hμ : 0 < μ)
    {u : ι → ℂ} (hu₀ : u ≠ 0) (hu : (Sᴴ * S) *ᵥ u = (μ : ℂ) • u)
    (ℓ : (ι → ℂ) →ₗ[ℂ] ℂ) :
    ∃ z : ι → ℂ, z ≠ 0 ∧ ℓ z = 0 ∧ (Sᴴ * S) *ᵥ z = (μ : ℂ) • z := by
  by_cases hℓ : ℓ u = 0
  · exact ⟨u, hu₀, hℓ, hu⟩
  obtain ⟨w, -, hw, huw⟩ := exists_skewMate S hs hμ hu₀ hu
  refine ⟨ℓ u • w - ℓ w • u, ?_, ?_, ?_⟩
  · intro h
    exact hℓ (huw.eq_zero_of_pair' (sub_eq_zero.mp h).symm).2
  · simp [mul_comm]
  · rw [mulVec_sub, mulVec_smul, mulVec_smul, hw, hu, smul_sub,
      smul_comm (ℓ u) (μ : ℂ), smul_comm (ℓ w) (μ : ℂ)]

end

private abbrev IX (n : ℕ) := Fin n × Fin n
private abbrev flat {n : ℕ} (Y : Mat n) (a : IX n) := Y a.1 a.2
private def unflat {n : ℕ} : (IX n → ℂ) →ₗ[ℂ] Mat n where
  toFun y := Matrix.of fun i j ↦ y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma unflat_apply {n : ℕ} (z : IX n → ℂ) (i j : Fin n) :
    unflat z i j = z (i, j) := rfl

-- Flatten the transposed commutator. Its matrix is skew-symmetric, even over the complex field.
private noncomputable def skewAd {n : ℕ} (X : Mat n) : Matrix (IX n) (IX n) ℂ :=
  Matrix.of fun a b ↦ (if a.1 = b.2 then X a.2 b.1 else 0) -
    (if a.2 = b.1 then X b.2 a.1 else 0)

private lemma skewAd_skew {n : ℕ} (X : Mat n) : (skewAd X)ᵀ = -skewAd X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (if k = j then X l i else 0) - (if l = i then X j k else 0) =
    -((if i = l then X j k else 0) - (if j = k then X l i else 0))
  rw [neg_sub]
  simp only [eq_comm]

private lemma skewAd_mulVec {n : ℕ} (X : Mat n) (z : IX n → ℂ) :
    (skewAd X) *ᵥ z = flat ((comm X (unflat z))ᵀ) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, skewAd, Matrix.of_apply, Fintype.sum_prod_type,
    sub_mul, Finset.sum_sub_distrib, flat, Matrix.transpose_apply, comm, Matrix.sub_apply,
    Matrix.mul_apply, unflat_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    simp [ite_mul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [ite_mul, mul_comm]

private lemma vecSq_unflat {n : ℕ} (z : IX n → ℂ) :
    (∑ a, ‖z a‖ ^ 2) = sqF (unflat z) := by
  simp [sqF, Fintype.sum_prod_type, unflat_apply]

private lemma vecSq_skewAd {n : ℕ} (X : Mat n) (z : IX n → ℂ) :
    (∑ i, ‖((skewAd X) *ᵥ z) i‖ ^ 2) = sqF (comm X (unflat z)) := by
  rw [skewAd_mulVec]
  simp only [Fintype.sum_prod_type, flat, Matrix.transpose_apply, sqF]
  exact Finset.sum_comm

private lemma sqF_pos {n : ℕ} (z : IX n → ℂ) (hz : z ≠ 0) : 0 < sqF (unflat z) := by
  rw [← vecSq_unflat]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i,
    sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma sqF_comm_bound {n : ℕ} (X Y : Mat n) : sqF (comm X Y) ≤ 2 * sqF X * sqF Y := by
  cases n with
  | zero => simp [sqF]
  | succ n =>
    obtain ⟨ℓ, hker⟩ := exists_linearFunctional_comm_bound X
    by_cases hy : 0 < sqF (comm X Y)
    · let S := skewAd X
      let y := flat Y
      have hy' : 0 < vSq (S *ᵥ y) := by
        change 0 < ∑ a, ‖(skewAd X *ᵥ y) a‖ ^ 2
        rw [vecSq_skewAd]
        exact hy
      obtain ⟨t, u, ht, hu, hGu, hmax, htop⟩ := exists_top_gram S y hy'
      obtain ⟨z, hz, hℓ, hGz⟩ :=
        exists_skewMate_ker S (skewAd_skew X) ht hu hGu (ℓ.comp unflat)
      have hle := hker (unflat z) hℓ
      have heq := htop z hGz
      change (∑ a, ‖(skewAd X *ᵥ z) a‖ ^ 2) = t * ∑ a, ‖z a‖ ^ 2 at heq
      rw [vecSq_skewAd, vecSq_unflat] at heq
      have hbound : t ≤ 2 * sqF X := le_of_mul_le_mul_right (heq.symm.trans_le hle) (sqF_pos z hz)
      have hy0 : 0 ≤ sqF Y := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
      calc
        sqF (comm X Y) = vSq (S *ᵥ y) := (vecSq_skewAd X y).symm
        _ ≤ t * sqF Y := hmax.trans_eq (congrArg (t * ·) (vecSq_unflat y))
        _ ≤ _ := mul_le_mul_of_nonneg_right hbound hy0
    · exact (le_of_not_gt hy).trans (by unfold sqF; positivity)

end Matrix.BottcherWenzel

namespace Matrix

open BottcherWenzel

/-- **Böttcher–Wenzel inequality for complex matrices.**

For any two complex square matrices $X,Y$ of the same order and the Frobenius norm,
$\|XY-YX\|_F^2\le 2\|X\|_F^2\|Y\|_F^2$. No Hermitian or normality hypothesis is imposed.

Source: Z. Lu, *Remarks on the Böttcher–Wenzel inequality*, Linear Algebra and its Applications
436 (2012), no. 7, 2531–2535 ([DOI](https://doi.org/10.1016/j.laa.2011.09.016)), read in
[arXiv:1106.1827v3, §1, p. 1](https://arxiv.org/pdf/1106.1827v3#page=1). Lu states Theorem 1
for real matrices and attributes the complex case to Böttcher–Wenzel [3] and Wenzel [11]; those
works were not consulted. The complex case is proved here using the skew-symmetric operator
of the transposed commutator and a complex singular value decomposition. -/
public theorem bottcher_wenzel_complex {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖X * Y - Y * X‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  simpa only [frob_sq] using sqF_comm_bound X Y

/-- **Böttcher–Wenzel inequality for real matrices.**

For arbitrary real square matrices $X,Y$ of the same order, their commutator satisfies
$\|XY-YX\|_F^2\le 2\|X\|_F^2\|Y\|_F^2$, where $\|A\|_F^2=\sum_{ij} A_{ij}^2$.
The factor two is attained by the opposite off-diagonal matrix units of order two.

Source: Z. Lu, *Remarks on the Böttcher–Wenzel inequality*, Linear Algebra and its Applications
436 (2012), no. 7, 2531–2535 ([DOI](https://doi.org/10.1016/j.laa.2011.09.016)), read in
[arXiv:1106.1827v3, Theorem 1, p. 1](https://arxiv.org/pdf/1106.1827v3#page=1). Lu credits
Böttcher and Wenzel with the conjecture and gives a proof. Their work was not consulted. The
real inequality here follows by embedding the entries in the complex numbers. -/
public theorem bottcher_wenzel_real {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ‖X * Y - Y * X‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have h := bottcher_wenzel_complex (f X) (f Y)
  rw [← map_mul, ← map_mul, ← map_sub] at h
  simpa only [frob_sq, f, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.norm_real] using h

end Matrix
