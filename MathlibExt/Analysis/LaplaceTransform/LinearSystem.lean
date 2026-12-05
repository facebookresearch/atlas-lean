/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import MathlibExt.Analysis.LaplaceTransform.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import MathlibExt.Analysis.LaplaceTransform.CausalConvolution
import MathlibExt.Analysis.LaplaceTransform.Derivative
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# Laplace transform of the matrix exponential and of a linear system's state

We use the vector supremum norm and its induced matrix operator norm, including for rectangular
matrices. The inputs are locally Bochner integrable on the closed positive ray; values at negative
times do not affect any of the conclusions. The state is given by variation of constants.

## References

Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
Springer, 1998, [§7.4, pp. 332–334](https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf):
Laplace transforms of exponentially bounded matrix functions, the derivative rule from integration
by parts, and the zero-initial-state transfer identity. The resolvent and nonzero-initial-state
identities below are derived using the derivative and convolution rules, respectively. The
spectral growth estimate is obtained separately from Jordan form.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology

namespace LaplaceTransform

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock jordanBlock_apply)

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]

private theorem exp_smul_one_complex (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix n n ℂ)) = Complex.exp z • (1 : Matrix n n ℂ) := by
  have hdiag (w : ℂ) : w • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ w) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hv : NormedSpace.exp (fun _ : n ↦ z) = fun _ ↦ Complex.exp z := by
    funext i
    let f := Pi.evalRingHom (fun _ : n ↦ ℂ) i
    have hf : Continuous f := continuous_apply i
    change f (NormedSpace.exp (fun _ : n ↦ z)) = Complex.exp z
    rw [NormedSpace.map_exp f hf]
    exact (congrFun Complex.exp_eq_exp_ℂ z).symm
  rw [hdiag z, hdiag (Complex.exp z), Matrix.exp_diagonal, hv]

omit [Fintype n] in
private theorem real_smul_one_matrix (t : ℝ) :
    t • (1 : Matrix n n ℂ) = (t : ℂ) • (1 : Matrix n n ℂ) := by
  exact (algebraMap_smul ℝ t (1 : Matrix n n ℂ)).symm

private theorem exists_pow_mul_exp_neg_bound (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-b * t) ≤ C := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-b * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb
  have htail : ∀ᶠ t in atTop, t ^ k * Real.exp (-b * t) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨R, hR⟩ := eventually_atTop.1 htail
  refine ⟨max 1 (max R 0 ^ k), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro t ht
  by_cases hRt : R ≤ t
  · exact (hR t hRt).le.trans (le_max_left _ _)
  have hpow : t ^ k ≤ max R 0 ^ k :=
    pow_le_pow_left₀ ht ((le_of_not_ge hRt).trans (le_max_left _ _)) _
  have he : Real.exp (-b * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp_of_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht)
  calc
    t ^ k * Real.exp (-b * t) ≤ t ^ k * 1 :=
      mul_le_mul_of_nonneg_left he (pow_nonneg ht _)
    _ ≤ max 1 (max R 0 ^ k) := by simpa only [mul_one] using hpow.trans (le_max_right _ _)

private theorem jordanShift_pow_eq_zero (d : ℕ) :
    (jordanBlock d (0 : ℂ)) ^ d = 0 := by
  have h (k : ℕ) (i j : Fin d) (hij : j.val < i.val + k) :
      ((jordanBlock d (0 : ℂ)) ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      have hne : i ≠ j := by
        rintro rfl
        omega
      simp [hne]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hir : i.val + 1 = r.val
      · rw [ih r j (by omega), mul_zero]
      · simp [jordanBlock_apply, hir]
  apply Matrix.ext
  intro i j
  exact h d i j (by have := j.isLt; omega)

private theorem exists_damped_exp_bound_of_pow_eq_zero {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] (N : R) {d : ℕ} (hN : N ^ d = 0)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      Real.exp (-b * t) * ‖NormedSpace.exp (t • N)‖ ≤ C := by
  choose c hc₀ hc using fun k : ℕ ↦ exists_pow_mul_exp_neg_bound k hb
  let a (k : ℕ) : ℝ := ‖(k.factorial : ℝ)⁻¹‖ * ‖N ^ k‖
  refine ⟨∑ k ∈ Finset.range d, a k * c k,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by dsimp [a]; positivity) (hc₀ k), ?_⟩
  intro t ht
  have hsum : NormedSpace.exp (t • N) =
      ∑ k ∈ Finset.range d, (k.factorial : ℝ)⁻¹ • (t • N) ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine tsum_eq_sum (s := Finset.range d) fun k hk ↦ ?_
    have hn : d ≤ k := Nat.le_of_not_gt fun h ↦ hk (Finset.mem_range.mpr h)
    rw [smul_pow, pow_eq_zero_of_le hn hN, smul_zero, smul_zero]
  rw [hsum]
  calc
    _ ≤ Real.exp (-b * t) * ∑ k ∈ Finset.range d, ‖(k.factorial : ℝ)⁻¹ • (t • N) ^ k‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
    _ = ∑ k ∈ Finset.range d, a k * (t ^ k * Real.exp (-b * t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [a]
      rw [smul_pow, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg ht k)]
      ring
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hc k t ht) (by dsimp [a]; positivity)

private theorem exists_norm_exp_jordanBlock_le (d : ℕ) (z : ℂ) {α : ℝ} (hz : z.re < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • jordanBlock d z)‖ ≤ C * Real.exp (α * t) := by
  let N := jordanBlock d (0 : ℂ)
  obtain ⟨C, hC, hbound⟩ := exists_damped_exp_bound_of_pow_eq_zero N
    (jordanShift_pow_eq_zero d) (sub_pos.mpr hz)
  have hsplit : jordanBlock d z = z • (1 : Matrix (Fin d) (Fin d) ℂ) + N := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [N, jordanBlock_apply]
    · simp [N, jordanBlock_apply, hij]
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hscalar : t • (z • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((t : ℂ) * z) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [← smul_assoc]
    rfl
  have hcomm : Commute (((t : ℂ) * z) • (1 : Matrix (Fin d) (Fin d) ℂ)) (t • N) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hre : ((t : ℂ) * z).re = z.re * t := by simp [Complex.mul_re, mul_comm]
  have he : Real.exp (z.re * t) = Real.exp (-(α - z.re) * t) * Real.exp (α * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, smul_add, hscalar, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_complex,
    smul_mul_assoc, one_mul, norm_smul, Complex.norm_exp, hre, he]
  calc
    _ = (Real.exp (-(α - z.re) * t) * ‖NormedSpace.exp (t • N)‖) * Real.exp (α * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_nonneg _)

private theorem matrixExp_reindex {i : Type*} [Fintype i] [DecidableEq i]
    (e : i ≃ n) (X : Matrix i i ℂ) :
    NormedSpace.exp (Matrix.reindex e e X) = Matrix.reindex e e (NormedSpace.exp X) := by
  let re : Matrix i i ℂ →+* Matrix n n ℂ :=
    { toFun := Matrix.reindex e e
      map_zero' := rfl
      map_add' _ _ := rfl
      map_one' := Matrix.ext fun j k ↦ by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
          e.symm.injective.eq_iff]
      map_mul' U V := Matrix.ext fun j k ↦ by
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Equiv.sum_comp e.symm (fun l ↦ U (e.symm j) l * V l (e.symm k))).symm }
  have hre : Continuous re := by
    change Continuous (fun Y : Matrix i i ℂ ↦ fun j k : n ↦ Y (e.symm j) (e.symm k))
    exact continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply (e.symm k)).comp (continuous_apply (e.symm j))
  exact (NormedSpace.map_exp re hre X).symm

omit [DecidableEq n] in
private theorem norm_matrix_le_card_mul_of_entries (X : Matrix n m ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖X i j‖ ≤ b) : ‖X‖ ≤ (Fintype.card m : ℝ) * b := by
  let c : ℝ≥0 := ⟨b, hb⟩
  have H : (Finset.univ.sup fun i ↦ ∑ j, ‖X i j‖₊) ≤ (Fintype.card m : ℝ≥0) * c := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      _ ≤ ∑ _j : m, c := Finset.sum_le_sum fun j _ ↦ h i j
      _ = _ := by simp [nsmul_eq_mul]
  calc
    ‖X‖ = ((Finset.univ.sup fun i ↦ ∑ j, ‖X i j‖₊ : ℝ≥0) : ℝ) := Matrix.linfty_opNorm_def X
    _ ≤ (((Fintype.card m : ℝ≥0) * c : ℝ≥0) : ℝ) := H
    _ = _ := by rw [NNReal.coe_mul, NNReal.coe_natCast]; rfl

private theorem isRoot_charpoly_jordan_blocks {k : ℕ} (d : Fin k → ℕ) (z : Fin k → ℂ)
    (i : Fin k) (hi : 0 < d i) :
    (Matrix.blockDiagonal' (fun j ↦ jordanBlock (d j) (z j))).charpoly.IsRoot (z i) := by
  classical
  let ι := Σ j, Fin (d j)
  let J : Matrix ι ι ℂ := Matrix.blockDiagonal' (fun j ↦ jordanBlock (d j) (z j))
  let a₀ : Fin (d i) := ⟨0, hi⟩
  let q : ι := ⟨i, a₀⟩
  let v : ι → ℂ := Pi.single q 1
  let Q : Matrix ι ι ℂ := Matrix.scalar ι (z i) - J
  have hcol (a : ι) : J a q = Matrix.scalar ι (z i) a q := by
    rcases a with ⟨j, a⟩
    by_cases hji : j = i
    · subst j
      have hsame : (⟨i, a⟩ : ι) = ⟨i, a₀⟩ ↔ a = a₀ :=
        ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ congrArg (Sigma.mk i) h⟩
      simp [J, q, jordanBlock_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hsame, a₀]
    · have hne : (⟨j, a⟩ : ι) ≠ q := fun h ↦ hji (congrArg Sigma.fst h)
      have hzero : J ⟨j, a⟩ q = 0 :=
        Matrix.blockDiagonal'_apply_ne (fun l : Fin k ↦ jordanBlock (d l) (z l)) a a₀ hji
      simp [hzero, Matrix.scalar_apply, hne]
  have hker : Q *ᵥ v = 0 := by
    funext a
    dsimp only [v]
    rw [Matrix.mulVec_single_one]
    change Matrix.scalar ι (z i) a q - J a q = 0
    exact sub_eq_zero.mpr (hcol a).symm
  change J.charpoly.IsRoot (z i)
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  change Q.det = 0
  by_contra hdet
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hv : v = 0 := hinj (hker.trans (Matrix.mulVec_zero Q).symm)
  have hq := congrFun hv q
  simp [v] at hq

/-- For a finite complex square matrix `A`, if every eigenvalue has real part strictly less
than `α`, then `‖exp (t • A)‖ ≤ M exp (αt)` for all `t ≥ 0` and some `M ≥ 1`. The norm is
the operator norm induced by the vector supremum norm, and eigenvalues are the roots of the
characteristic polynomial. -/
theorem _root_.Matrix.exists_norm_exp_smul_le (A : Matrix n n ℂ) {α : ℝ}
    (hα : ∀ z : ℂ, A.charpoly.IsRoot z → z.re < α) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t) := by
  classical
  rcases isEmpty_or_nonempty n with hn | _
  · refine ⟨1, le_rfl, fun t _ ↦ ?_⟩
    have hz : NormedSpace.exp (t • A) = 0 := Matrix.ext fun i _ ↦ (hn.false i).elim
    simpa only [hz, norm_zero, one_mul] using Real.exp_nonneg (α * t)
  obtain ⟨k, d, z, P, e, hd, hP, hA⟩ :=
    MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted.exists_jordan_normal_form_of_splits
      A (IsAlgClosed.splits _)
  let J := Matrix.blockDiagonal' (fun i ↦ jordanBlock (d i) (z i))
  change A = P * Matrix.reindex e e J * P⁻¹ at hA
  have hchar : A.charpoly = J.charpoly := by
    rw [hA, Matrix.charpoly_mul_comm (P * Matrix.reindex e e J) P⁻¹, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.one_mul, Matrix.charpoly_reindex]
  have hz (i : Fin k) : (z i).re < α :=
    hα (z i) (hchar.symm ▸ isRoot_charpoly_jordan_blocks d z i (hd i))
  choose c hc₀ hc using fun i : Fin k ↦ exists_norm_exp_jordanBlock_le (d i) (z i) (hz i)
  let C := ∑ i, c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hc₀ i
  let X (t : ℝ) := Matrix.blockDiagonal' (fun i ↦ NormedSpace.exp (t • jordanBlock (d i) (z i)))
  have hentry (t : ℝ) (ht : 0 ≤ t) (a b : Σ i, Fin (d i)) :
      ‖X t a b‖ ≤ C * Real.exp (α * t) := by
    rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      dsimp only [X]
      rw [Matrix.blockDiagonal'_apply_eq]
      exact (Matrix.norm_apply_le_linfty_opNorm _ a b).trans ((hc i t ht).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hc₀ j) (Finset.mem_univ i)) (Real.exp_nonneg _)))
    · dsimp only [X]
      rw [Matrix.blockDiagonal'_apply_ne
        (fun j : Fin k ↦ NormedSpace.exp (t • jordanBlock (d j) (z j))) a b hij, norm_zero]
      exact mul_nonneg hC (Real.exp_nonneg _)
  let M : ℝ := ‖P‖ * ((Fintype.card n : ℝ) * C) * ‖P⁻¹‖
  refine ⟨max 1 M, le_max_left _ _, fun t ht ↦ ?_⟩
  have hexpJ : NormedSpace.exp (t • Matrix.reindex e e J) = Matrix.reindex e e (X t) := by
    calc
      _ = NormedSpace.exp (Matrix.reindex e e (t • J)) := rfl
      _ = Matrix.reindex e e (NormedSpace.exp (t • J)) := matrixExp_reindex e _
      _ = _ := by
        simp only [J, X, ← Matrix.blockDiagonal'_smul, Matrix.exp_blockDiagonal']
        congr 2
        funext i
        let f := Pi.evalRingHom (fun j : Fin k ↦ Matrix (Fin (d j)) (Fin (d j)) ℂ) i
        have hf : Continuous f := continuous_apply i
        exact NormedSpace.map_exp f hf _
  have hnormX : ‖Matrix.reindex e e (X t)‖ ≤ (Fintype.card n : ℝ) * (C * Real.exp (α * t)) :=
    norm_matrix_le_card_mul_of_entries _ (mul_nonneg hC (Real.exp_nonneg _))
      (fun a b ↦ hentry t ht (e.symm a) (e.symm b))
  rw [hA, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ hP, hexpJ]
  calc
    _ ≤ (‖P‖ * ‖Matrix.reindex e e (X t)‖) * ‖P⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖P‖ * ((Fintype.card n : ℝ) * (C * Real.exp (α * t)))) * ‖P⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnormX (norm_nonneg _)) (norm_nonneg _)
    _ = M * Real.exp (α * t) := by dsimp only [M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

section Linearity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem hasLaplace_map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F)
    {f : ℝ → E} {s : ℂ} {v : E} (hf : HasLaplace f s v) :
    HasLaplace (fun t ↦ L (f t)) s (L v) := by
  obtain ⟨hi, hv⟩ := hf
  unfold LaplaceConvergent at hi
  refine ⟨?_, ?_⟩
  · unfold LaplaceConvergent IntegrableOn
    simpa only [Function.comp_apply, map_smul] using L.integrable_comp hi
  · rw [← hv]
    unfold laplace
    simpa only [Function.comp_apply, map_smul] using L.integral_comp_comm hi

private theorem hasLaplace_congr_Ioi {f g : ℝ → E} {s : ℂ} {v : E}
    (hf : HasLaplace f s v) (hfg : EqOn f g (Ioi 0)) : HasLaplace g s v := by
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • f t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • g t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ congrArg (_ • ·) (hfg ht)
  unfold HasLaplace LaplaceConvergent laplace at hf ⊢
  exact ⟨hf.1.congr heq, (integral_congr_ae heq).symm.trans hf.2⟩

end Linearity

private theorem nonneg_of_norm_le_exp_on_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {M α : ℝ} (h : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (α * t)) :
    0 ≤ M := by
  simpa only [mul_zero, Real.exp_zero, mul_one] using (norm_nonneg (f 0)).trans (h 0 le_rfl)

private theorem continuous_matrixExp_smul (A : Matrix n n ℂ) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Suppose `‖exp (t • A)‖ ≤ M exp (αt)` for all `t ≥ 0` in the operator norm induced by the
vector supremum norm. For `s.re > α`, `sI - A` is invertible and the absolutely convergent
Laplace transform of `t ↦ exp (t • A)` is `(sI - A)⁻¹`. -/
theorem hasLaplace_matrixExp (A : Matrix n n ℂ) {M α : ℝ}
    (hA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t))
    {s : ℂ} (hs : α < s.re) :
    IsUnit (s • (1 : Matrix n n ℂ) - A) ∧
      HasLaplace (fun t : ℝ ↦ NormedSpace.exp (t • A)) s (s • (1 : Matrix n n ℂ) - A)⁻¹ := by
  let F (t : ℝ) := NormedSpace.exp (t • A)
  have hF : Continuous F := continuous_matrixExp_smul A
  let M' := max M (‖A‖ * M)
  have hM' : 0 ≤ M' := (nonneg_of_norm_le_exp_on_nonneg hA).trans (le_max_left _ _)
  have hbounds (t : ℝ) (ht : 0 ≤ t) :
      ‖F t‖ ≤ M' * Real.exp (α * t) ∧ ‖A * F t‖ ≤ M' * Real.exp (α * t) := by
    refine ⟨(hA t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)), ?_⟩
    calc
      ‖A * F t‖ ≤ ‖A‖ * ‖F t‖ := norm_mul_le _ _
      _ ≤ ‖A‖ * (M * Real.exp (α * t)) := mul_le_mul_of_nonneg_left (hA t ht) (norm_nonneg _)
      _ = (‖A‖ * M) * Real.exp (α * t) := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hder (t : ℝ) : HasDerivAt F (A * F t) t := hasDerivAt_exp_smul_const' A t
  obtain ⟨hc, _, hid⟩ := laplace_deriv_of_norm_le_exp F (fun t ↦ A * F t)
    (fun t _ ↦ (hder t).hasDerivWithinAt) (continuous_const.mul hF).continuousOn hM' hbounds hs
  have hm : laplace (fun t ↦ A * F t) s = A * laplace F s :=
    (hasLaplace_map (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) A)
      (show HasLaplace F s (laplace F s) from ⟨hc, rfl⟩)).2
  have hzero : F 0 = 1 := by simp [F]
  rw [hm, hzero] at hid
  have hr : (s • (1 : Matrix n n ℂ) - A) * laplace F s = 1 := by
    rw [sub_mul, smul_mul_assoc, one_mul, hid, sub_sub_cancel]
  exact ⟨IsUnit.of_mul_eq_one _ hr, hc, (Matrix.inv_eq_right_inv hr).symm⟩

private def mulVecCLM (A : Matrix n m ℂ) : (m → ℂ) →L[ℂ] (n → ℂ) :=
  (Matrix.mulVecLin A).mkContinuous ‖A‖ (Matrix.linfty_opNorm_mulVec A)

private def mulVecBilinear : Matrix n m ℂ →L[ℂ] (m → ℂ) →L[ℂ] (n → ℂ) := by
  let L : Matrix n m ℂ →ₗ[ℂ] (m → ℂ) →L[ℂ] (n → ℂ) :=
    { toFun := mulVecCLM
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun v ↦ Matrix.add_mulVec A B v
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun v ↦ Matrix.smul_mulVec c A v }
  refine L.mkContinuous 1 fun A ↦ ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (Matrix.linfty_opNorm_mulVec A)

/-- For nonnegative time `t`, the state of a linear system with state matrix `A`, input
matrix `B`, initial state `x₀` and input `u` is
$x(t) = e^{tA} x_0 + \int_0^t e^{(t-\tau)A} (B u(\tau))\,d\tau$.
The integral is the interval Bochner integral. -/
def _root_.ControlTheory.stateResponse (A : Matrix n n ℂ) (B : Matrix n m ℂ) (x₀ : n → ℂ)
    (u : ℝ → m → ℂ) (t : ℝ) : n → ℂ :=
  NormedSpace.exp (t • A) *ᵥ x₀ +
    ∫ τ in 0..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)

/-- Use the vector supremum norm and its induced matrix operator norm. Let `u` be locally
Bochner integrable on `[0, ∞)`, and suppose that `‖exp (r • A)‖ ≤ M exp (αr)` and
`‖u r‖ ≤ K exp (βr)` for all `r ≥ 0`. Then the variation-of-constants state at each `t ≥ 0`
has norm at most `M * (‖x₀‖ + K * ‖B‖ * t) * exp (max α β * t)`. -/
theorem _root_.ControlTheory.norm_stateResponse_le (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (x₀ : n → ℂ) {u : ℝ → m → ℂ} {M α K β : ℝ}
    (hA : ∀ r : ℝ, 0 ≤ r → ‖NormedSpace.exp (r • A)‖ ≤ M * Real.exp (α * r))
    (hu : LocallyIntegrableOn u (Ici 0))
    (hU : ∀ r : ℝ, 0 ≤ r → ‖u r‖ ≤ K * Real.exp (β * r)) {t : ℝ} (ht : 0 ≤ t) :
    ‖ControlTheory.stateResponse A B x₀ u t‖ ≤
      M * (‖x₀‖ + K * ‖B‖ * t) * Real.exp (max α β * t) := by
  let γ := max α β
  let g (τ : ℝ) := NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)
  let Q := M * K * ‖B‖ * Real.exp (γ * t)
  have hM₀ := nonneg_of_norm_le_exp_on_nonneg hA
  have hK := nonneg_of_norm_le_exp_on_nonneg hU
  have hbound (τ : ℝ) (hτ : τ ∈ Ioc 0 t) : ‖g τ‖ ≤ Q := by
    have hτ₀ : 0 ≤ τ := hτ.1.le
    have hdiff : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
    have he : Real.exp (α * (t - τ)) * Real.exp (β * τ) ≤ Real.exp (γ * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp_of_le
      calc
        _ ≤ γ * (t - τ) + γ * τ := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ₀)
        _ = _ := by ring
    calc
      ‖g τ‖ ≤ ‖NormedSpace.exp ((t - τ) • A)‖ * (‖B‖ * ‖u τ‖) :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _))
      _ ≤ (M * Real.exp (α * (t - τ))) * (‖B‖ * (K * Real.exp (β * τ))) :=
        mul_le_mul (hA _ hdiff) (mul_le_mul_of_nonneg_left (hU τ hτ₀) (norm_nonneg B))
          (by positivity) (by positivity)
      _ = M * K * ‖B‖ * (Real.exp (α * (t - τ)) * Real.exp (β * τ)) := by ring
      _ ≤ Q := mul_le_mul_of_nonneg_left he (by positivity)
  have huI : IntegrableOn u (Ioc 0 t) :=
    (hu.integrableOn_compact_subset (t := Icc 0 t) Icc_subset_Ici_self
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun _ : ℝ ↦ Q) (Ioc 0 t) :=
    ((continuous_const : Continuous (fun _ : ℝ ↦ Q)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hgMeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) := by
    let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix n n ℂ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (n → n → ℂ))
    exact (mulVecBilinear (n := n) (m := n)).aestronglyMeasurable_comp₂
      ((continuous_matrixExp_smul A).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      ((mulVecCLM B).integrable_comp huI).aestronglyMeasurable
  have hae : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), ‖g τ‖ ≤ Q :=
    (ae_restrict_mem measurableSet_Ioc).mono hbound
  have hgI : IntegrableOn g (Ioc 0 t) := hconst.mono' hgMeas hae
  have hI : ‖∫ τ in 0..t, g τ‖ ≤ Q * t := by
    rw [intervalIntegral.integral_of_le ht]
    calc
      ‖∫ τ in Ioc 0 t, g τ‖ ≤ ∫ τ in Ioc 0 t, ‖g τ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _τ in Ioc 0 t, Q := integral_mono_ae hgI.norm hconst hae
      _ = _ := by simp [Measure.real, Real.volume_Ioc, ht, smul_eq_mul, mul_comm]
  have hExp : Real.exp (α * t) ≤ Real.exp (γ * t) :=
    Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  change ‖NormedSpace.exp (t • A) *ᵥ x₀ + (∫ τ in 0..t, g τ)‖ ≤ _
  calc
    _ ≤ ‖NormedSpace.exp (t • A) *ᵥ x₀‖ + ‖∫ τ in 0..t, g τ‖ := norm_add_le _ _
    _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖x₀‖ + Q * t :=
      add_le_add (Matrix.linfty_opNorm_mulVec _ _) hI
    _ ≤ (M * Real.exp (γ * t)) * ‖x₀‖ + Q * t := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((hA t ht).trans (mul_le_mul_of_nonneg_left hExp hM₀)) (norm_nonneg x₀)) le_rfl
    _ = _ := by dsimp only [Q, γ]; ring

-- Extend a locally integrable signal by zero, including across the endpoint.
private theorem locallyIntegrable_indicator_Ici {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : LocallyIntegrableOn f (Ici 0)) :
    LocallyIntegrable ((Ici (0 : ℝ)).indicator f) volume := by
  intro t
  let S := Icc (t - 1) (t + 1)
  have hS : IsCompact S := isCompact_Icc
  have h₁ : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hi : IntegrableOn f (Ici 0 ∩ S) :=
    hf.integrableOn_compact_subset inter_subset_left
      (hS.of_isClosed_subset (isClosed_Ici.inter isClosed_Icc) inter_subset_right)
  refine ⟨S, h₁, ?_⟩
  change Integrable ((Ici (0 : ℝ)).indicator f) (volume.restrict S)
  apply (integrable_indicator_iff measurableSet_Ici).2
  simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_Ici, inter_comm] using hi

/-- Use the vector supremum norm and its induced matrix operator norm. Let `u` be locally
Bochner integrable on `[0, ∞)`, and suppose that `‖exp (t • A)‖ ≤ M exp (αt)` and
`‖u t‖ ≤ K exp (βt)` for all `t ≥ 0`. If `s.re > max α β`, the input and the
variation-of-constants state have absolutely convergent Laplace transforms, and the state
transform is `(sI - A)⁻¹ (x₀ + B û(s))` for arbitrary initial state `x₀`. -/
theorem hasLaplace_stateResponse (A : Matrix n n ℂ) (B : Matrix n m ℂ) (x₀ : n → ℂ)
    {u : ℝ → m → ℂ} {M α K β : ℝ}
    (hA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t))
    (hu : LocallyIntegrableOn u (Ici 0))
    (hU : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (β * t))
    {s : ℂ} (hs : max α β < s.re) :
    LaplaceConvergent u s ∧
      HasLaplace (ControlTheory.stateResponse A B x₀ u) s
      ((s • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ (x₀ + B *ᵥ laplace u s)) := by
  let R := (s • (1 : Matrix n n ℂ) - A)⁻¹
  let F (t : ℝ) := NormedSpace.exp (t • A)
  let E := (Ici (0 : ℝ)).indicator F
  let U := (Ici (0 : ℝ)).indicator u
  let V (t : ℝ) := B *ᵥ U t
  let _ : IsNormableSpace ℂ (Matrix n n ℂ) := inferInstanceAs (IsNormableSpace ℂ (n → n → ℂ))
  let L := (mulVecBilinear (n := n) (m := n)).flip
  have hK := nonneg_of_norm_le_exp_on_nonneg hU
  have huL := laplaceConvergent_of_norm_le_exp u β K
    (hu.mono_set Ioi_subset_Ici_self).aestronglyMeasurable hK hU ((le_max_right α β).trans_lt hs)
  have hFL : HasLaplace F s R := (hasLaplace_matrixExp A hA ((le_max_left α β).trans_lt hs)).2
  have hEL : HasLaplace E s R := hasLaplace_congr_Ioi hFL fun _ ht ↦
    (indicator_of_mem (Ioi_subset_Ici_self ht) F).symm
  have hUL : HasLaplace U s (laplace u s) := hasLaplace_congr_Ioi ⟨huL, rfl⟩ fun _ ht ↦
    (indicator_of_mem (Ioi_subset_Ici_self ht) u).symm
  have hVL : HasLaplace V s (B *ᵥ laplace u s) := hasLaplace_map (mulVecCLM B) hUL
  let matNorm : NormedAddCommGroup (Matrix n n ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : ContinuousENorm (Matrix n n ℂ) :=
    matNorm.toSeminormedAddCommGroup.toSeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  have heLoc : LocallyIntegrable E volume := locallyIntegrable_indicator_Ici
    ((continuous_matrixExp_smul A).continuousOn.locallyIntegrableOn measurableSet_Ici)
  have huLoc : LocallyIntegrable U volume := locallyIntegrable_indicator_Ici hu
  have hvLoc : LocallyIntegrable V volume := by
    intro t
    obtain ⟨S, hS, hi⟩ := huLoc t
    exact ⟨S, hS, (mulVecCLM B).integrable_comp hi⟩
  have he0 (t : ℝ) (ht : t < 0) : E t = 0 := indicator_of_notMem (notMem_Ici.mpr ht) _
  have hv0 (t : ℝ) (ht : t < 0) : V t = 0 := by
    change B *ᵥ U t = 0
    rw [show U t = 0 from indicator_of_notMem (notMem_Ici.mpr ht) _, Matrix.mulVec_zero]
  let N := max (‖B‖ * K) M
  have hN : 0 ≤ N := (nonneg_of_norm_le_exp_on_nonneg hA).trans (le_max_right _ _)
  have hcommon : ∀ᵐ t ∂volume.restrict (Ici 0),
      ‖V t‖ ≤ N * Real.exp (max α β * t) ∧ ‖E t‖ ≤ N * Real.exp (max α β * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ha : Real.exp (α * t) ≤ Real.exp (max α β * t) :=
      Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
    have hb : Real.exp (β * t) ≤ Real.exp (max α β * t) :=
      Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    constructor
    · change ‖B *ᵥ U t‖ ≤ _
      rw [show U t = u t from indicator_of_mem ht _]
      calc
        _ ≤ ‖B‖ * ‖u t‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ ‖B‖ * (K * Real.exp (β * t)) := mul_le_mul_of_nonneg_left (hU t ht) (norm_nonneg _)
        _ = (‖B‖ * K) * Real.exp (β * t) := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul (le_max_left _ _) hb (Real.exp_nonneg _) hN
    · rw [show E t = F t from indicator_of_mem ht _]
      exact (hA t ht).trans (mul_le_mul (le_max_right _ _) ha (Real.exp_nonneg _) hN)
  have hconv := (MetaMathlibExt.hasLaplace_posConvolution L hvLoc heLoc hv0 he0 hN hcommon hs).2.2
  rw [hVL.2, hEL.2] at hconv
  have hhom : HasLaplace (fun t ↦ F t *ᵥ x₀) s (R *ᵥ x₀) :=
    hasLaplace_map ((mulVecBilinear (n := n) (m := n)).flip x₀) hFL
  have hconv' : HasLaplace (posConvolution V E (L.bilinearRestrictScalars ℝ)) s
      (R *ᵥ (B *ᵥ laplace u s)) := hconv
  refine ⟨huL, ?_⟩
  rw [Matrix.mulVec_add]
  have hadd := _root_.hasLaplace_add hhom.1 hconv'.1
  rw [hhom.2, hconv'.2] at hadd
  apply hasLaplace_congr_Ioi hadd
  intro t ht
  have hct : posConvolution V E (L.bilinearRestrictScalars ℝ) volume t =
      ∫ τ in 0..t, F (t - τ) *ᵥ (B *ᵥ u τ) := by
    rw [posConvolution, indicator_of_mem ht]
    simp only [intervalIntegral.integral_of_le ht.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro τ hτ
    change E (t - τ) *ᵥ (B *ᵥ U τ) = _
    rw [show E (t - τ) = F (t - τ) from indicator_of_mem (sub_nonneg.mpr hτ.2) _,
      show U τ = u τ from indicator_of_mem hτ.1.le _]
  change F t *ᵥ x₀ + posConvolution V E (L.bilinearRestrictScalars ℝ) volume t = _
  exact congrArg (fun w ↦ F t *ᵥ x₀ + w) hct

omit [DecidableEq n] in
/-- The output `Cx + Du` has absolutely convergent Laplace transform `C x̂ + D û` wherever both
the state and input transforms converge absolutely. -/
theorem hasLaplace_matrix_output (C : Matrix p n ℂ) (D : Matrix p m ℂ)
    {x : ℝ → n → ℂ} {u : ℝ → m → ℂ} {s : ℂ}
    (hx : LaplaceConvergent x s) (hu : LaplaceConvergent u s) :
    HasLaplace (fun t ↦ C *ᵥ x t + D *ᵥ u t) s (C *ᵥ laplace x s + D *ᵥ laplace u s) := by
  have hCx : HasLaplace (fun t ↦ C *ᵥ x t) s (C *ᵥ laplace x s) :=
    hasLaplace_map (mulVecCLM C) ⟨hx, rfl⟩
  have hDu : HasLaplace (fun t ↦ D *ᵥ u t) s (D *ᵥ laplace u s) :=
    hasLaplace_map (mulVecCLM D) ⟨hu, rfl⟩
  have hsum := _root_.hasLaplace_add hCx.1 hDu.1
  rw [hCx.2, hDu.2] at hsum
  exact hasLaplace_congr_Ioi hsum (fun t _ ↦ Pi.add_apply _ _ t)

/-- Use the vector supremum norm and its induced matrix operator norm. Let `u` be locally
Bochner integrable on `[0, ∞)`, and suppose that `‖exp (t • A)‖ ≤ M exp (αt)` and
`‖u t‖ ≤ K exp (βt)` for all `t ≥ 0`. For zero initial state and `s.re > max α β`,
the output `y = Cx + Du` has absolutely convergent transform
`ŷ(s) = (C (sI - A)⁻¹ B + D) û(s)`, where `x` is the variation-of-constants state
and `û(s)` is the transform of the input. -/
theorem hasLaplace_zeroState_output (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (D : Matrix p m ℂ) {u : ℝ → m → ℂ} {M α K β : ℝ}
    (hA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t))
    (hu : LocallyIntegrableOn u (Ici 0))
    (hU : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (β * t))
    {s : ℂ} (hs : max α β < s.re) :
    HasLaplace (fun t ↦ C *ᵥ ControlTheory.stateResponse A B 0 u t + D *ᵥ u t) s
      ((C * (s • (1 : Matrix n n ℂ) - A)⁻¹ * B + D) *ᵥ laplace u s) := by
  obtain ⟨huL, hx⟩ := hasLaplace_stateResponse A B 0 hA hu hU hs
  have hy := hasLaplace_matrix_output C D hx.1 huL
  rw [hx.2, zero_add] at hy
  simpa only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hy

/-- Invertibility alone does not suffice for Laplace convergence: in dimension one, `A = 1` and
`s = 1/2` give an invertible `sI - A` but the integrand is the growing exponential `exp (t/2)`. -/
theorem invertible_not_laplaceConvergent :
    IsUnit ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1) ∧
      ¬ LaplaceConvergent (fun t : ℝ ↦ NormedSpace.exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        (1 / 2 : ℂ) := by
  constructor
  · have heq : (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 =
        algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) ((1 / 2 : ℂ) - 1) := by
      rw [map_sub, map_one, Algebra.algebraMap_eq_smul_one]
    rw [heq]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (1 / 2 : ℂ) - 1 ≠ 0)).map _
  · intro h
    unfold LaplaceConvergent at h
    have hnorm (t : ℝ) :
        ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) •
          NormedSpace.exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ = Real.exp (t / 2) := by
      rw [real_smul_one_matrix, exp_smul_one_complex, smul_smul, ← Complex.exp_add,
        norm_smul, norm_one, mul_one, Complex.norm_exp]
      congr 1
      rw [show -(1 / 2 : ℂ) * (t : ℂ) + (t : ℂ) = ((t / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
      unfold IntegrableOn at h ⊢
      refine h.norm.mono' continuous_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_one, hnorm, ← Real.exp_zero]
      exact Real.exp_le_exp_of_le (div_nonneg ht.le (by norm_num))
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 0) (s := 0) (by norm_num)
      (by simpa only [Real.rpow_zero] using hone)

/-- **Laplace transform of the matrix exponential and of the state of a linear system.**

In the supremum vector norm and induced matrix norm:

* A bound `‖e^{tA}‖ ≤ M e^{αt}` on `t ≥ 0` exists with `M ≥ 1` when `α` is strictly above every
  eigenvalue real part.
* Given such a bound, `sI - A` is invertible and the absolutely convergent transform of `e^{tA}`
  is its inverse for `Re s > α`.
* For locally integrable `u` on `[0, ∞)` with `‖u(t)‖ ≤ K e^{βt}` on `t ≥ 0` and `K ≥ 0`,
  the variation-of-constants state has norm at most `M (‖x₀‖ + K ‖B‖ t) e^{max(α,β)t}` on
  `t ≥ 0`. For `Re s > max(α,β)`, the input and state transforms converge absolutely and
  `x̂ = (sI - A)⁻¹ (x₀ + B û)`.
* The transform of `y = Cx + Du` is `C x̂ + D û` there. At `x₀ = 0`,
  `ŷ = (C (sI - A)⁻¹ B + D) û`.
* In dimension one with `A = 1` and `s = 1/2`, the matrix `sI - A` is invertible but the transform
  of `e^{tA}` does not converge.

Source: Sontag, *Mathematical Control Theory*, 2nd ed., §7.4, pp. 332–334, for the transform of
exponentially bounded matrix functions, the derivative rule, and the zero-state transfer method.
The exact bounds, resolvent, nonzero-initial-state formula and counterexample are derived here. -/
theorem laplace_matrixExp_and_state (A : Matrix n n ℂ) (α : ℝ) :
    ((∀ z : ℂ, A.charpoly.IsRoot z → z.re < α) →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t)) ∧
    (∀ M : ℝ, 1 ≤ M →
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ M * Real.exp (α * t)) →
      (∀ s : ℂ, α < s.re → IsUnit (s • (1 : Matrix n n ℂ) - A) ∧
        HasLaplace (fun t : ℝ ↦ NormedSpace.exp (t • A)) s (s • (1 : Matrix n n ℂ) - A)⁻¹) ∧
      (∀ (B : Matrix n m ℂ) (x₀ : n → ℂ) (u : ℝ → m → ℂ) (K β : ℝ),
        0 ≤ K → LocallyIntegrableOn u (Ici 0) →
        (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (β * t)) →
        let x := ControlTheory.stateResponse A B x₀ u
        (∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M * (‖x₀‖ + K * ‖B‖ * t) * Real.exp (max α β * t)) ∧
        ∀ s : ℂ, max α β < s.re →
          let R := (s • (1 : Matrix n n ℂ) - A)⁻¹
          LaplaceConvergent u s ∧ HasLaplace x s (R *ᵥ (x₀ + B *ᵥ laplace u s)) ∧
          ∀ (C : Matrix p n ℂ) (D : Matrix p m ℂ),
            HasLaplace (fun t ↦ C *ᵥ x t + D *ᵥ u t) s (C *ᵥ laplace x s + D *ᵥ laplace u s) ∧
            (x₀ = 0 → HasLaplace (fun t ↦ C *ᵥ x t + D *ᵥ u t) s
              ((C * R * B + D) *ᵥ laplace u s)))) ∧
    (IsUnit ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1) ∧
      ¬ LaplaceConvergent (fun t : ℝ ↦ NormedSpace.exp (t • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        (1 / 2 : ℂ)) := by
  refine ⟨Matrix.exists_norm_exp_smul_le A, ?_, invertible_not_laplaceConvergent⟩
  intro M _hM hA
  refine ⟨fun _ hs ↦ hasLaplace_matrixExp A hA hs, ?_⟩
  intro B x₀ u K β _hK hu hU
  refine ⟨fun _ ht ↦ ControlTheory.norm_stateResponse_le A B x₀ hA hu hU ht, ?_⟩
  intro s hs
  obtain ⟨huL, hx⟩ := hasLaplace_stateResponse A B x₀ hA hu hU hs
  refine ⟨huL, hx, fun C D ↦ ⟨hasLaplace_matrix_output C D hx.1 huL, ?_⟩⟩
  intro h₀
  subst x₀
  exact hasLaplace_zeroState_output A B C D hA hu hU hs

end LaplaceTransform
