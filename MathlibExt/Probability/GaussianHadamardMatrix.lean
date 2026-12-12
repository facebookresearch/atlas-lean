/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import MathlibExt.Probability.MatrixConcentration
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation
import MathlibExt.LinearAlgebra.Matrix.HermitianDilation
import Mathlib.Data.Matrix.Basis
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Spectral norm tails for independent Gaussian matrix entries

The independent coordinates are flattened using `finProdFinEquiv`. Dilating each weighted
matrix unit gives a Hermitian Gaussian series whose variance matrix is diagonal.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator Pointwise
open MathlibExt.LinearAlgebra.Matrix.HermitianDilation
open MathlibExt.Probability.MatrixLaplaceTransform
open MathlibExt.Probability.MatrixConcentrationWanted

variable {m n : ℕ}

private theorem sum_by_entry {G : Type*} [AddCommMonoid G] (f : Fin (m * n) → G) :
    ∑ k, f k = ∑ i : Fin m, ∑ j : Fin n, f (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (finProdFinEquiv.sum_comp f).symm

private abbrev noiseMatrix (C : Matrix (Fin m) (Fin n) ℝ) (ω : Fin (m * n) → ℝ) :=
  C.hadamard (Matrix.of fun i j => ω (finProdFinEquiv (i, j)))

private abbrev weight (C : Matrix (Fin m) (Fin n) ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun i => ∑ j, C i j ^ 2) (fun j => ∑ i, C i j ^ 2)

private noncomputable def unitDilation (C : Matrix (Fin m) (Fin n) ℝ) (k : Fin (m * n)) :=
  let ij := finProdFinEquiv.symm k
  dilation (Matrix.single ij.1 ij.2 (C ij.1 ij.2 : ℂ))

private theorem series_eq_dilation (C : Matrix (Fin m) (Fin n) ℝ) (ω : Fin (m * n) → ℝ) :
    gaussianSeries (unitDilation C) ω = dilation ((noiseMatrix C ω).map Complex.ofReal) := by
  rw [gaussianSeries, sum_by_entry]
  ext (a | a) (b | b) <;>
    simp [unitDilation, dilation, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      Matrix.conjTranspose_apply, noiseMatrix, Matrix.map_apply, ite_and, mul_comm]

private theorem sum_squares_eq_diagonal (C : Matrix (Fin m) (Fin n) ℝ) :
    ∑ k, unitDilation C k * unitDilation C k = diagonal (fun i => (weight C i : ℂ)) := by
  rw [sum_by_entry]
  simp only [unitDilation, Equiv.symm_apply_apply, dilation_mul_self, conjTranspose_single,
    Complex.star_def, Complex.conj_ofReal, single_mul_single_same]
  ext (a | a) (b | b)
  · by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.single_apply, weight, sq, Finset.sum_ite_irrel]
    · have hn (i : Fin m) : ¬(i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
      simp [Matrix.sum_apply, hab, hn]
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply]
  · by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.single_apply, weight, sq]
    · have hn (j : Fin n) : ¬(j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
      simp [Matrix.sum_apply, hab, hn]

private theorem real_opNorm_le_dilation (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖B‖ ≤ ‖dilation (B.map Complex.ofReal)‖ := by
  change ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let D := dilation (B.map Complex.ofReal)
  let z : EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
    toLp 2 (Sum.elim (fun _ => 0) (fun j => (x j : ℂ)))
  have hz : ‖z‖ = ‖x‖ := by simp [z, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  have he : D.toEuclideanLin z = toLp 2 (Sum.elim
      (fun i => (B.toEuclideanLin x i : ℂ)) (fun _ : Fin n => 0)) := by
    ext (i | j)
    · change (∑ k, D (.inl i) k * z k) = ((∑ k, B i k * x k : ℝ) : ℂ)
      simp [D, z, dilation, Fintype.sum_sum_type, Matrix.map_apply]
    · change (∑ k, D (.inr j) k * z k) = 0
      simp [D, z, dilation, Fintype.sum_sum_type]
  have hn : ‖D.toEuclideanLin z‖ = ‖B.toEuclideanLin x‖ := by
    rw [he]
    simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  change ‖B.toEuclideanLin x‖ ≤ ‖D‖ * ‖x‖
  rw [← hz, ← hn]
  exact D.l2_opNorm_mulVec z

private theorem norm_dilation_le_lambdaMax [Nonempty (Fin m ⊕ Fin n)]
    (B : Matrix (Fin m) (Fin n) ℂ) : ‖dilation B‖ ≤ (isHermitian_dilation B).lambdaMax := by
  let J := fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℂ)
  have hJ : J * J = 1 := by simp [J, fromBlocks_multiply, fromBlocks_one]
  let u : (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ)ˣ := ⟨J, J, hJ, hJ⟩
  have hs : spectrum ℝ (-(dilation B)) = spectrum ℝ (dilation B) := by
    rw [← signature_mul_dilation_mul_signature B]
    exact spectrum.units_conjugate (u := u)
  apply (isHermitian_dilation B).isGreatest_spectrum_lambdaMax.2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (dilation B)
      (isHermitian_dilation B).isSelfAdjoint with h | h
  · exact h
  · rw [← hs, ← spectrum.neg_eq]
    exact h

/-- For a fixed real `m × n` matrix `C` with a nonempty combined row and column index set and
`m n` independent standard normal entries `Zᵢⱼ`, the probability that the Euclidean operator
norm of `C ⊙ Z` is at least `x ≥ 0` is at most `(m+n) exp(-x²/(2v))`. Here `v` is the maximum
of all row and column sums of squares of `C`. Independence is encoded by the product Gaussian
law on the entries. If `v = 0`, Lean's real division by zero gives the trivial bound `m+n`.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential
Algebra*, arXiv:1603.09730, Theorem 4.1; J. A. Tropp, *User-friendly tail bounds for sums of
random matrices*, §4.3. -/
theorem measureReal_norm_hadamard_gaussian_ge [Nonempty (Fin m ⊕ Fin n)]
    (C : Matrix (Fin m) (Fin n) ℝ) {x : ℝ} (hx : 0 ≤ x) :
    let v := sSup (Set.range (Sum.elim (fun i => ∑ j, C i j ^ 2) (fun j => ∑ i, C i j ^ 2)))
    (Measure.pi fun _ : Fin (m * n) => gaussianReal 0 1).real
        {ω | x ≤ ‖C.hadamard (Matrix.of fun i j => ω (finProdFinEquiv (i, j)))‖} ≤
      ((m : ℝ) + n) * Real.exp (-x ^ 2 / (2 * v)) := by
  intro v
  let A := unitDilation C
  have hA (k) : (A k).IsHermitian := isHermitian_dilation _
  have hY (ω) : (gaussianSeries A ω).IsHermitian := by
    rw [show gaussianSeries A ω = _ from series_eq_dilation C ω]
    exact isHermitian_dilation _
  have hV : (∑ k, A k * A k).IsHermitian := by
    rw [show (∑ k, A k * A k) = _ from sum_squares_eq_diagonal C]
    exact Matrix.isHermitian_diagonal_iff.mpr (fun _ => by simp [IsSelfAdjoint])
  have hs : spectrum ℝ (∑ k, A k * A k) = Set.range (weight C) := by
    ext r
    rw [← spectrum.algebraMap_mem_iff ℂ, show (∑ k, A k * A k) = _ from sum_squares_eq_diagonal C,
      spectrum_diagonal]
    simp [Set.mem_range]
  have hv : hV.lambdaMax = v := by
    have hg := hV.isGreatest_spectrum_lambdaMax
    rw [hs] at hg
    exact hg.csSup_eq.symm
  have hsub : {ω | x ≤ ‖noiseMatrix C ω‖} ⊆ {ω | x ≤ (hY ω).lambdaMax} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    have he := (hY ω).lambdaMax_congr (isHermitian_dilation _) (series_eq_dilation C ω)
    rw [he]
    exact (h.trans (real_opNorm_le_dilation _)).trans (norm_dilation_le_lambdaMax _)
  exact (measureReal_mono (μ := Measure.pi fun _ : Fin (m * n) => gaussianReal 0 1) hsub).trans (by
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, hv] using
      (matrix_gaussian_series hA hY hV).2 x hx)

/-- Let `M,C` be fixed real `m × n` matrices with at least one row or column, and suppose the
rank of `M` is at most `k`. Add independent centered Gaussian entry errors with fixed scales
`Cᵢⱼ`. For `x ≥ 0`, the probability that the perturbed `(k+1)`-st singular value is at least `x`
is at most `(m+n) exp(-x²/(2v))`, where `v` is the maximum row or column sum of squares of `C`.
This uses the zero-extended singular values; division by zero at `v = 0` is totalized to zero.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential Algebra*,
  arXiv:1603.09730, Corollary 3.1 and Theorem 4.1. The direct bound for a jointly independent
  perturbation of the whole matrix is derived here from these two results. -/
theorem measureReal_singularValues_add_hadamard_gaussian_ge [Nonempty (Fin m ⊕ Fin n)]
    (M C : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hr : Module.finrank ℝ M.toEuclideanLin.range ≤ k)
    {x : ℝ} (hx : 0 ≤ x) :
    let v := sSup (Set.range (Sum.elim (fun i => ∑ j, C i j ^ 2) (fun j => ∑ i, C i j ^ 2)))
    (Measure.pi fun _ : Fin (m * n) => gaussianReal 0 1).real
        {ω | let E := C.hadamard (Matrix.of fun i j => ω (finProdFinEquiv (i, j)))
             x ≤ (M + E).toEuclideanLin.singularValues k} ≤
      ((m : ℝ) + n) * Real.exp (-x ^ 2 / (2 * v)) := by
  intro v
  have hz := M.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hr
  have hsub : {ω | x ≤ (M + noiseMatrix C ω).toEuclideanLin.singularValues k} ⊆
      {ω | x ≤ ‖noiseMatrix C ω‖} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    apply h.trans
    rw [map_add]
    change _ ≤ ‖(noiseMatrix C ω).toEuclideanLin.toContinuousLinearMap‖
    have hbound :=
      MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation.singularValues_add_le
        M.toEuclideanLin (noiseMatrix C ω).toEuclideanLin k
    rw [hz, zero_add] at hbound
    exact hbound
  exact (measureReal_mono (μ := Measure.pi fun _ : Fin (m * n) => gaussianReal 0 1) hsub).trans
    (measureReal_norm_hadamard_gaussian_ge C hx)

end ProbabilityTheory
