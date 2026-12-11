/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GREML

/-!
# MINQUE variance components from summary statistics

The definitions `WantedExt.Biology.MINQUESummaryStatisticsWanted.centeringMatrix`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.partitionCov`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.quadratic`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.momentMatrix`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.estimate`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.sampleVariance`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.marginalScore`,
`WantedExt.Biology.MINQUESummaryStatisticsWanted.centeringAdjustment`, and
`WantedExt.Biology.MINQUESummaryStatisticsWanted.weightedForm` describe the partitioned
model, its quadratic moments, and their representation by weighted marginal scores.

## Main results

* `WantedExt.Biology.MINQUESummaryStatisticsWanted.minque_summary_statistics` proves
  the moment equations, unbiasedness when the moment matrix is invertible, the weighted
  summary-statistic identities, and the orthonormal-vector obstruction to reconstructing
  arbitrary quadratic forms from a projection and squared norm.

## References

X. Zhou, “A unified framework for variance component estimation with summary statistics
in genome-wide association studies”, Ann. Appl. Stat. 11 (2017), Sections 1–2, model (2.1) and the
weighted moment estimator, https://doi.org/10.1214/17-aoas1052.
-/

@[expose] public section

namespace WantedExt.Biology.MINQUESummaryStatisticsWanted

open Matrix MeasureTheory
open MathlibExt.Biology.StatisticalGenetics

/-- Orthogonal projection onto the sample-centred phenotype space. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ => 1)

/-- The covariance matrix `Σ = ∑ᵢ σᵢ Kᵢ + σₑ M` of the partitioned model, where
`Kᵢ = Xᵢ Xᵢᵀ / pᵢ` is the genetic relationship matrix (`GREML.grm`) of the `pᵢ` SNPs of
category `i` and `M = I − n⁻¹ 1 1ᵀ` is the centring matrix (`centeringMatrix`). -/
noncomputable def partitionCov {n k : ℕ} (p : Fin k → ℕ)
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ)
    (σ : Fin k → ℝ) (σe : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ i, σ i • Matrix.of (GREML.grm (X i))) + σe • centeringMatrix n

/-- The quadratic form $y^\top A y$ of the phenotype vector $y$ under the matrix $A$, before any
summary-statistic representation. -/
noncomputable def quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  y ⬝ᵥ (A *ᵥ y)

/-- The `k × k` matrix with entries `tr(Aᵢ Kⱼ)`, where `Kⱼ = Xⱼ Xⱼᵀ / pⱼ` is the genetic
relationship matrix (`GREML.grm`) of the SNPs of category `j`. -/
noncomputable def momentMatrix {n k : ℕ} (p : Fin k → ℕ)
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => trace (A i * Matrix.of (GREML.grm (X j))))

/-- The moment estimate `σ̂ = S⁻¹ q`, with `S = momentMatrix p X A` and `qᵢ = yᵀ Aᵢ y`
(`quadratic`), not truncated at zero; `S⁻¹` is Mathlib's matrix inverse, which is `0` when `S`
is singular, so the estimate is then `0`. -/
noncomputable def estimate {n k : ℕ} (p : Fin k → ℕ)
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Fin k → ℝ :=
  (momentMatrix p X A)⁻¹ *ᵥ (fun i => quadratic (A i) y)

/-- Phenotype sample variance $s_y^2 = y^\top y/(n-1)$ of a centred sample $y$ of $n > 1$
individuals. -/
noncomputable def sampleVariance {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (y ⬝ᵥ y) / ((n : ℝ) - 1)

/-- The marginal score `ẑₗ = xₗᵀ y / (√n · s_y)` of column `l` of `X`, with
`s_y = √(sampleVariance y)`; it is `0` when `s_y = 0`. -/
noncomputable def marginalScore {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (l : Fin m) : ℝ :=
  (fun a => X a l) ⬝ᵥ y / (Real.sqrt n * Real.sqrt (sampleVariance y))

/-- The scalar `c = n / ((n − 1) p) · ∑ₗ wₗ` for SNP weights `w` of a category of `p` SNPs,
the multiple of the centring matrix that `weightedForm` subtracts; it is `0` when `n = 1` or
`p = 0`. -/
noncomputable def centeringAdjustment (n p : ℕ) (w : Fin p → ℝ) : ℝ :=
  (n : ℝ) / (((n : ℝ) - 1) * p) * ∑ l, w l

/-- The matrix `A = m⁻¹ ∑ₗ wₗ xₗ xₗᵀ − c M` built from the columns `xₗ` of `X` and SNP
weights `w`, where `c = centeringAdjustment n m w` and `M = centeringMatrix n`. -/
noncomputable def weightedForm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • (∑ l, w l • vecMulVec (fun a => X a l) (fun a => X a l)) -
    centeringAdjustment n m w • centeringMatrix n

private theorem centering_mulVec {n : ℕ} (x : Fin n → ℝ) :
    centeringMatrix n *ᵥ x = fun a => x a - (n : ℝ)⁻¹ * ∑ b, x b := by
  rw [centeringMatrix, sub_mulVec, smul_mulVec, one_mulVec]
  ext a
  simp [mulVec, dotProduct]

private theorem centering_fixed {n : ℕ} (x : Fin n → ℝ) (hx : ∑ a, x a = 0) :
    centeringMatrix n *ᵥ x = x := by
  rw [centering_mulVec, hx]
  simp

private theorem centering_idempotent {n : ℕ} (hn : 0 < n) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  have h1 : centeringMatrix n *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    rw [centering_mulVec]
    ext a
    simp [Nat.ne_of_gt hn]
  have hJ : centeringMatrix n * Matrix.of (fun _ _ => (1 : ℝ)) = 0 := by
    have he : Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) =
        vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
      ext a b
      simp [vecMulVec_apply]
    rw [he, mul_vecMulVec, h1, zero_vecMulVec]
  conv_lhs => rhs; unfold centeringMatrix
  rw [mul_sub, mul_one, Matrix.mul_smul, hJ, smul_zero, sub_zero]

private theorem centering_trace {n : ℕ} (hn : 0 < n) :
    trace (centeringMatrix n) = (n : ℝ) - 1 := by
  rw [centeringMatrix, trace_sub, trace_smul, trace_one]
  simp [trace, diag, Nat.ne_of_gt hn]

private theorem outer_trace {n : ℕ} (u v : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    trace (vecMulVec u v * B) = v ⬝ᵥ (B *ᵥ u) := by
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem outer_quadratic {n : ℕ} (u v y : Fin n → ℝ) :
    quadratic (vecMulVec u v) y = (y ⬝ᵥ u) * (v ⬝ᵥ y) := by
  rw [quadratic, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct]
  rfl

private theorem quadratic_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : quadratic A y = ∑ a, ∑ b, A a b * (y a * y b) := by
  rw [quadratic, dot_mulVec_eq_sum_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem integral_quadratic {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Fin n → ℝ) (hy : ∀ a, MemLp (fun ω => y ω a) 2 μ)
    (A C : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hC : ∀ a b, ∫ ω, y ω a * y ω b ∂μ = C a b) :
    Integrable (fun ω => quadratic A (y ω)) μ ∧
      (∫ ω, quadratic A (y ω) ∂μ) = trace (A * C) := by
  have hprod (a b : Fin n) : Integrable (fun ω => A a b * (y ω a * y ω b)) μ :=
    ((hy a).integrable_mul (hy b)).const_mul _
  have hsum (a : Fin n) : Integrable (fun ω => ∑ b, A a b * (y ω a * y ω b)) μ :=
    integrable_finsetSum _ (fun b _ => hprod a b)
  constructor
  · simpa only [quadratic_expansion] using integrable_finsetSum _ (fun a _ => hsum a)
  · simp_rw [quadratic_expansion]
    rw [integral_finsetSum _ (fun a _ => hsum a)]
    simp_rw [integral_finsetSum _ (fun b _ => hprod _ b), integral_const_mul, hC]
    simp only [trace, diag]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hA.apply a b]

private theorem moment_equations {n k : ℕ} (p : Fin k → ℕ)
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (y : Ω → Fin n → ℝ)
    (σ : Fin k → ℝ) (σe : ℝ) (hy : ∀ a, MemLp (fun ω => y ω a) 2 μ)
    (hC : ∀ a b, ∫ ω, y ω a * y ω b ∂μ = partitionCov p X σ σe a b)
    (A : Fin k → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, (A i).IsSymm)
    (hr : ∀ i, trace (A i * centeringMatrix n) = 0) :
    (∀ i, Integrable (fun ω => quadratic (A i) (y ω)) μ ∧
      (∫ ω, quadratic (A i) (y ω) ∂μ) = ∑ j, σ j * momentMatrix p X A i j) ∧
    (IsUnit (momentMatrix p X A).det → ∀ i,
      Integrable (fun ω => estimate p X A (y ω) i) μ ∧
      (∫ ω, estimate p X A (y ω) i ∂μ) = σ i) := by
  have hq (i : Fin k) := integral_quadratic μ y hy (A i) (partitionCov p X σ σe) (hA i) hC
  have htrace (i : Fin k) : trace (A i * partitionCov p X σ σe) =
      ∑ j, σ j * momentMatrix p X A i j := by
    simp only [partitionCov, mul_add, Matrix.mul_sum, Matrix.mul_smul, trace_add,
      trace_sum, trace_smul, smul_eq_mul, hr, mul_zero, add_zero, momentMatrix, of_apply]
  have hmoment (i : Fin k) : Integrable (fun ω => quadratic (A i) (y ω)) μ ∧
      (∫ ω, quadratic (A i) (y ω) ∂μ) = ∑ j, σ j * momentMatrix p X A i j :=
    ⟨(hq i).1, (hq i).2.trans (htrace i)⟩
  refine ⟨hmoment, ?_⟩
  intro hunit i
  have hint (j : Fin k) : Integrable (fun ω =>
      (momentMatrix p X A)⁻¹ i j * quadratic (A j) (y ω)) μ :=
    (hmoment j).1.const_mul _
  constructor
  · simpa only [estimate, mulVec, dotProduct] using
      integrable_finsetSum _ (fun j _ => hint j)
  · simp only [estimate, mulVec, dotProduct]
    rw [integral_finsetSum _ (fun j _ => hint j)]
    simp_rw [integral_const_mul, (hmoment _).2]
    have he : (momentMatrix p X A)⁻¹ *ᵥ (momentMatrix p X A *ᵥ σ) = σ := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
    simpa only [mulVec, dotProduct, mul_comm] using congrFun he i

private theorem grm_outer {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.of (GREML.grm X) = (m : ℝ)⁻¹ •
      ∑ l, vecMulVec (fun a => X a l) (fun a => X a l) := by
  ext a b
  simp [GREML.grm, Matrix.sum_apply, vecMulVec_apply, div_eq_mul_inv, Finset.mul_sum, mul_comm]

private theorem grm_centering_trace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hm : 0 < m) (hX : ∀ l, ∑ a, X a l = 0)
    (hnorm : ∀ l, (fun a => X a l) ⬝ᵥ (fun a => X a l) = n) :
    trace (centeringMatrix n * Matrix.of (GREML.grm X)) = n := by
  rw [grm_outer, Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
  simp_rw [mul_vecMulVec, centering_fixed _ (hX _), trace_vecMulVec, hnorm]
  simp [Nat.ne_of_gt hm]

private theorem weighted_symm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin m → ℝ) : (weightedForm X w).IsSymm := by
  apply IsSymm.ext
  intro a b
  simp [weightedForm, centeringMatrix, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply, eq_comm,
    mul_comm]

private theorem weighted_residual_trace {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin m → ℝ) (hn : 1 < n) (hm : 0 < m) (hX : ∀ l, ∑ a, X a l = 0)
    (hnorm : ∀ l, (fun a => X a l) ⬝ᵥ (fun a => X a l) = n) :
    trace (weightedForm X w * centeringMatrix n) = 0 := by
  simp only [weightedForm, Matrix.sub_mul, Matrix.smul_mul, Matrix.sum_mul,
    trace_sub, trace_smul, trace_sum, smul_eq_mul]
  simp_rw [outer_trace, centering_fixed _ (hX _), hnorm]
  rw [centering_idempotent (Nat.zero_lt_of_lt hn), centering_trace (Nat.zero_lt_of_lt hn)]
  rw [← Finset.sum_mul]
  unfold centeringAdjustment
  have hn' : (n : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hn))
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  field_simp
  ring

private theorem outer_pair_trace {n : ℕ} (x z : Fin n → ℝ) :
    trace (vecMulVec x x * vecMulVec z z) = (x ⬝ᵥ z) ^ 2 := by
  rw [outer_trace]
  change quadratic (vecMulVec z z) x = _
  rw [outer_quadratic, dotProduct_comm z x]
  ring

private theorem weighted_moment {n k : ℕ} (p : Fin k → ℕ)
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ)
    (w : (i : Fin k) → Fin (p i) → ℝ) (hp : ∀ i, 0 < p i)
    (hX : ∀ i l, ∑ a, X i a l = 0)
    (hnorm : ∀ i l, (fun a => X i a l) ⬝ᵥ (fun a => X i a l) = n) (i j : Fin k) :
    momentMatrix p X (fun i => weightedForm (X i) (w i)) i j =
      (p i : ℝ)⁻¹ * (p j : ℝ)⁻¹ *
        (∑ l, w i l * ∑ t, ((fun a => X i a l) ⬝ᵥ (fun a => X j a t)) ^ 2) -
      centeringAdjustment n (p i) (w i) * n := by
  change trace (weightedForm (X i) (w i) * Matrix.of (GREML.grm (X j))) = _
  simp only [weightedForm, Matrix.sub_mul, Matrix.smul_mul, Matrix.sum_mul,
    trace_sub, trace_smul, trace_sum, smul_eq_mul]
  rw [grm_centering_trace (X j) (hp j) (hX j) (hnorm j)]
  simp_rw [grm_outer (X j), Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum,
    outer_pair_trace, smul_eq_mul]
  simp_rw [mul_left_comm (w i _) (p j : ℝ)⁻¹]
  rw [← Finset.mul_sum]
  ring

private theorem weighted_quadratic {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin m → ℝ) (y : Fin n → ℝ) (hy : centeringMatrix n *ᵥ y = y) :
    quadratic (weightedForm X w) y =
      (m : ℝ)⁻¹ * ∑ l, w l * ((fun a => X a l) ⬝ᵥ y) ^ 2 -
        centeringAdjustment n m w * (y ⬝ᵥ y) := by
  simp only [weightedForm, quadratic, sub_mulVec, smul_mulVec, sum_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul, hy]
  simp_rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm y]
  simp only [pow_two]

private theorem weighted_scores {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (w : Fin m → ℝ) (hn : 1 < n) (hm : 0 < m) (y : Fin n → ℝ)
    (hy : centeringMatrix n *ᵥ y = y) (hs : 0 < sampleVariance y) :
    quadratic (weightedForm X w) y = (n : ℝ) * sampleVariance y / m *
      ∑ l, w l * (marginalScore X y l ^ 2 - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hn))
  have hscore (l : Fin m) : (n : ℝ) * sampleVariance y * marginalScore X y l ^ 2 =
      ((fun a => X a l) ⬝ᵥ y) ^ 2 := by
    unfold marginalScore
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hs.le]
    field_simp
  have hvar : sampleVariance y * ((n : ℝ) - 1) = y ⬝ᵥ y := by
    simp [sampleVariance, hn1]
  rw [weighted_quadratic X w y hy]
  have he (l : Fin m) : (n : ℝ) * sampleVariance y / m *
      (w l * (marginalScore X y l ^ 2 - 1)) =
      (m : ℝ)⁻¹ * (w l * ((fun a => X a l) ⬝ᵥ y) ^ 2) -
        ((n : ℝ) / (((n : ℝ) - 1) * m) * w l) * (y ⬝ᵥ y) := by
    rw [← hscore l, ← hvar]
    field_simp
  calc
    _ = ∑ l, ((m : ℝ)⁻¹ * (w l * ((fun a => X a l) ⬝ᵥ y) ^ 2) -
        ((n : ℝ) / (((n : ℝ) - 1) * m) * w l) * (y ⬝ᵥ y)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => (he l).symm)

private theorem counterexample {n : ℕ} (u v : Fin n → ℝ)
    (hu : centeringMatrix n *ᵥ u = u) (hv : centeringMatrix n *ᵥ v = v)
    (huu : u ⬝ᵥ u = 1) (hvv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    let A := vecMulVec u u - vecMulVec v v + vecMulVec u v + vecMulVec v u
    A.IsSymm ∧ trace (A * centeringMatrix n) = 0 ∧
      u ⬝ᵥ (u + v) = u ⬝ᵥ (u - v) ∧
      (u + v) ⬝ᵥ (u + v) = 2 ∧ (u - v) ⬝ᵥ (u - v) = 2 ∧
      marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt n * u a)) (u + v) 0 =
        marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt n * u a)) (u - v) 0 ∧
      quadratic A (u + v) = 2 ∧ quadratic A (u - v) = -2 ∧
      ¬ ∃ f : ℝ → ℝ → ℝ, ∀ y : Fin n → ℝ,
        centeringMatrix n *ᵥ y = y → quadratic A y = f (u ⬝ᵥ y) (y ⬝ᵥ y) := by
  dsimp only
  let A := vecMulVec u u - vecMulVec v v + vecMulVec u v + vecMulVec v u
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have hsymm : A.IsSymm := by
    apply IsSymm.ext
    intro a b
    change u b * u a - v b * v a + u b * v a + v b * u a =
      u a * u b - v a * v b + u a * v b + v a * u b
    ring
  have htrace : trace (A * centeringMatrix n) = 0 := by
    simp only [A, add_mul, Matrix.sub_mul, trace_add, trace_sub, outer_trace, hu, hv,
      huu, hvv, huv, hvu]
    ring
  have hproj : u ⬝ᵥ (u + v) = u ⬝ᵥ (u - v) := by
    simp [dotProduct_add, dotProduct_sub, huv]
  have hplus : (u + v) ⬝ᵥ (u + v) = 2 := by
    simp only [add_dotProduct, dotProduct_add, huu, hvv, huv, hvu]
    ring
  have hminus : (u - v) ⬝ᵥ (u - v) = 2 := by
    simp only [sub_dotProduct, dotProduct_sub, huu, hvv, huv, hvu]
    ring
  have hscore : marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt n * u a))
      (u + v) 0 =
      marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt n * u a)) (u - v) 0 := by
    simp only [marginalScore, of_apply, sampleVariance, hplus, hminus]
    change ((Real.sqrt n • u) ⬝ᵥ (u + v)) / _ =
      ((Real.sqrt n • u) ⬝ᵥ (u - v)) / _
    rw [smul_dotProduct, smul_dotProduct, hproj]
  have hq (y : Fin n → ℝ) : quadratic A y =
      (y ⬝ᵥ u) * (u ⬝ᵥ y) - (y ⬝ᵥ v) * (v ⬝ᵥ y) +
        (y ⬝ᵥ u) * (v ⬝ᵥ y) + (y ⬝ᵥ v) * (u ⬝ᵥ y) := by
    simp only [A, quadratic, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub]
    change quadratic (vecMulVec u u) y - quadratic (vecMulVec v v) y +
      quadratic (vecMulVec u v) y + quadratic (vecMulVec v u) y = _
    rw [outer_quadratic, outer_quadratic, outer_quadratic, outer_quadratic]
  have hqplus : quadratic A (u + v) = 2 := by
    rw [hq]
    simp only [dotProduct_add, add_dotProduct, huu, hvv, huv, hvu]
    ring
  have hqminus : quadratic A (u - v) = -2 := by
    rw [hq]
    simp only [dotProduct_sub, sub_dotProduct, huu, hvv, huv, hvu]
    ring
  refine ⟨hsymm, htrace, hproj, hplus, hminus, hscore, hqplus, hqminus, ?_⟩
  rintro ⟨f, hf⟩
  have hcplus : centeringMatrix n *ᵥ (u + v) = u + v := by rw [mulVec_add, hu, hv]
  have hcminus : centeringMatrix n *ᵥ (u - v) = u - v := by rw [mulVec_sub, hu, hv]
  have hp := hf (u + v) hcplus
  have hm := hf (u - v) hcminus
  rw [hqplus, hplus, hproj] at hp
  rw [hqminus, hminus] at hm
  linarith

/-- MINQUE-type variance components from summary statistics for a partitioned centred model.
The general moment equations and unbiasedness need only square integrability and the specified
zero mean and second moments, so Gaussianity and nonsingular phenotype covariance are unnecessary.
Variance parameters `σ` and `σe` denote variances, not standard deviations. SNP categories have
positive sizes, columns are centred, and the sample has `n > 1` individuals. Weights and matrices
are fixed before observing the phenotype. Score normalization requires positive sample variance
only in the deterministic summary-statistic clause; estimates are unconstrained real numbers.

The moment equations assume that each matrix `A i` of the quadratic forms is symmetric with
`trace (A i * centeringMatrix n) = 0`, and unbiasedness further assumes that the moment matrix
(`momentMatrix`) is invertible. The summary-statistic clause takes nonnegative SNP weights `w`
and a centred phenotype vector `y`, that is `centeringMatrix n *ᵥ y = y`.

The summary-statistic clause assumes explicitly that every SNP column has squared norm `n`:
`(fun a => X i a l) ⬝ᵥ (fun a => X i a l) = n`. The orthonormal-vector clause records why arbitrary
residual-free quadratic forms need not be determined by marginal scores and phenotype variance.
Reference-panel approximations, runtime comparisons, and HE/LDSC interpretations are context;
exact unbiasedness here uses the exact matrix `S`.

Source: X. Zhou, “A unified framework for variance component estimation with summary statistics
in genome-wide association studies”, Ann. Appl. Stat. 11 (2017), Sections 1–2, model (2.1) and the
weighted moment estimator, https://doi.org/10.1214/17-aoas1052.
The source does not state the orthonormal-vector clause. -/
public theorem minque_summary_statistics
    (n k : ℕ) (p : Fin k → ℕ)
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ)
    (hn : 1 < n) (hp : ∀ i, 0 < p i)
    (hX : ∀ i l, ∑ a, X i a l = 0) :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (y : Ω → Fin n → ℝ) (σ : Fin k → ℝ) (σe : ℝ),
      (∀ i, 0 ≤ σ i) → 0 ≤ σe →
      (∀ a, MemLp (fun ω => y ω a) 2 μ) →
      (∀ a, ∫ ω, y ω a ∂μ = 0) →
      (∀ a b, ∫ ω, y ω a * y ω b ∂μ = partitionCov p X σ σe a b) →
      ∀ (A : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ i, (A i).IsSymm) → (∀ i, trace (A i * centeringMatrix n) = 0) →
      (∀ i, Integrable (fun ω => quadratic (A i) (y ω)) μ ∧
        (∫ ω, quadratic (A i) (y ω) ∂μ) = ∑ j, σ j * momentMatrix p X A i j) ∧
      (IsUnit (momentMatrix p X A).det → ∀ i,
        Integrable (fun ω => estimate p X A (y ω) i) μ ∧
        (∫ ω, estimate p X A (y ω) i ∂μ) = σ i)) ∧
    (∀ (w : (i : Fin k) → Fin (p i) → ℝ), (∀ i l, 0 ≤ w i l) →
      (∀ i l, (fun a => X i a l) ⬝ᵥ (fun a => X i a l) = n) →
      (∀ i, (weightedForm (X i) (w i)).IsSymm ∧
        trace (weightedForm (X i) (w i) * centeringMatrix n) = 0) ∧
      (∀ i j, momentMatrix p X (fun i => weightedForm (X i) (w i)) i j =
        (n : ℝ) ^ 2 / ((p i : ℝ) * p j) *
          (∑ l, w i l * ∑ t,
            (((fun a => X i a l) ⬝ᵥ (fun a => X j a t)) / n) ^ 2) -
          centeringAdjustment n (p i) (w i) * n) ∧
      (∀ (y : Fin n → ℝ), centeringMatrix n *ᵥ y = y → 0 < sampleVariance y →
        (∀ i, quadratic (weightedForm (X i) (w i)) y =
          (n : ℝ) * sampleVariance y / p i *
            ∑ l, w i l * (marginalScore (X i) y l ^ 2 - 1)) ∧
        estimate p X (fun i => weightedForm (X i) (w i)) y =
          (momentMatrix p X (fun i => weightedForm (X i) (w i)))⁻¹ *ᵥ
            (fun i => (n : ℝ) * sampleVariance y / p i *
              ∑ l, w i l * (marginalScore (X i) y l ^ 2 - 1)))) ∧
    (∀ (u v : Fin n → ℝ), centeringMatrix n *ᵥ u = u →
      centeringMatrix n *ᵥ v = v → u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      let A := vecMulVec u u - vecMulVec v v + vecMulVec u v + vecMulVec v u
      A.IsSymm ∧ trace (A * centeringMatrix n) = 0 ∧
        u ⬝ᵥ (u + v) = u ⬝ᵥ (u - v) ∧
        (u + v) ⬝ᵥ (u + v) = 2 ∧ (u - v) ⬝ᵥ (u - v) = 2 ∧
        marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt n * u a))
            (u + v) 0 =
          marginalScore (Matrix.of (fun a (_ : Fin 1) => Real.sqrt n * u a))
            (u - v) 0 ∧
        quadratic A (u + v) = 2 ∧ quadratic A (u - v) = -2 ∧
        ¬ ∃ f : ℝ → ℝ → ℝ, ∀ y : Fin n → ℝ,
          centeringMatrix n *ᵥ y = y →
          quadratic A y = f (u ⬝ᵥ y) (y ⬝ᵥ y))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ _ y σ σe _ _ hy _ hC A hA hr
    exact moment_equations p X μ y σ σe hy hC A hA hr
  · intro w _ hnorm
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨weighted_symm (X i) (w i),
        weighted_residual_trace (X i) (w i) hn (hp i) (hX i) (hnorm i)⟩
    · intro i j
      rw [weighted_moment p X w hp hX hnorm i j]
      simp only [div_pow, ← Finset.sum_div, ← mul_div_assoc]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt hn)
      have hpi : (p i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hp i)
      have hpj : (p j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hp j)
      field_simp
    · intro y hy hs
      have hq (i : Fin k) := weighted_scores (X i) (w i) hn (hp i) y hy hs
      refine ⟨hq, ?_⟩
      unfold estimate
      congr 1
      funext i
      exact hq i
  · intro u v hu hv huu hvv huv
    exact counterexample u v hu hv huu hvv huv

end WantedExt.Biology.MINQUESummaryStatisticsWanted
