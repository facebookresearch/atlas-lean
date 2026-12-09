/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREML
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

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

/-- The observed quadratic form, before any summary-statistic representation. -/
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

/-- Phenotype sample variance for a centred sample with more than one individual. -/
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

/-- MINQUE-type variance components from summary statistics for a partitioned centred model.
The general moment equations and unbiasedness need only square integrability and the specified
zero mean and second moments, so Gaussianity and nonsingular phenotype covariance are unnecessary.
Variance parameters `σ` and `σe` denote variances, not standard deviations. SNP categories have
positive sizes, columns are centred, and the sample has `n > 1` individuals. Weights and matrices
are fixed before observing the phenotype. Score normalization requires positive sample variance
only in the deterministic summary-statistic clause; estimates are unconstrained real numbers.

The summary-statistic clause assumes explicitly that every SNP column has squared norm `n`:
`(fun a => X i a l) ⬝ᵥ (fun a => X i a l) = n`. The orthonormal-vector clause records why arbitrary
residual-free quadratic forms need not be determined by marginal scores and phenotype variance.
Reference-panel approximations, runtime comparisons, and HE/LDSC interpretations are context;
exact unbiasedness here uses the exact matrix `S`.

Source: X. Zhou, “A unified framework for variance component estimation with summary statistics
in genome-wide association studies”, Ann. Appl. Stat. 11 (2017), Sections 1–2, model (2.1) and the
weighted moment estimator, https://doi.org/10.1214/17-aoas1052.
The source does not state the orthonormal-vector clause. -/
public theorem_wanted minque_summary_statistics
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

end WantedExt.Biology.MINQUESummaryStatisticsWanted
