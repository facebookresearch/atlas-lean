/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.LocalSNPHeritabilityWanted

/-!
# Truncated-SVD and multi-locus SNP heritability estimators
-/

@[expose] public section

namespace WantedExt.Biology.TruncatedSVDHeritabilityWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.LocalSNPHeritabilityWanted

/-- The quadratic statistic in the first `k` reference-panel eigendirections. -/
noncomputable def truncatedForm {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, dotProduct (u i) b ^ 2 / w i

/-- The matrix of the truncated reference-panel pseudoinverse. -/
noncomputable def truncatedPrecision {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p with i.val < k, (w i)⁻¹ • Matrix.vecMulVec (u i) (u i)

/-- Genetic signal captured by the retained population eigendirections. -/
noncomputable def retainedSignal {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, w i * dotProduct (u i) β ^ 2

/-- The simultaneous local-estimator equations, allowing unequal truncations. -/
def CoupledEstimates {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g a : Fin m → ℝ) : Prop :=
  ∀ i, a i = ((n : ℝ) * g i -
    (1 - ∑ j : Fin m with j ≠ i, a j) * (k i : ℝ)) / ((n : ℝ) - k i)

/-- Total heritability obtained by solving the simultaneous local-estimator equations. -/
noncomputable def genomeEstimator {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g : Fin m → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i, g i - ∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ))

/-- Local correction using a supplied genome-wide heritability. -/
noncomputable def knownTotalEstimator (n k : ℕ) (g H : ℝ) : ℝ :=
  g - (k : ℝ) / n * (1 - H)

/-- The source's approximate genome-wide variance, not an exact variance of `truncatedForm`.
The factor `2k / (n-k)²` is the corrected single-locus null variance. -/
noncomputable def reportedGenomeVariance (n m k : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k)) ^ 2 *
    (m : ℝ) * heritabilityVariance n k 0

/-- Truncated-SVD local heritability and its coupled multi-locus corrections under Gaussian
summary-effect models. Here `h` denotes the source's `h²`. The reference eigenbasis is complete,
orthonormal and ordered by decreasing eigenvalue; only its first `k < rank` directions are used.
Matching population eigenvectors gives the exact per-direction expectation. Matching their
eigenvalues gives the usual noise correction; unbiasedness additionally requires full retained
signal. At zero signal, eigenvector matching alone leaves the eigenvalue ratio in the noise term;
with matching eigenvalues the uncorrected statistic then has variance `2k/n²` and the corrected
estimator `2k/(n − k)²`.

Approximate eigenpairs are treated by bounds on the projected covariance and mean residuals,
with nonnegative tolerances `δ` and `η`. These give an expectation error bound, rather than an
unconditional equality. Finite second moments and independence are explicit for the genotype
variables, residual and summary-effect vectors. The phenotype is the sum of actual locus effects
and the residual, with unit variance. Unequal truncations have a unique simultaneous solution
when the individual and total denominators are nonzero. The genome-wide estimate has variance `(n/(n
− ∑ kᵢ))²` times the sum of the statistics' variances, and common truncation gives its displayed
closed form. With matching retained eigenpairs at every locus, each statistic has expectation `kᵢ(1
− H)/n + Sᵢ` and variance `2kᵢ(1 − H)²/n² + 4(1 − H)Sᵢ/n`, where `H` is the total and `Sᵢ` the
retained signal; its known-total correction has expectation `Sᵢ`; and at zero signal the genome-wide
estimate has variance `2∑ kᵢ/(n − ∑ kᵢ)²`. All subtractions in denominators take place in `ℝ`.

`reportedGenomeVariance` records the approximate expression of Equation (14), without asserting
that it is an exact Gaussian variance or imposing an unspecified approximation tolerance.
The recommendation that the inflation factor be less than two is recorded as its equivalent
sample-size condition.
For a deterministic known total, correction leaves variance unchanged. For a random total, the
covariance term is explicit; zero covariance is required for the source's additive expression.
Finally, the `2 × 2` correlation matrices with off-diagonal entries `1/2` and `1/4` share a unit
eigenvector, with eigenvalues `3/2` and `5/4`, whose ratio `6/5` is not one.

Source: H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of
30 complex traits from summary association data", American Journal of Human Genetics
99 (2016), 139–153, Material and Methods, Equations (7)–(15),
https://doi.org/10.1016/j.ajhg.2016.05.013. -/
public theorem_wanted truncatedSVDHeritability_estimators
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) :
    (∀ (p k : ℕ) (V Vhat : Matrix (Fin p) (Fin p) ℝ)
      (β : Fin p → ℝ) (B : Ω → Fin p → ℝ)
      (what : Fin p → ℝ) (u : Fin p → Fin p → ℝ),
      V.PosSemidef → (∀ j, V j j = 1) → Vhat.PosSemidef →
      (∀ j, Vhat j j = 1) → k ≤ p → k < Vhat.rank → n ≠ k →
      Antitone what →
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) →
      (∀ i, Vhat.mulVec (u i) = what i • u i) →
      (∀ i, i.val < k → 0 < what i) →
      (0 ≤ V.toQuadraticForm' β ∧ V.toQuadraticForm' β ≤ 1) →
      HasGaussianLaw B μ →
      (∀ j, (∫ ω, B ω j ∂μ) = V.mulVec β j) →
      (∀ j l, covariance (fun ω => B ω j) (fun ω => B ω l) μ =
        (1 - V.toQuadraticForm' β) / n * V j l) →
      let h := V.toQuadraticForm' β
      let g := fun ω => truncatedForm k what u (B ω)
      let A := truncatedPrecision k what u
      (∀ b, A.toQuadraticForm' b = truncatedForm k what u b) ∧
      (∀ b, heritabilityEstimator n k A b =
        ((n : ℝ) * truncatedForm k what u b - k) / ((n : ℝ) - k)) ∧
      MemLp g 2 μ ∧
      (∀ i, i.val < k →
        (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
          ((1 - h) / n * V.toQuadraticForm' (u i) +
            dotProduct (u i) (V.mulVec β) ^ 2) / what i) ∧
      (∀ (w : Fin p → ℝ),
        (∀ i, i.val < k → V.mulVec (u i) = w i • u i) →
        (∀ i, i.val < k →
          (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
            ((1 - h) * w i / n + w i ^ 2 * dotProduct (u i) β ^ 2) / what i) ∧
        (β = 0 → ∀ i, i.val < k →
          (∫ ω, dotProduct (u i) (B ω) ^ 2 / what i ∂μ) =
            w i / ((n : ℝ) * what i)) ∧
        ((∀ i, i.val < k → what i = w i) →
          let S := retainedSignal k w u β
          (∫ ω, g ω ∂μ) = (k : ℝ) * (1 - h) / n + S ∧
          0 ≤ S ∧ S ≤ h ∧
          (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) =
            ((n : ℝ) * S - (k : ℝ) * h) / ((n : ℝ) - k) ∧
          (S = h → (∫ ω, heritabilityEstimator n k A (B ω) ∂μ) = h) ∧
          (β = 0 → variance g μ = 2 * (k : ℝ) / (n : ℝ) ^ 2 ∧
            variance (fun ω => heritabilityEstimator n k A (B ω)) μ =
              2 * (k : ℝ) / ((n : ℝ) - k) ^ 2))) ∧
      (∀ (δ η : ℝ), 0 ≤ δ → 0 ≤ η →
        (∀ i, i.val < k →
          |V.toQuadraticForm' (u i) / what i - 1| ≤ δ) →
        (∀ i, i.val < k →
          |dotProduct (u i) (V.mulVec β) - what i * dotProduct (u i) β| ≤ η) →
        (|(∫ ω, g ω ∂μ) -
          ((k : ℝ) * (1 - h) / n + retainedSignal k what u β)| ≤
            (k : ℝ) * (1 - h) / n * δ +
              ∑ i : Fin p with i.val < k,
                η * (2 * |dotProduct (u i) β| + η / what i)) ∧
        |(∫ ω, heritabilityEstimator n k A (B ω) ∂μ) -
          ((n : ℝ) * retainedSignal k what u β - (k : ℝ) * h) /
            ((n : ℝ) - k)| ≤
          |(n : ℝ) / ((n : ℝ) - k)| *
            ((k : ℝ) * (1 - h) / n * δ +
              ∑ i : Fin p with i.val < k,
                η * (2 * |dotProduct (u i) β| + η / what i)))) ∧
    (∀ (m : ℕ) (p : Fin m → ℕ)
      (V Vhat : (i : Fin m) → Matrix (Fin (p i)) (Fin (p i)) ℝ)
      (β : (i : Fin m) → Fin (p i) → ℝ)
      (X B : (i : Fin m) → Ω → Fin (p i) → ℝ) (ε : Ω → ℝ)
      (k : Fin m → ℕ) (w : (i : Fin m) → Fin (p i) → ℝ)
      (u : (i : Fin m) → Fin (p i) → Fin (p i) → ℝ),
      (∀ i, (V i).PosSemidef ∧ ∀ j, V i j j = 1) →
      (∀ i, (Vhat i).PosSemidef ∧ ∀ j, Vhat i j j = 1) →
      (∀ i, k i ≤ p i ∧ k i < (Vhat i).rank ∧ n ≠ k i) →
      (n : ℝ) ≠ ∑ i, (k i : ℝ) →
      (∀ i, Antitone (w i)) →
      (∀ i j l, dotProduct (u i j) (u i l) = if j = l then 1 else 0) →
      (∀ i j, (Vhat i).mulVec (u i j) = w i j • u i j) →
      (∀ i j, j.val < k i → 0 < w i j) →
      (∀ i j, MemLp (fun ω => X i ω j) 2 μ) →
      (∀ i j, (∫ ω, X i ω j ∂μ) = 0) →
      (∀ i j l, covariance (fun ω => X i ω j) (fun ω => X i ω l) μ = V i j l) →
      (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) →
      (∀ i, IndepFun (X i) ε μ) → MemLp ε 2 μ →
      variance (fun ω => (∑ i, dotProduct (β i) (X i ω)) + ε ω) μ = 1 →
      (∀ i, HasGaussianLaw (B i) μ) →
      (∀ i j, i ≠ j → IndepFun (B i) (B j) μ) →
      (∀ i j, (∫ ω, B i ω j ∂μ) = (V i).mulVec (β i) j) →
      (∀ i j l, covariance (fun ω => B i ω j) (fun ω => B i ω l) μ =
        (1 - ∑ t, (V t).toQuadraticForm' (β t)) / n * V i j l) →
      let h := fun i => (V i).toQuadraticForm' (β i)
      let H := ∑ i, h i
      let Y := fun i ω => dotProduct (β i) (X i ω)
      let y := fun ω => (∑ i, Y i ω) + ε ω
      let g := fun i ω => truncatedForm (k i) (w i) (u i) (B i ω)
      let T := fun ω => genomeEstimator n k (fun i => g i ω)
      (∀ i, MemLp (Y i) 2 μ ∧ variance (Y i) μ = h i) ∧
      variance y μ = (∑ i, h i) + variance ε μ ∧
      variance ε μ = 1 - H ∧ 0 ≤ H ∧ H ≤ 1 ∧
      (∀ i, MemLp (g i) 2 μ) ∧
      (∀ ω a, CoupledEstimates n k (fun i => g i ω) a ↔
        ∀ i, a i = knownTotalEstimator n (k i) (g i ω) (T ω)) ∧
      (∀ ω, CoupledEstimates n k (fun i => g i ω)
        (fun i => knownTotalEstimator n (k i) (g i ω) (T ω))) ∧
      (∀ ω, (∑ i, knownTotalEstimator n (k i) (g i ω) (T ω)) = T ω) ∧
      variance T μ = ((n : ℝ) / ((n : ℝ) - ∑ i, (k i : ℝ))) ^ 2 *
        ∑ i, variance (g i) μ ∧
      (∀ (K : ℕ), (∀ i, k i = K) →
        (∀ ω, T ω = (n : ℝ) / ((n : ℝ) - (m : ℝ) * K) * (∑ i, g i ω) -
          ((m : ℝ) * K) / ((n : ℝ) - (m : ℝ) * K)) ∧
        reportedGenomeVariance n m K =
          ((n : ℝ) / ((n : ℝ) - (m : ℝ) * K)) ^ 2 *
            (2 * (m : ℝ) * K / ((n : ℝ) - K) ^ 2)) ∧
      ((∀ i j, j.val < k i → (V i).mulVec (u i j) = w i j • u i j) →
        (∀ i, (∫ ω, g i ω ∂μ) =
          (k i : ℝ) * (1 - H) / n + retainedSignal (k i) (w i) (u i) (β i)) ∧
        (∀ i, (∫ ω, knownTotalEstimator n (k i) (g i ω) H ∂μ) =
          retainedSignal (k i) (w i) (u i) (β i)) ∧
        (∀ i, variance (g i) μ =
          2 * (k i : ℝ) * (1 - H) ^ 2 / (n : ℝ) ^ 2 +
            4 * (1 - H) / n * retainedSignal (k i) (w i) (u i) (β i)) ∧
        ((∀ i, β i = 0) → variance T μ =
          2 * (∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ)) ^ 2)) ∧
      (∀ i, variance (fun ω => knownTotalEstimator n (k i) (g i ω) H) μ =
        variance (g i) μ) ∧
      (∀ (R : Ω → ℝ), MemLp R 2 μ → ∀ i,
        variance (fun ω => knownTotalEstimator n (k i) (g i ω) (R ω)) μ =
          variance (g i) μ + ((k i : ℝ) / n) ^ 2 * variance R μ +
            2 * ((k i : ℝ) / n) * covariance (g i) R μ ∧
        (covariance (g i) R μ = 0 →
          variance (fun ω => knownTotalEstimator n (k i) (g i ω) (R ω)) μ =
            variance (g i) μ + ((k i : ℝ) / n) ^ 2 * variance R μ))) ∧
    (∀ (m k : ℕ), (m : ℝ) * k < n →
      ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k) < 2 ↔ 2 * (m : ℝ) * k < n)) ∧
    (let V : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2
     let Vhat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 4
     V.PosSemidef ∧ Vhat.PosSemidef ∧
       ∃ v : Fin 2 → ℝ, dotProduct v v = 1 ∧
         V.mulVec v = (3 / 2 : ℝ) • v ∧ Vhat.mulVec v = (5 / 4 : ℝ) • v ∧
         ((3 / 2) / (5 / 4) : ℝ) = 6 / 5 ∧ (6 / 5 : ℝ) ≠ 1)

end WantedExt.Biology.TruncatedSVDHeritabilityWanted
