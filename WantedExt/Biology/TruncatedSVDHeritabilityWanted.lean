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

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, b ∈ ℝᵖ`, the sum
`∑_{i < k} (u i ⬝ b)² / w i` over the indices `i : Fin p` with `i < k` (all `p` indices when
`k ≥ p`; a term with `w i = 0` is `0`). In Shi, Kichaev and Pasaniuc’s reference-panel setting, take
the leading `k` positive eigenvalues in decreasing order, their corresponding orthonormal
eigenvectors, and `b` the marginal GWAS effects. The sum is their truncated quadratic form
`g(β̂, k)`. -/
noncomputable def truncatedForm {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, dotProduct (u i) b ^ 2 / w i

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i ∈ ℝᵖ`, the `p × p` matrix
`∑_{i < k} (w i)⁻¹ u i (u i)ᵀ` over the indices `i : Fin p` with `i < k` (with `0⁻¹ = 0`). For an
orthonormal eigenbasis `u` of a reference LD matrix with eigenvalues `w` in decreasing order, it is
the pseudoinverse obtained by retaining the first `min(k,p)` eigendirections and inverting their
nonzero eigenvalues. -/
noncomputable def truncatedPrecision {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin p with i.val < k, (w i)⁻¹ • Matrix.vecMulVec (u i) (u i)

/-- For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, β ∈ ℝᵖ`, the sum
`∑_{i < k} w i (u i ⬝ β)²` over the indices `i : Fin p` with `i < k`. In Shi, Kichaev and Pasaniuc’s
Equation 7, take the leading `k` positive reference-panel eigenvalues in decreasing order, their
corresponding orthonormal eigenvectors, and `β` the true effects. The sum is their signal term. -/
noncomputable def retainedSignal {p : ℕ} (k : ℕ) (w : Fin p → ℝ)
    (u : Fin p → Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p with i.val < k, w i * dotProduct (u i) β ^ 2

/-- For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g a : Fin m → ℝ`, the condition that
for every locus `i`, `a i = (n g i - (1 - ∑_{j ≠ i} a j) k i) / (n - k i)` (the right side read as
`0` when `n = k i`). With `g i` the truncated form at locus `i`, these are the `m` linear equations
of Shi, Kichaev and Pasaniuc's Equation 10 for the local estimates `a`. -/
def CoupledEstimates {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g a : Fin m → ℝ) : Prop :=
  ∀ i, a i = ((n : ℝ) * g i -
    (1 - ∑ j : Fin m with j ≠ i, a j) * (k i : ℝ)) / ((n : ℝ) - k i)

/-- For `n : ℕ`, truncation levels `k : Fin m → ℕ` and reals `g : Fin m → ℝ`, the number
`(n ∑ᵢ g i - ∑ᵢ k i) / (n - ∑ᵢ k i)`, taken to be `0` when `n = ∑ᵢ k i`. With a common level
`k i = k` and `g i` the truncated form at locus `i`, it is Shi, Kichaev and Pasaniuc's estimate of
total SNP heritability, their Equation 12, which they obtain by summing the equations of their
Equation 10. -/
noncomputable def genomeEstimator {m : ℕ} (n : ℕ) (k : Fin m → ℕ)
    (g : Fin m → ℝ) : ℝ :=
  ((n : ℝ) * ∑ i, g i - ∑ i, (k i : ℝ)) / ((n : ℝ) - ∑ i, (k i : ℝ))

/-- For `n k : ℕ` and reals `g` and `H`, the number `g - (k / n)(1 - H)` (with `k / 0 = 0`). With
`g` the truncated form at a locus, `n` the GWAS sample size and `H` a known genome-wide SNP
heritability, it is Shi, Kichaev and Pasaniuc's local estimate, their Equation 14. -/
noncomputable def knownTotalEstimator (n k : ℕ) (g H : ℝ) : ℝ :=
  g - (k : ℝ) / n * (1 - H)

/-- For `n m k : ℕ`, the number `(n / (n - m k))² · m · heritabilityVariance n k 0`, which equals
`(n / (n - m k))² · 2 m k / (n - k)²` when `n ≠ 0` (division by `0` read as `0`). Shi, Kichaev and
Pasaniuc give this expression as an approximation of the variance of their genome-wide estimate
(their Equation 13); it is not an exact variance. -/
noncomputable def reportedGenomeVariance (n m k : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - (m : ℝ) * k)) ^ 2 *
    (m : ℝ) * heritabilityVariance n k 0

/-- **Matching retained eigenpairs gives the mean and null variance of the truncated estimator.**
Truncated-SVD local heritability and its coupled multi-locus corrections under Gaussian
summary-effect models. Let `n > 0`. At one locus let `V` and `V̂` be `p × p` positive semidefinite
matrices with unit diagonal, `β ∈ ℝᵖ` with `0 ≤ h ≤ 1`, where `h = βᵀVβ` is the source's `h²`, and
let the summary-effect vector `B` be Gaussian with mean `Vβ` and covariance `(1 − h)V/n`. The
orthonormal eigenbasis `u₀, …, u_{p−1}` of `V̂` is complete, with eigenvalues `ŵᵢ` decreasing; only
its first `k` directions are used, where `k ≤ p`, `k < rank V̂`, `n ≠ k` and `ŵᵢ > 0` for `i < k`.
With `g` the truncated form of `B` and `A` the truncated precision, `bᵀAb` is the truncated form of
`b`, the estimator built from `A` is `(n g − k)/(n − k)`, `g` has a finite second moment, and
`E[(uᵢ·B)²/ŵᵢ] = ((1 − h)uᵢᵀVuᵢ/n + (uᵢ·Vβ)²)/ŵᵢ` for `i < k`. If `Vuᵢ = wᵢuᵢ` for `i < k`, this
equals `((1 − h)wᵢ/n + wᵢ²(uᵢ·β)²)/ŵᵢ`, which is `wᵢ/(nŵᵢ)` when `β = 0`. If also `ŵᵢ = wᵢ` for
`i < k`, then with `S = ∑_{i<k} wᵢ(uᵢ·β)²`, `E[g] = k(1 − h)/n + S`, `0 ≤ S ≤ h`, and the corrected
estimator has mean `(nS − kh)/(n − k)`, which is `h` when `S = h`; if moreover `β = 0`, the
uncorrected statistic has variance `2k/n²` and the corrected estimator `2k/(n − k)²`.

If `δ, η ≥ 0`, `|uᵢᵀVuᵢ/ŵᵢ − 1| ≤ δ` and `|uᵢ·Vβ − ŵᵢ(uᵢ·β)| ≤ η` for `i < k`, then with
`Ŝ = ∑_{i<k} ŵᵢ(uᵢ·β)²` and `τ = k(1 − h)δ/n + ∑_{i<k} η(2|uᵢ·β| + η/ŵᵢ)`,
`|E[g] − (k(1 − h)/n + Ŝ)| ≤ τ` and `|E[(n g − k)/(n − k)] − (nŜ − kh)/(n − k)| ≤ |n/(n − k)| τ`.
For `m` loci, let locus `i` carry `Vᵢ`, `V̂ᵢ`, `βᵢ`, `kᵢ`, eigenvalues `wᵢⱼ` and eigenvectors `uᵢⱼ`
as above, with `n ≠ ∑ᵢ kᵢ`; genotype vectors `Xᵢ` with mean zero, covariance `Vᵢ` and finite second
moments, pairwise independent and each independent of a residual `ε` with finite second moment;
phenotype `y = ∑ᵢ βᵢ·Xᵢ + ε` with variance `1`; `hᵢ = βᵢᵀVᵢβᵢ` and `H = ∑ᵢ hᵢ`; and pairwise
independent Gaussian summary vectors `Bᵢ` with mean `Vᵢβᵢ`, covariance `(1 − H)Vᵢ/n` and truncated
forms `gᵢ`. Then `βᵢ·Xᵢ` has variance `hᵢ`, `Var y = H + Var ε`, `Var ε = 1 − H`, `0 ≤ H ≤ 1`, each
`gᵢ` has a finite second moment, and with `T = (n∑ᵢgᵢ − ∑ᵢkᵢ)/(n − ∑ᵢkᵢ)` the simultaneous equations
hold exactly when `aᵢ = gᵢ − (kᵢ/n)(1 − T)` for every `i`; these values sum to `T`.
`Var T = (n/(n − ∑ᵢkᵢ))² ∑ᵢ Var gᵢ`; with a common level `K`, `T = n/(n − mK)·∑ᵢgᵢ − mK/(n − mK)`
and `reportedGenomeVariance n m K = (n/(n − mK))²·2mK/(n − K)²`. With matching retained eigenpairs
at every locus, each statistic has expectation `kᵢ(1 − H)/n + Sᵢ` and variance
`2kᵢ(1 − H)²/n² + 4(1 − H)Sᵢ/n`, where `H` is the total and `Sᵢ` the retained signal; its
known-total correction has expectation `Sᵢ`; and at zero signal the genome-wide estimate has
variance `2∑ kᵢ/(n − ∑ kᵢ)²`. All subtractions in denominators take place in `ℝ`.

That expression is the approximation of Equation (13); it is not asserted to be an exact variance.
For `mk < n`, the source's recommendation `n/(n − mk) < 2` holds if and only if `2mk < n`. For a
deterministic known total, correction leaves variance unchanged. For a random total `R` with finite
second moment, `Var[gᵢ − (kᵢ/n)(1 − R)] = Var gᵢ + (kᵢ/n)² Var R + 2(kᵢ/n) Cov(gᵢ, R)`, which is the
source's additive form when `Cov(gᵢ, R) = 0`. Finally, the `2 × 2` correlation matrices with
off-diagonal entries `1/2` and `1/4` share a unit eigenvector, with eigenvalues `3/2` and `5/4`,
whose ratio `6/5` is not one.

Source: H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of 30 complex
traits from summary association data", American Journal of Human Genetics 99 (2016), 139–153,
https://doi.org/10.1016/j.ajhg.2016.05.013 (PMC5005444). For the truncated form and local estimator,
see Equations 7–8; for independent loci and common truncation, see Equations 9–13; for a supplied
total, see Equations 14–15. Equation 7 does not state the matching-eigenpair hypotheses used here.
Equation 15 omits the covariance term for a random total. The approximate-eigenpair bounds, the
general per-direction expectation, the exact non-null variances and the 2 × 2 example are not in the
source. -/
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
