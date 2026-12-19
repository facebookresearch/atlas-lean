/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Probability.Statistics.LinearModel.ResidualVarianceUnbiased

/-!
# Second-moment matrix and linear decodability

An activity matrix `U` with `K` rows and `P` columns holds the activity of `P` measurement
channels (neurons or voxels) in `K` experimental conditions: row `i` is the activity pattern of
condition `i` and column `j` the activity profile of channel `j`. Its second-moment matrix
`G = U Uᵀ / P` is the average of the outer products of the activity profiles. Representational
models (Diedrichsen and Kriegeskorte) are hypotheses about `G`; this file defines `G` and proves
the facts that make it their summary statistic: it determines how well every feature of the
conditions can be read out linearly, and it is what an encoding model with a prior on its
feature weights predicts.

## Main definitions

* `secondMomentMatrix U`: the second-moment matrix `U Uᵀ / P` of the activity profiles.

## Main results

* `secondMomentMatrix_eq_sum`: `G` is the average of the outer products of the activity
  profiles.
* `isGreatest_readout_quotient`: for `P ≥ 1` channels and a feature `f`, the quotient
  `vᵀ Uᵀ f fᵀ U v / vᵀ v` of read-out weights `v ≠ 0` has greatest value `P fᵀ G f`.
* `isGreatest_readout_noise_ratio`: for `P ≥ 1` and square-integrable zero-mean noise whose
  entries are uncorrelated with a common variance `σ²` (isotropic noise), the ratio of
  `vᵀ Uᵀ f fᵀ U v` to the expected noise term `𝔼[vᵀ Eᵀ f fᵀ E v]` is the quotient above divided
  by `σ² fᵀ f`, so it has greatest value `P fᵀ G f / (σ² fᵀ f)`.
* `spectrum_readout`: the `P × P` matrix `Uᵀ f fᵀ U` and the `1 × 1` matrix `fᵀ U Uᵀ f` have
  the same nonzero eigenvalues, and the only eigenvalue of the latter is `P fᵀ G f`.
* `integral_secondMomentMatrix_mul`: for `U = M W` with random weights `W` whose columns have
  square-integrable entries, mean zero and covariance `Ω`, `G = M W Wᵀ Mᵀ / P`, with expectation
  `M Ω Mᵀ` when `P ≥ 1`.
* `integral_secondMomentMatrix_mul_eq_of_eq`: feature sets with weight covariances
  `(M₁, Ω₁)` and `(M₂, Ω₂)` give the same expected second-moment matrix when
  `M₁ Ω₁ M₁ᵀ = M₂ Ω₂ M₂ᵀ`.
* `posSemidef_eq_integral_secondMomentMatrix`: a positive semidefinite `G` has an orthonormal
  basis of eigenvectors, and for each such basis the feature matrix `M` whose columns are the
  eigenvectors scaled by the square roots of their eigenvalues satisfies `G = M Mᵀ`; with random
  weights of identity covariance, `M` is an encoding model whose expected second-moment matrix
  is `G` (`P ≥ 1`).

## Implementation notes

Conditions, channels and features are indexed by arbitrary finite types `m`, `n` and `q`, with
`K`, `P` and `Q` their cardinalities. Expectations are Bochner integrals against a probability
measure, taken entry by entry for matrices, and covariances are `ProbabilityTheory.covariance`.
For isotropic noise the source takes the matrix `Eᵀ f fᵀ E` to be a constant multiple `b I` of
the identity; this matrix of rank at most one is a nonzero multiple of the identity only when
`P = 1`, so `isGreatest_readout_noise_ratio` uses its expectation, which is `σ² (fᵀ f) I` for
zero-mean, uncorrelated noise entries of common variance `σ²`. The expected noise term is
computed with `MathlibExt.Probability.Statistics.LinearModel.integral_dotProduct` and
`MathlibExt.Probability.Statistics.LinearModel.second_moment_of_cov`, applied to the entries of
the noise matrix as one random vector. For `Fin`-indexed data,
`MathlibExt.Biology.Omics.CovarianceBridge.secondMoment` (in
`Domains/Biology/Omics/CovarianceBridge.lean`) is the same matrix with observations as rows:
`secondMomentMatrix U = secondMoment Uᵀ`. In the last conclusion of
`posSemidef_eq_integral_secondMomentMatrix` the channels and the probability space live in the
universe of the conditions, so that its factorization can be used without naming universes.

## References

* [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
  understanding encoding, pattern-component, and representational-similarity analysis*
  (Eqs. (2)–(5), (7), (12), (14), (15))][diedrichsen2017representational]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace Domains.Biology.Neuroscience.SecondMomentDecoding

universe u

variable {m : Type u} {n q : Type*} [Fintype m] [Fintype n] [Fintype q]

/-- **Second-moment matrix of activity profiles.** Let $U \in \mathbb{R}^{K \times P}$ hold the
activity of $P$ measurement channels in $K$ experimental conditions, its rows indexed by a finite
set of conditions and its columns by a finite set of channels: row $u_{i,\cdot}$ is the activity
pattern of condition $i$ and column $u_{\cdot,j}$ is the activity profile of channel $j$. The
second-moment matrix of the activity profiles is the $K \times K$ matrix

$$G = \frac{U U^{\mathsf T}}{P},$$

which is the zero matrix when $P = 0$.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eq. (2))][diedrichsen2017representational]. -/
noncomputable def secondMomentMatrix (U : Matrix m n ℝ) : Matrix m m ℝ :=
  (Fintype.card n : ℝ)⁻¹ • (U * Uᵀ)

omit [Fintype m] in
/-- **The second-moment matrix averages the outer products of the activity profiles.** For an
activity matrix $U \in \mathbb{R}^{K \times P}$ with activity profiles (columns) $u_{\cdot,j}$,
the second-moment matrix $G = U U^{\mathsf T}/P$ is

$$G = \frac{1}{P} \sum_{j=1}^{P} u_{\cdot,j}\, u_{\cdot,j}^{\mathsf T},$$

both sides being the zero matrix when $P = 0$.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eq. (2))][diedrichsen2017representational]. -/
theorem secondMomentMatrix_eq_sum (U : Matrix m n ℝ) :
    secondMomentMatrix U = (Fintype.card n : ℝ)⁻¹ • ∑ j, vecMulVec (Uᵀ j) (Uᵀ j) := by
  rw [secondMomentMatrix]
  congr 1
  ext i k
  simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-! ### Linear read-out of a feature -/

-- The read-out matrix `Uᵀ f fᵀ U` is the outer product of `Uᵀ f` with itself.
omit [Fintype n] in
private theorem transpose_mul_vecMulVec_mul (U : Matrix m n ℝ) (f : m → ℝ) :
    Uᵀ * vecMulVec f f * U = vecMulVec (Uᵀ *ᵥ f) (Uᵀ *ᵥ f) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]

-- The quadratic form of an outer product `w wᵀ` is the square of a dot product.
private theorem dotProduct_vecMulVec_mulVec (w v : n → ℝ) :
    v ⬝ᵥ vecMulVec w w *ᵥ v = (w ⬝ᵥ v) ^ 2 := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm v w, sq]

-- `P fᵀ G f` is the squared length of `Uᵀ f`, also when `P = 0`.
private theorem card_mul_dotProduct_secondMomentMatrix (U : Matrix m n ℝ) (f : m → ℝ) :
    (Fintype.card n : ℝ) * (f ⬝ᵥ secondMomentMatrix U *ᵥ f) = (Uᵀ *ᵥ f) ⬝ᵥ (Uᵀ *ᵥ f) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dotProduct]
  · have hP : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [secondMomentMatrix, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hP, one_mul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- **Best linear read-out of a feature.** Let $U \in \mathbb{R}^{K \times P}$ be an activity
matrix with $P \ge 1$ channels, $G = U U^{\mathsf T}/P$ its second-moment matrix and
$f \in \mathbb{R}^K$ a feature, one value per condition. Read-out weights $v \in \mathbb{R}^P$
give the linear read-out $\hat f_i = u_{i,\cdot}\, v$ of each condition $i$. Over all nonzero
$v$, the quotient

$$\frac{v^{\mathsf T} U^{\mathsf T} f f^{\mathsf T} U v}{v^{\mathsf T} v}$$

has a greatest value, and that value is $P\, f^{\mathsf T} G f$.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eqs. (3)–(5))][diedrichsen2017representational], where isotropic noise reduces the read-out
ratio (4) to this quotient up to a constant factor. -/
theorem isGreatest_readout_quotient [Nonempty n] (U : Matrix m n ℝ) (f : m → ℝ) :
    IsGreatest {x | ∃ v : n → ℝ, v ≠ 0 ∧ x = (v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v) / (v ⬝ᵥ v)}
      ((Fintype.card n : ℝ) * (f ⬝ᵥ secondMomentMatrix U *ᵥ f)) := by
  have key (v : n → ℝ) : v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v = (Uᵀ *ᵥ f ⬝ᵥ v) ^ 2 := by
    rw [transpose_mul_vecMulVec_mul, dotProduct_vecMulVec_mulVec]
  have hpos (v : n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
    simpa using dotProduct_self_star_pos_iff.mpr hv
  rw [card_mul_dotProduct_secondMomentMatrix]
  refine ⟨?_, ?_⟩
  · by_cases hw : Uᵀ *ᵥ f = 0
    · obtain ⟨j⟩ := ‹Nonempty n›
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h j), ?_⟩
      rw [key, hw]
      simp
    · refine ⟨Uᵀ *ᵥ f, hw, ?_⟩
      rw [key, sq, mul_div_assoc, div_self (hpos _ hw).ne', mul_one]
  · rintro x ⟨v, hv, rfl⟩
    rw [key, div_le_iff₀ (hpos v hv)]
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Uᵀ *ᵥ f) v

/-! ### Isotropic noise -/

-- With zero-mean noise entries that are uncorrelated with a common variance `σ²`, the expected
-- squared read-out of the noise along `f` with weights `v` is `σ² (fᵀ f) (vᵀ v)`: the noise
-- read-out is the dot product of the entries with `c (i, j) = f i v j`, and the expected
-- quadratic form of zero-mean, uncorrelated entries is the trace of its matrix times `σ²`.
private theorem integral_noise_readout {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {E : α → Matrix m n ℝ} {σ : ℝ}
    (hE : ∀ i j, MemLp (fun ω => E ω i j) 2 μ) (hmean : ∀ i j, ∫ ω, E ω i j ∂μ = 0)
    (hvar : ∀ i j, cov[fun ω => E ω i j, fun ω => E ω i j; μ] = σ ^ 2)
    (hunc : ∀ i j k l, (i, j) ≠ (k, l) → cov[fun ω => E ω i j, fun ω => E ω k l; μ] = 0)
    (f : m → ℝ) (v : n → ℝ) :
    ∫ ω, v ⬝ᵥ ((E ω)ᵀ * vecMulVec f f * E ω) *ᵥ v ∂μ = σ ^ 2 * (f ⬝ᵥ f) * (v ⬝ᵥ v) := by
  classical
  let c : m × n → ℝ := fun p => f p.1 * v p.2
  have hcov (p r : m × n) : cov[fun ω => E ω p.1 p.2, fun ω => E ω r.1 r.2; μ] =
      if p = r then σ ^ 2 else 0 := by
    split_ifs with hpr
    · subst hpr
      exact hvar _ _
    · exact hunc _ _ _ _ hpr
  have hsecond := MathlibExt.Probability.Statistics.LinearModel.second_moment_of_cov
    (ε := fun ω (p : m × n) => E ω p.1 p.2) σ (fun p => hE p.1 p.2) hcov
    (fun p => hmean p.1 p.2)
  have hint (p r : m × n) : Integrable (fun ω => E ω p.1 p.2 * E ω r.1 r.2) μ :=
    (hE p.1 p.2).integrable_mul (hE r.1 r.2)
  have hquad := MathlibExt.Probability.Statistics.LinearModel.integral_dotProduct
    (ε := fun ω (p : m × n) => E ω p.1 p.2) σ hint hsecond (vecMulVec c c)
  -- the read-out of the noise as a dot product with the entries
  have hlin (ω : α) : (E ω)ᵀ *ᵥ f ⬝ᵥ v = c ⬝ᵥ fun p : m × n => E ω p.1 p.2 := by
    simp only [c, dotProduct, mulVec, transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt (ω : α) : v ⬝ᵥ ((E ω)ᵀ * vecMulVec f f * E ω) *ᵥ v =
      (fun p : m × n => E ω p.1 p.2) ⬝ᵥ vecMulVec c c *ᵥ fun p : m × n => E ω p.1 p.2 := by
    rw [transpose_mul_vecMulVec_mul, dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec,
      hlin]
  simp_rw [hpt]
  rw [hquad, trace_vecMulVec, dotProduct, Fintype.sum_prod_type, mul_assoc, dotProduct,
    dotProduct, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Best linear read-out under isotropic noise.** Let $U \in \mathbb{R}^{K \times P}$ be an
activity matrix with $P \ge 1$ channels, $G = U U^{\mathsf T}/P$ its second-moment matrix and
$f \in \mathbb{R}^K$ a feature. Let $E$ be a random $K \times P$ noise matrix on a probability
space whose entries $E_{ij}$ are square integrable with mean $0$, pairwise uncorrelated, and of
a common variance $\sigma^2$ (isotropic noise). For nonzero read-out weights
$v \in \mathbb{R}^P$, the ratio of the signal term $v^{\mathsf T} U^{\mathsf T} f f^{\mathsf T} U v$
to the expected noise term $\mathbb{E}[v^{\mathsf T} E^{\mathsf T} f f^{\mathsf T} E v]$ equals

$$\frac{1}{\sigma^2 f^{\mathsf T} f} \cdot
\frac{v^{\mathsf T} U^{\mathsf T} f f^{\mathsf T} U v}{v^{\mathsf T} v},$$

and over all nonzero $v$ this ratio has a greatest value, equal to
$P\, f^{\mathsf T} G f / (\sigma^2 f^{\mathsf T} f)$. A quotient whose denominator is $0$ is
read as $0$.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eqs. (4) and (5))][diedrichsen2017representational], which states for isotropic noise that the
noise term is a constant multiple of $v^{\mathsf T} v$; its expected form is derived here. -/
theorem isGreatest_readout_noise_ratio [Nonempty n] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (U : Matrix m n ℝ) (f : m → ℝ)
    {E : α → Matrix m n ℝ} {σ : ℝ}
    (hE : ∀ i j, MemLp (fun ω => E ω i j) 2 μ) (hmean : ∀ i j, ∫ ω, E ω i j ∂μ = 0)
    (hvar : ∀ i j, cov[fun ω => E ω i j, fun ω => E ω i j; μ] = σ ^ 2)
    (hunc : ∀ i j k l, (i, j) ≠ (k, l) → cov[fun ω => E ω i j, fun ω => E ω k l; μ] = 0) :
    (∀ v : n → ℝ, v ≠ 0 →
      (v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v) /
          ∫ ω, v ⬝ᵥ ((E ω)ᵀ * vecMulVec f f * E ω) *ᵥ v ∂μ =
        (σ ^ 2 * (f ⬝ᵥ f))⁻¹ * ((v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v) / (v ⬝ᵥ v))) ∧
    IsGreatest {x | ∃ v : n → ℝ, v ≠ 0 ∧ x = (v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v) /
          ∫ ω, v ⬝ᵥ ((E ω)ᵀ * vecMulVec f f * E ω) *ᵥ v ∂μ}
      ((Fintype.card n : ℝ) * (f ⬝ᵥ secondMomentMatrix U *ᵥ f) / (σ ^ 2 * (f ⬝ᵥ f))) := by
  have hratio (v : n → ℝ) :
      (v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v) /
          ∫ ω, v ⬝ᵥ ((E ω)ᵀ * vecMulVec f f * E ω) *ᵥ v ∂μ =
        (σ ^ 2 * (f ⬝ᵥ f))⁻¹ * ((v ⬝ᵥ (Uᵀ * vecMulVec f f * U) *ᵥ v) / (v ⬝ᵥ v)) := by
    rw [integral_noise_readout hE hmean hvar hunc]
    ring
  refine ⟨fun v _ => hratio v, ?_⟩
  have hc : 0 ≤ σ ^ 2 * (f ⬝ᵥ f) :=
    mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun k _ => mul_self_nonneg (f k))
  obtain ⟨⟨v₀, hv₀, h₀⟩, hub⟩ := isGreatest_readout_quotient U f
  refine ⟨⟨v₀, hv₀, ?_⟩, ?_⟩
  · rw [hratio v₀, ← h₀, inv_mul_eq_div]
  · rintro x ⟨v, hv, rfl⟩
    rw [hratio v, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hub ⟨v, hv, rfl⟩) hc

/-! ### Eigenvalues of the read-out matrix -/

/-- **Nonzero eigenvalues of the read-out matrix.** For an activity matrix
$U \in \mathbb{R}^{K \times P}$ with second-moment matrix $G = U U^{\mathsf T}/P$ and a feature
$f \in \mathbb{R}^K$, the $P \times P$ matrix $U^{\mathsf T} f f^{\mathsf T} U$ and the
$1 \times 1$ matrix $f^{\mathsf T} U U^{\mathsf T} f$ have the same nonzero real eigenvalues
(points of their spectra), and the spectrum of the latter is the single value
$P\, f^{\mathsf T} G f$.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eq. (5))][diedrichsen2017representational]. -/
theorem spectrum_readout [DecidableEq n] (U : Matrix m n ℝ) (f : m → ℝ) :
    spectrum ℝ (Uᵀ * vecMulVec f f * U) \ {0} =
        spectrum ℝ (replicateRow Unit f * U * Uᵀ * replicateCol Unit f) \ {0} ∧
      spectrum ℝ (replicateRow Unit f * U * Uᵀ * replicateCol Unit f) =
        {(Fintype.card n : ℝ) * (f ⬝ᵥ secondMomentMatrix U *ᵥ f)} := by
  have hAB : (Uᵀ * replicateCol Unit f) * (replicateRow Unit f * U) =
      Uᵀ * vecMulVec f f * U := by
    rw [vecMulVec_eq Unit, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hBA : (replicateRow Unit f * U) * (Uᵀ * replicateCol Unit f) =
      replicateRow Unit f * U * Uᵀ * replicateCol Unit f := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hchar := charpoly_mul_comm' (Uᵀ * replicateCol Unit f) (replicateRow Unit f * U)
  rw [hAB, hBA] at hchar
  refine ⟨?_, ?_⟩
  · ext μ
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot.def]
    have h := congrArg (Polynomial.eval μ) hchar
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Fintype.card_unit,
      pow_one] at h
    constructor
    · rintro ⟨hroot, hμ⟩
      refine ⟨?_, hμ⟩
      rw [hroot, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hμ)
    · rintro ⟨hroot, hμ⟩
      refine ⟨?_, hμ⟩
      rw [hroot, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hμ
  · have h1 : replicateRow Unit f * U * Uᵀ * replicateCol Unit f =
        algebraMap ℝ (Matrix Unit Unit ℝ)
          ((Fintype.card n : ℝ) * (f ⬝ᵥ secondMomentMatrix U *ᵥ f)) := by
      rw [← replicateRow_vecMul, ← replicateRow_vecMul, replicateRow_mul_replicateCol,
        card_mul_dotProduct_secondMomentMatrix, ← dotProduct_mulVec, ← mulVec_transpose]
      ext ⟨⟩ ⟨⟩
      simp [algebraMap_matrix_apply]
    rw [h1, spectrum.scalar_eq]

/-! ### Encoding models -/

omit [Fintype m] in
/-- **Expected second moment of an encoding model.** Let $M \in \mathbb{R}^{K \times Q}$ be a
feature matrix, holding the values of $Q$ features in $K$ conditions, and let $W$ be random
feature weights in $\mathbb{R}^{Q \times P}$, $P \ge 1$, on a probability space, whose columns
have a zero-mean prior with covariance $\Omega \in \mathbb{R}^{Q \times Q}$: every entry $W_{aj}$
is square integrable with mean $0$, and $\operatorname{Cov}(W_{aj}, W_{bj}) = \Omega_{ab}$ for
every channel $j$ and all features $a, b$. Then the activity matrix $U = M W$ has second-moment
matrix $G = U U^{\mathsf T}/P = M W W^{\mathsf T} M^{\mathsf T}/P$, and the expectation of $G$,
entry by entry, is

$$\mathbb{E}[G] = M \Omega M^{\mathsf T}.$$

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eqs. (7) and (12))][diedrichsen2017representational], which states it for a Gaussian prior. -/
theorem integral_secondMomentMatrix_mul [Nonempty n] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (M : Matrix m q ℝ) {W : α → Matrix q n ℝ}
    {Ω : Matrix q q ℝ} (hW : ∀ a j, MemLp (fun ω => W ω a j) 2 μ)
    (hmean : ∀ a j, ∫ ω, W ω a j ∂μ = 0)
    (hcov : ∀ j a b, cov[fun ω => W ω a j, fun ω => W ω b j; μ] = Ω a b) :
    (∀ ω, secondMomentMatrix (M * W ω) = (Fintype.card n : ℝ)⁻¹ • (M * W ω * (W ω)ᵀ * Mᵀ)) ∧
      ∀ i k, ∫ ω, secondMomentMatrix (M * W ω) i k ∂μ = (M * Ω * Mᵀ) i k := by
  refine ⟨fun ω => by rw [secondMomentMatrix, transpose_mul, Matrix.mul_assoc (M * W ω)], ?_⟩
  intro i k
  -- the second moments of the weights
  have hsecond (j : n) (a b : q) : ∫ ω, W ω a j * W ω b j ∂μ = Ω a b := by
    have h := covariance_eq_sub (hW a j) (hW b j)
    rw [hcov, hmean, hmean, mul_zero, sub_zero] at h
    exact h.symm
  have hexp (ω : α) : secondMomentMatrix (M * W ω) i k =
      (Fintype.card n : ℝ)⁻¹ * ∑ j, ∑ a, ∑ b, (M i a * M k b) * (W ω a j * W ω b j) := by
    simp only [secondMomentMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have hint (j : n) (a b : q) :
      Integrable (fun ω => (M i a * M k b) * (W ω a j * W ω b j)) μ :=
    ((hW a j).integrable_mul (hW b j)).const_mul _
  have hinner (j : n) :
      ∫ ω, ∑ a, ∑ b, (M i a * M k b) * (W ω a j * W ω b j) ∂μ =
        ∑ a, ∑ b, M i a * M k b * Ω a b := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint j a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint j a b]
    simp_rw [integral_const_mul, hsecond]
  have hP : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => hint j a b]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

omit [Fintype m] in
/-- **Feature sets that define the same representational model.** Let
$M_1 \in \mathbb{R}^{K \times Q_1}$ and $M_2 \in \mathbb{R}^{K \times Q_2}$ be feature matrices
and let $W_1$, $W_2$ be random feature weights for $P$ channels, on probability spaces that may
differ, whose columns have zero-mean priors with covariances $\Omega_1$ and $\Omega_2$: every
entry of $W_r$ is square integrable with mean $0$, and
$\operatorname{Cov}((W_r)_{aj}, (W_r)_{bj}) = (\Omega_r)_{ab}$ for every channel $j$ and all
features $a, b$ ($r = 1, 2$). If $M_1 \Omega_1 M_1^{\mathsf T} = M_2 \Omega_2 M_2^{\mathsf T}$,
then the second-moment matrices $U_r U_r^{\mathsf T}/P$ (the zero matrix when $P = 0$) of the
activity matrices $U_r = M_r W_r$ ($r = 1, 2$) have the same expectation, entry by entry.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eq. (14))][diedrichsen2017representational]. -/
theorem integral_secondMomentMatrix_mul_eq_of_eq {q₁ q₂ : Type*} [Fintype q₁]
    [Fintype q₂] {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂] {μ₁ : Measure α₁}
    {μ₂ : Measure α₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {M₁ : Matrix m q₁ ℝ} {M₂ : Matrix m q₂ ℝ} {W₁ : α₁ → Matrix q₁ n ℝ} {W₂ : α₂ → Matrix q₂ n ℝ}
    {Ω₁ : Matrix q₁ q₁ ℝ} {Ω₂ : Matrix q₂ q₂ ℝ}
    (hW₁ : ∀ a j, MemLp (fun ω => W₁ ω a j) 2 μ₁) (hmean₁ : ∀ a j, ∫ ω, W₁ ω a j ∂μ₁ = 0)
    (hcov₁ : ∀ j a b, cov[fun ω => W₁ ω a j, fun ω => W₁ ω b j; μ₁] = Ω₁ a b)
    (hW₂ : ∀ a j, MemLp (fun ω => W₂ ω a j) 2 μ₂) (hmean₂ : ∀ a j, ∫ ω, W₂ ω a j ∂μ₂ = 0)
    (hcov₂ : ∀ j a b, cov[fun ω => W₂ ω a j, fun ω => W₂ ω b j; μ₂] = Ω₂ a b)
    (h : M₁ * Ω₁ * M₁ᵀ = M₂ * Ω₂ * M₂ᵀ) (i k : m) :
    ∫ ω, secondMomentMatrix (M₁ * W₁ ω) i k ∂μ₁ = ∫ ω, secondMomentMatrix (M₂ * W₂ ω) i k ∂μ₂ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [secondMomentMatrix]
  · rw [(integral_secondMomentMatrix_mul M₁ hW₁ hmean₁ hcov₁).2,
      (integral_secondMomentMatrix_mul M₂ hW₂ hmean₂ hcov₂).2, h]

-- A positive semidefinite matrix has an orthonormal basis of eigenvectors, and for each such
-- basis the eigenvalues are nonnegative and the eigenvectors scaled by the square roots of their
-- eigenvalues factor the matrix.
private theorem posSemidef_eq_scaledEigenvectors_mul_transpose [DecidableEq m] {G : Matrix m m ℝ}
    (hG : G.PosSemidef) :
    (∃ (V : Matrix m m ℝ) (lam : m → ℝ), Vᵀ * V = 1 ∧ G * V = V * diagonal lam) ∧
      ∀ (V : Matrix m m ℝ) (lam : m → ℝ), Vᵀ * V = 1 → G * V = V * diagonal lam →
        (∀ k, 0 ≤ lam k) ∧
          G = (V * diagonal fun k => Real.sqrt (lam k)) *
            (V * diagonal fun k => Real.sqrt (lam k))ᵀ := by
  refine ⟨?_, fun V lam hV hGV => ?_⟩
  · -- an orthonormal eigenbasis from the spectral theorem
    let V : Matrix m m ℝ := hG.isHermitian.eigenvectorUnitary
    have hV : Vᵀ * V = 1 := by
      simpa only [V, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
    have hV' : V * Vᵀ = 1 := by
      simpa only [V, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
        Unitary.coe_star] using Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
    have hd := hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] at hd
    refine ⟨V, hG.isHermitian.eigenvalues, hV, ?_⟩
    calc G * V = V * (Vᵀ * G * V) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul]
      _ = V * diagonal hG.isHermitian.eigenvalues := by rw [hd]
  · have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    have hdiag : Vᵀ * G * V = diagonal lam := by
      rw [Matrix.mul_assoc, hGV, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    have hlam (k : m) : 0 ≤ lam k := by
      have hpsd : (Vᵀ * G * V).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hG.conjTranspose_mul_mul_same V
      have := hpsd.diag_nonneg (i := k)
      rwa [hdiag, diagonal_apply_eq] at this
    refine ⟨hlam, ?_⟩
    have hD : (diagonal fun k => Real.sqrt (lam k)) * (diagonal fun k => Real.sqrt (lam k))ᵀ =
        diagonal lam := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1
      funext k
      exact Real.mul_self_sqrt (hlam k)
    calc G = V * (Vᵀ * G * V) * Vᵀ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul, Matrix.mul_assoc,
            hV', Matrix.mul_one]
      _ = V * ((diagonal fun k => Real.sqrt (lam k)) *
            (diagonal fun k => Real.sqrt (lam k))ᵀ) * Vᵀ := by rw [hdiag, hD]
      _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]

/-- **Every positive semidefinite matrix is an expected second-moment matrix.** Let
$G \in \mathbb{R}^{K \times K}$ be positive semidefinite: symmetric, with
$x^{\mathsf T} G x \ge 0$ for every $x \in \mathbb{R}^K$. Then $G$ has an orthonormal basis of
eigenvectors: there are a matrix $V \in \mathbb{R}^{K \times K}$ with
$V^{\mathsf T} V = I$ and reals $\lambda_c$ with $G V = V \operatorname{diag}(\lambda)$, so that
the columns $v_c$ of $V$ satisfy $G v_c = \lambda_c v_c$. Fix such $V$ and $\lambda$, and let
$M = V \operatorname{diag}(\sqrt{\lambda_c})$ be the feature matrix whose column $c$ is
$\sqrt{\lambda_c}\, v_c$. Then the $\lambda_c$ are nonnegative and

$$G = M M^{\mathsf T}.$$

Moreover, let $W \in \mathbb{R}^{K \times P}$, $P \ge 1$, be random feature weights on a
probability space whose columns have a zero-mean prior with identity covariance: every entry
$W_{aj}$ is square integrable with mean $0$, and $\operatorname{Cov}(W_{aj}, W_{bj})$ is $1$ if
$a = b$ and $0$ otherwise, for every channel $j$. Then the activity matrix $U = M W$ of this
encoding model has second-moment matrix $U U^{\mathsf T}/P$ with expectation $G$, entry by entry.

Source: [J. Diedrichsen and N. Kriegeskorte, *Representational models: A common framework for
understanding encoding, pattern-component, and representational-similarity analysis*
(Eq. (15))][diedrichsen2017representational]. -/
theorem posSemidef_eq_integral_secondMomentMatrix [DecidableEq m] {G : Matrix m m ℝ}
    (hG : G.PosSemidef) :
    (∃ (V : Matrix m m ℝ) (lam : m → ℝ), Vᵀ * V = 1 ∧ G * V = V * diagonal lam) ∧
      ∀ (V : Matrix m m ℝ) (lam : m → ℝ), Vᵀ * V = 1 → G * V = V * diagonal lam →
        (∀ c, 0 ≤ lam c) ∧
          G = (V * diagonal fun c => Real.sqrt (lam c)) *
            (V * diagonal fun c => Real.sqrt (lam c))ᵀ ∧
          ∀ {p : Type u} [Fintype p] [Nonempty p] {α : Type u} [MeasurableSpace α]
            {μ : Measure α} [IsProbabilityMeasure μ] {W : α → Matrix m p ℝ},
            (∀ a j, MemLp (fun ω => W ω a j) 2 μ) → (∀ a j, ∫ ω, W ω a j ∂μ = 0) →
            (∀ j a b, cov[fun ω => W ω a j, fun ω => W ω b j; μ] = (1 : Matrix m m ℝ) a b) →
            ∀ i k, ∫ ω, secondMomentMatrix
              ((V * diagonal fun c => Real.sqrt (lam c)) * W ω) i k ∂μ = G i k := by
  obtain ⟨hex, hfac⟩ := posSemidef_eq_scaledEigenvectors_mul_transpose hG
  refine ⟨hex, fun V lam hV hGV => ?_⟩
  obtain ⟨hlam, hGM⟩ := hfac V lam hV hGV
  refine ⟨hlam, hGM, fun hW hmean hcov i k => ?_⟩
  rw [(integral_secondMomentMatrix_mul _ hW hmean hcov).2, Matrix.mul_one, ← hGM]

end Domains.Biology.Neuroscience.SecondMomentDecoding
