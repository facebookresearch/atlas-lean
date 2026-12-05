/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Centering
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Common bias of preliminary log-linear estimators of differential abundance

For samples $i$ with covariate rows $x_i$ (the rows of a design matrix $X$ whose column $k_0$ is
the intercept) and taxa $j$, the log observed counts follow
$o_{ij}=s_i+c_j+b_j^{\mathsf T}x_i+e_{ij}$, with log sampling fractions $s_i$, log sequencing
efficiencies $c_j$ and log fold changes $b_j$ (`logCount`). Centering over samples removes $c_j$
and leaves $y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ (`sampleCenter_logCount`).

The preliminary estimators alternate the updates
$\theta\leftarrow d^{-1}\sum_j(y_j-X\beta_j)$ and
$\beta_j\leftarrow(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta)$
(`thetaStep`, `betaStep`). Write $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$, so that $I-P$ is the
residual-maker matrix (`residualMatrix`), and suppose there is at least one taxon. Then:

* the fixed points are exactly the pairs with $(I-P)\theta^*=(I-P)\bar y$ and
  $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$, where $\bar y$ is the mean of the
  taxa columns (`isAlternatingFixedPoint_iff`); when $X^{\mathsf T}X$ is invertible they are
  invariant under $(\theta^*,\beta^*)\mapsto(\theta^*+X\gamma,\beta^*-\gamma)$
  (`isAlternatingFixedPoint_add_mulVec`);
* when $X^{\mathsf T}X$ is invertible, the iteration started at $\theta=0$ reaches the fixed
  point $\theta^*=(I-P)\bar y$, $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$ after one update
  (`alternatingIterate_succ`, `isAlternatingFixedPoint_prelim`, `prelimBeta_eq_olsEstimator`);
* when $X^{\mathsf T}X$ is invertible and $y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$,
  every fixed point satisfies $(I-P)(\theta^*-\theta)=(I-P)\bar\epsilon$
  (`residualMatrix_mulVec_sub_of_isAlternatingFixedPoint`); so, when the errors are integrable
  with mean zero and $\theta^*$ is integrable, $\mathbb E\theta^*=\theta-X\delta$ and
  $\mathbb E\beta_j^*=\beta_j+\delta$ for one vector $\delta$ shared by every taxon
  (`existsUnique_commonShift`), with $\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ for the
  iteration's fixed point (`integral_prelim`).

The file also defines the sandwich variance estimator, proves it positive semidefinite, and
defines the three-component Gaussian mixture used to estimate $\delta$ and the bias-corrected
contrast $A(\beta_j^*-\hat\delta)$.

Source: H. Lin and S. D. Peddada, “Multigroup analysis of compositions of microbiomes with
covariate adjustments and repeated measures”, *Nature Methods* 21 (2024), 83–91, Methods,
Assumptions 1–3, equations (1)–(16) and Algorithm 1.
<https://doi.org/10.1038/s41592-023-02092-7>
-/

@[expose] public section

namespace Domains.Biology.Omics.PreliminaryLogLinearBias

open Finset Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.LinearModel
open scoped BigOperators NNReal

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]

/-! ### The log-linear model and centering over samples -/

/-- **Log observed count model.** For samples $i$ with covariate rows $x_i$ (the rows of the
design matrix $X$), taxa $j$, log sampling fractions $s_i$, log sequencing efficiencies $c_j$,
log fold changes $b_j$ of the absolute abundance and errors $e_{ij}$, the log observed count is

$$o_{ij}=s_i+c_j+b_j^{\mathsf T}x_i+e_{ij}.$$

The definition is the formula only: it imposes none of the source's conditions on the errors
(mean $\mathbb E(e_{ij})=0$, variance $\operatorname{Var}(e_{ij})=\sigma^2_{ij}$, independence
across samples).

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Assumptions 1–3 and
equation (1). -/
noncomputable def logCount (X : Matrix ι κ ℝ) (s : ι → ℝ) (c : τ → ℝ) (b : τ → κ → ℝ)
    (e : ι → τ → ℝ) : ι → τ → ℝ :=
  fun i j => s i + c j + X i ⬝ᵥ b j + e i j

/-- **Centering over samples.** For a vector $v$ indexed by the $n$ samples, the centered vector
is $Hv$, where $H=I-n^{-1}J$ is the centering matrix (`Matrix.centering`) and $J$ is the
$n\times n$ matrix of ones. -/
noncomputable def meanCenter (v : ι → ℝ) : ι → ℝ :=
  centering ι *ᵥ v

omit [Fintype κ] [DecidableEq κ] in
/-- **Entries of the centered vector.** For a vector $v$ indexed by the $n$ samples and every
sample $i$, the centered vector $Hv$ has entry $v_i-\bar v$, where $\bar v=n^{-1}\sum_{i}v_{i}$
is the mean of $v$ over the samples. -/
theorem meanCenter_apply (v : ι → ℝ) (i : ι) : meanCenter v i = v i - 𝔼 i', v i' := by
  simp only [meanCenter, centering, sub_mulVec, one_mulVec, Pi.sub_apply, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Fintype.expect_eq_sum_div_card]
  simp [mulVec, dotProduct, div_eq_inv_mul]

/-- **Centered log counts.** For log counts $o_{ij}$ of sample $i$ and taxon $j$, the centered
log counts of taxon $j$ are $Ho_{\cdot j}$: the column $o_{\cdot j}$ of taxon $j$ multiplied by
the centering matrix $H=I-n^{-1}J$ over the $n$ samples (`meanCenter`).

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (3). -/
noncomputable def sampleCenter (o : ι → τ → ℝ) : ι → τ → ℝ :=
  fun i j => meanCenter (fun i' => o i' j) i

/-- **Centered coefficients.** For a design matrix $X$ with rows $x_i$ over the $n$ samples, an
index $k_0$ (the intercept column in the model) and coefficients $b_j$, the centered coefficients
are

$$\beta_j=b_j-\Bigl(\frac1n\sum_{i=1}^n x_i^{\mathsf T}b_j\Bigr)\,e_{k_0},$$

where $e_{k_0}$ is the standard basis vector of index $k_0$ (an empty mean is $0$). -/
noncomputable def centeredCoef (X : Matrix ι κ ℝ) (k₀ : κ) (b : τ → κ → ℝ) : τ → κ → ℝ :=
  fun j => b j - (𝔼 i, X i ⬝ᵥ b j) • Pi.single k₀ 1

omit [DecidableEq ι] [Fintype τ] in
/-- **Centering leaves the non-intercept coefficients unchanged.** For a design matrix $X$, an
index $k_0$, coefficients $b_j$, a taxon $j$ and every covariate $k\ne k_0$, the centered
coefficient equals the original one: $\beta_{jk}=b_{jk}$. -/
theorem centeredCoef_of_ne (X : Matrix ι κ ℝ) {k₀ k : κ} (hk : k ≠ k₀) (b : τ → κ → ℝ)
    (j : τ) : centeredCoef X k₀ b j k = b j k := by
  simp [centeredCoef, hk]

omit [Fintype τ] in
/-- **Centering removes the taxon effects.** Suppose column $k_0$ of the design matrix $X$ is the
intercept, $x_{ik_0}=1$ for every sample $i$. Then the centered log counts
$y_{ij}=o_{ij}-\bar o_{\cdot j}$ of the model $o_{ij}=s_i+c_j+b_j^{\mathsf T}x_i+e_{ij}$ satisfy

$$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij},\qquad\theta_i=s_i-\bar s,\qquad
\epsilon_{ij}=e_{ij}-\bar e_{\cdot j},$$

where $\bar o_{\cdot j}$, $\bar s$ and $\bar e_{\cdot j}$ are means over the $n$ samples (a vector
centered over samples has entries $v_i-\bar v$, `meanCenter_apply`) and
$\beta_j=b_j-\bigl(n^{-1}\sum_ix_i^{\mathsf T}b_j\bigr)e_{k_0}$ are the centered coefficients, so
$\beta_{jk}=b_{jk}$ for $k\ne k_0$ (`centeredCoef_of_ne`). The log efficiencies $c_j$ cancel.
This is a pointwise identity; it needs no probability law.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (3). -/
theorem sampleCenter_logCount (X : Matrix ι κ ℝ) {k₀ : κ} (hX : ∀ i, X i k₀ = 1) (s : ι → ℝ)
    (c : τ → ℝ) (b : τ → κ → ℝ) (e : ι → τ → ℝ) (i : ι) (j : τ) :
    sampleCenter (logCount X s c b e) i j =
      meanCenter s i + X i ⬝ᵥ centeredCoef X k₀ b j + sampleCenter e i j := by
  have : Nonempty ι := ⟨i⟩
  simp only [sampleCenter, meanCenter_apply, logCount, centeredCoef, dotProduct_sub,
    dotProduct_smul, dotProduct_single, hX, expect_add_distrib, Fintype.expect_const, smul_eq_mul,
    mul_one]
  ring

/-! ### The alternating algorithm and its fixed points -/

/-- **θ-update of the alternating algorithm.** For a design matrix $X$, centered log counts
$y$ (taxon $j$'s column is $y_j$) and coefficient vectors $\beta_j$, the update of the
sample-specific bias is the mean over the $d$ taxa

$$\theta\leftarrow\frac1d\sum_{j=1}^d\bigl(y_j-X\beta_j\bigr)$$

(an empty mean is $0$).

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1. -/
noncomputable def thetaStep (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (β : τ → κ → ℝ) : ι → ℝ :=
  fun i => 𝔼 j, (y i j - (X *ᵥ β j) i)

/-- **β-update of the alternating algorithm.** For a design matrix $X$, centered log counts
$y$ and a sample-specific bias $\theta$, the coefficients of each taxon $j$ are computed from its
bias-corrected column $y_j-\theta$:

$$\beta_j\leftarrow(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta).$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so the update
gives $0$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1. -/
noncomputable def betaStep (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ) : τ → κ → ℝ :=
  fun j => olsEstimator X (fun i => y i j - θ i)

/-- **Iterates of the alternating algorithm.** Step $0$ is the initialization $\theta=0$,
$\beta_j=(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$; step $t+1$ applies the θ-update
$\theta\leftarrow d^{-1}\sum_j(y_j-X\beta_j)$ to the coefficients of step $t$ and then the
β-update $\beta_j\leftarrow(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta)$ to the new $\theta$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1. -/
noncomputable def alternatingIterate (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) : ℕ → (ι → ℝ) × (τ → κ → ℝ)
  | 0 => (0, betaStep X y 0)
  | t + 1 => (thetaStep X y (alternatingIterate X y t).2,
      betaStep X y (thetaStep X y (alternatingIterate X y t).2))

/-- **Fixed points of the alternating algorithm.** A pair $(\theta^*,\beta^*)$ is a fixed point
when it solves both updates at once:

$$\theta^*=\frac1d\sum_{j=1}^d\bigl(y_j-X\beta_j^*\bigr),\qquad
\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)\quad\text{for every taxon }j.$$

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (4). -/
def IsAlternatingFixedPoint (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ)
    (β : τ → κ → ℝ) : Prop :=
  θ = thetaStep X y β ∧ β = betaStep X y θ

/-- **Preliminary estimator of the sample-specific bias.** For a design matrix $X$ and centered
log counts $y$,

$$\theta^*=(I-P)\bar y,\qquad P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T},$$

where $\bar y_i=d^{-1}\sum_j y_{ij}$ is the mean over the $d$ taxa (an empty mean is $0$). When
$X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so $P=0$ and
$\theta^*=\bar y$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1 and equation (4). -/
noncomputable def prelimTheta (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) : ι → ℝ :=
  residualMatrix X *ᵥ fun i => 𝔼 j, y i j

/-- **Preliminary coefficient estimators.** For a design matrix $X$ and centered log counts $y$,

$$\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$$

for every taxon $j$, where $\theta^*$ is the preliminary estimator of the sample-specific bias
(`prelimTheta`). When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix,
so $\beta_j^*=0$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1 and equation (4). -/
noncomputable def prelimBeta (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) : τ → κ → ℝ :=
  betaStep X y (prelimTheta X y)

/-- **Common shift of the preliminary coefficients.** For a design matrix $X$ and a
sample-specific bias $\theta$,

$$\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta.$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so $\delta=0$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (6) and (7). -/
noncomputable def commonShift (X : Matrix ι κ ℝ) (θ : ι → ℝ) : κ → ℝ :=
  olsMatrix X *ᵥ θ

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem expect_mulVec_apply {m : Type*} [Fintype m] (A : Matrix ι m ℝ)
    (v : τ → m → ℝ) (i : ι) :
    𝔼 j, (A *ᵥ v j) i = (A *ᵥ fun l => 𝔼 j, v j l) i := by
  simp only [mulVec, dotProduct, mul_expect]
  exact expect_sum_comm _ _ _

private theorem one_sub_residualMatrix (X : Matrix ι κ ℝ) :
    1 - residualMatrix X = X * olsMatrix X := by
  rw [residualMatrix, sub_sub_cancel]

omit [Fintype τ] in
theorem mulVec_betaStep (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ) (j : τ) :
    X *ᵥ betaStep X y θ j = (1 - residualMatrix X) *ᵥ fun i => y i j - θ i := by
  rw [one_sub_residualMatrix, betaStep, olsEstimator, mulVec_mulVec]

/-- **θ-update after a β-update.** If there is at least one taxon, then for every $\theta$

$$\frac1d\sum_{j=1}^d\Bigl(y_j-X(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta)\Bigr)
=(I-P)\bar y+P\theta,$$

where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$. -/
theorem thetaStep_betaStep [Nonempty τ] (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ) :
    thetaStep X y (betaStep X y θ) =
      residualMatrix X *ᵥ (fun i => 𝔼 j, y i j) + (1 - residualMatrix X) *ᵥ θ := by
  funext i
  set Q := 1 - residualMatrix X with hQ
  have h : ∀ j, y i j - (X *ᵥ betaStep X y θ j) i =
      y i j - (Q *ᵥ fun i' => y i' j) i + (Q *ᵥ θ) i := by
    intro j
    rw [mulVec_betaStep, show (fun i' => y i' j - θ i') = (fun i' => y i' j) - θ from rfl,
      mulVec_sub, Pi.sub_apply]
    ring
  have hR : (residualMatrix X *ᵥ fun i => 𝔼 j, y i j) i =
      (𝔼 j, y i j) - (Q *ᵥ fun i => 𝔼 j, y i j) i := by
    rw [hQ, sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  simp only [thetaStep, Pi.add_apply]
  rw [Finset.expect_congr rfl fun j _ => h j, expect_add_distrib, expect_sub_distrib,
    Fintype.expect_const, expect_mulVec_apply Q (fun j i' => y i' j) i, hR]

/-- **Characterization of the fixed points.** Suppose there is at least one taxon. A pair
$(\theta^*,\beta^*)$ is a fixed point of the alternating algorithm for the design matrix $X$ and
centered log counts $y$ exactly when

$$(I-P)\theta^*=(I-P)\bar y\qquad\text{and}\qquad
\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)\ \text{for every taxon }j,$$

where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$. The first
condition involves only $(I-P)\theta^*$, and the second gives $\beta^*$ in terms of $\theta^*$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (4) and (5). -/
theorem isAlternatingFixedPoint_iff [Nonempty τ] {X : Matrix ι κ ℝ} {y : ι → τ → ℝ}
    {θ : ι → ℝ} {β : τ → κ → ℝ} :
    IsAlternatingFixedPoint X y θ β ↔
      residualMatrix X *ᵥ θ = residualMatrix X *ᵥ (fun i => 𝔼 j, y i j) ∧
        β = betaStep X y θ := by
  constructor
  · rintro ⟨hθ, hβ⟩
    refine ⟨?_, hβ⟩
    rw [hβ, thetaStep_betaStep, sub_mulVec, one_mulVec] at hθ
    have h0 : residualMatrix X *ᵥ (fun i => 𝔼 j, y i j) - residualMatrix X *ᵥ θ = 0 := by
      calc _ = (residualMatrix X *ᵥ (fun i => 𝔼 j, y i j) + (θ - residualMatrix X *ᵥ θ)) - θ := by
            abel
        _ = 0 := by rw [← hθ, sub_self]
    exact (sub_eq_zero.mp h0).symm
  · rintro ⟨hR, hβ⟩
    refine ⟨?_, hβ⟩
    rw [hβ, thetaStep_betaStep, sub_mulVec, one_mulVec, ← hR]
    abel

/-- **The fixed point reached by the algorithm.** If $X^{\mathsf T}X$ is invertible and there is
at least one taxon, then for centered log counts $y$ the preliminary estimators
$\theta^*=(I-P)\bar y$ and $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$ form a fixed
point of the alternating algorithm, where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and
$\bar y_i=d^{-1}\sum_jy_{ij}$. -/
theorem isAlternatingFixedPoint_prelim [Nonempty τ] {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X))
    (y : ι → τ → ℝ) : IsAlternatingFixedPoint X y (prelimTheta X y) (prelimBeta X y) := by
  rw [isAlternatingFixedPoint_iff]
  exact ⟨by rw [prelimTheta, mulVec_mulVec, residualMatrix_mul_self hX], rfl⟩

/-- **The preliminary coefficients are taxon-wise least-squares fits.** If $X^{\mathsf T}X$ is
invertible, then for centered log counts $y$ and every taxon $j$ the preliminary coefficient
estimator $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$, with
$\theta^*=(I-P)\bar y$, equals $(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$, because
$(X^{\mathsf T}X)^{-1}X^{\mathsf T}(I-P)=0$. Here $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and
$\bar y_i=d^{-1}\sum_jy_{ij}$. -/
theorem prelimBeta_eq_olsEstimator {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X)) (y : ι → τ → ℝ)
    (j : τ) : prelimBeta X y j = olsEstimator X (fun i => y i j) := by
  rw [prelimBeta, betaStep, prelimTheta, olsEstimator, olsEstimator,
    show (fun i => y i j - (residualMatrix X *ᵥ fun i => 𝔼 j, y i j) i) =
      (fun i => y i j) - residualMatrix X *ᵥ (fun i => 𝔼 j, y i j) from rfl,
    mulVec_sub, mulVec_mulVec, olsMatrix_mul_residualMatrix hX, zero_mulVec, sub_zero]

/-- **The algorithm stops after one update.** If $X^{\mathsf T}X$ is invertible and there is at
least one taxon, every iterate after the initialization of the alternating algorithm, started at
$\theta=0$ and $\beta_j=(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$, equals the preliminary estimators

$$\theta^*=(I-P)\bar y,\qquad\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*),$$

with $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1 and equation (4). -/
theorem alternatingIterate_succ [Nonempty τ] {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X))
    (y : ι → τ → ℝ) (t : ℕ) :
    alternatingIterate X y (t + 1) = (prelimTheta X y, prelimBeta X y) := by
  have hθ : ∀ β, β = betaStep X y (prelimTheta X y) ∨ β = betaStep X y 0 →
      thetaStep X y β = prelimTheta X y := by
    rintro β (rfl | rfl)
    · rw [thetaStep_betaStep, sub_mulVec, one_mulVec, prelimTheta, mulVec_mulVec,
        residualMatrix_mul_self hX]
      abel
    · rw [thetaStep_betaStep, mulVec_zero, add_zero, prelimTheta]
  induction t with
  | zero => simp only [alternatingIterate, hθ _ (Or.inr rfl), prelimBeta]
  | succ t ih =>
    rw [alternatingIterate, ih]
    dsimp only
    rw [hθ (prelimBeta X y) (Or.inl rfl)]
    rfl

omit [Fintype τ] in
/-- **Shifting θ by a fitted vector shifts every coefficient vector equally.** If
$X^{\mathsf T}X$ is invertible, then for every vector $\gamma$ of covariate coefficients the
β-update at $\theta+X\gamma$ is the β-update at $\theta$ minus $\gamma$, for every taxon:

$$(X^{\mathsf T}X)^{-1}X^{\mathsf T}\bigl(y_j-\theta-X\gamma\bigr)
=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta)-\gamma.$$ -/
theorem betaStep_add_mulVec {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X)) (y : ι → τ → ℝ)
    (θ : ι → ℝ) (γ : κ → ℝ) (j : τ) :
    betaStep X y (θ + X *ᵥ γ) j = betaStep X y θ j - γ := by
  simp only [betaStep, olsEstimator]
  rw [show (fun i => y i j - (θ + X *ᵥ γ) i) = (fun i => y i j - θ i) - X *ᵥ γ by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring,
    mulVec_sub, mulVec_mulVec, olsMatrix_mul_self hX, one_mulVec]

/-- **The fixed points form an affine family.** Suppose $X^{\mathsf T}X$ is invertible and there
is at least one taxon. If $(\theta^*,\beta^*)$ is a fixed point of the alternating algorithm for
centered log counts $y$, then so is $(\theta^*+X\gamma,\ \beta_j^*-\gamma)$ for every vector
$\gamma$ of covariate coefficients, with the same $\gamma$ subtracted from the coefficients of
every taxon $j$. -/
theorem isAlternatingFixedPoint_add_mulVec [Nonempty τ] {X : Matrix ι κ ℝ}
    (hX : IsUnit (Xᵀ * X)) {y : ι → τ → ℝ} {θ : ι → ℝ} {β : τ → κ → ℝ}
    (h : IsAlternatingFixedPoint X y θ β) (γ : κ → ℝ) :
    IsAlternatingFixedPoint X y (θ + X *ᵥ γ) (fun j => β j - γ) := by
  rw [isAlternatingFixedPoint_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [mulVec_add, mulVec_mulVec, residualMatrix_mul hX, zero_mulVec, add_zero, h.1]
  · funext j
    rw [betaStep_add_mulVec hX, h.2]

/-- **Only a fitted error in θ survives.** Suppose $X^{\mathsf T}X$ is invertible and there is
at least one taxon, and the centered log counts follow
$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$. Then every fixed point
$(\theta^*,\beta^*)$ of the alternating algorithm satisfies

$$(I-P)(\theta^*-\theta)=(I-P)\bar\epsilon,\qquad\bar\epsilon_i=\frac1d\sum_{j=1}^d\epsilon_{ij},$$

with $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$: the error of $\theta^*$ outside the column space of
$X$ is that of the mean error over taxa. This is a pointwise identity.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (5) and the
rearrangement after it. -/
theorem residualMatrix_mulVec_sub_of_isAlternatingFixedPoint [Nonempty τ] {X : Matrix ι κ ℝ}
    (hX : IsUnit (Xᵀ * X)) {θ θs : ι → ℝ} {β βs : τ → κ → ℝ} {ϵ : ι → τ → ℝ}
    (h : IsAlternatingFixedPoint X (fun i j => θ i + (X *ᵥ β j) i + ϵ i j) θs βs) :
    residualMatrix X *ᵥ (θs - θ) = residualMatrix X *ᵥ (fun i => 𝔼 j, ϵ i j) := by
  rw [isAlternatingFixedPoint_iff] at h
  have hmean : (fun i => 𝔼 j, (θ i + (X *ᵥ β j) i + ϵ i j)) =
      θ + X *ᵥ (fun k => 𝔼 j, β j k) + fun i => 𝔼 j, ϵ i j := by
    funext i
    simp only [expect_add_distrib, Fintype.expect_const, Pi.add_apply,
      expect_mulVec_apply X β i]
  rw [mulVec_sub, h.1, hmean, mulVec_add, mulVec_add, mulVec_mulVec, residualMatrix_mul hX,
    zero_mulVec, add_zero]
  abel

/-- **Fixed-point equation for θ.** Suppose $X^{\mathsf T}X$ is invertible and there is at least
one taxon, and the centered log counts follow
$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ for a vector $\theta$, coefficient vectors
$\beta_j$ and errors $\epsilon_{ij}$. Then every fixed point $(\theta^*,\beta^*)$ of the
alternating algorithm for these centered log counts satisfies

$$\theta^*=(I-P)\theta+P\theta^*+(I-P)\bar\epsilon,$$

with $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar\epsilon_i=d^{-1}\sum_j\epsilon_{ij}$. This is
a pointwise identity.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (5). -/
theorem eq_of_isAlternatingFixedPoint [Nonempty τ] {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X))
    {θ θs : ι → ℝ} {β βs : τ → κ → ℝ} {ϵ : ι → τ → ℝ}
    (h : IsAlternatingFixedPoint X (fun i j => θ i + (X *ᵥ β j) i + ϵ i j) θs βs) :
    θs = residualMatrix X *ᵥ θ + (1 - residualMatrix X) *ᵥ θs +
      residualMatrix X *ᵥ (fun i => 𝔼 j, ϵ i j) := by
  have h' := residualMatrix_mulVec_sub_of_isAlternatingFixedPoint hX h
  rw [← h', mulVec_sub, sub_mulVec, one_mulVec]
  abel

/-! ### Expectations: the shared bias -/

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype τ] in
private theorem integral_mulVec_apply {m : Type*} [Fintype m] (A : Matrix ι m ℝ)
    {f : Ω → m → ℝ} (hf : ∀ l, Integrable (fun ω => f ω l) μ) (i : ι) :
    ∫ ω, (A *ᵥ f ω) i ∂μ = (A *ᵥ fun l => ∫ ω, f ω l ∂μ) i := by
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ fun l _ => (hf l).const_mul _]
  simp only [integral_const_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype τ] in
private theorem integrable_mulVec_apply {m : Type*} [Fintype m] (A : Matrix ι m ℝ)
    {f : Ω → m → ℝ} (hf : ∀ l, Integrable (fun ω => f ω l) μ) (i : ι) :
    Integrable (fun ω => (A *ᵥ f ω) i) μ := by
  simp only [mulVec, dotProduct]
  exact integrable_finsetSum _ fun l _ => (hf l).const_mul _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem integral_expect {f : Ω → τ → ℝ} (hf : ∀ j, Integrable (fun ω => f ω j) μ) :
    ∫ ω, 𝔼 j, f ω j ∂μ = 𝔼 j, ∫ ω, f ω j ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun j _ => hf j]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem integrable_expect {f : Ω → τ → ℝ} (hf : ∀ j, Integrable (fun ω => f ω j) μ) :
    Integrable (fun ω => 𝔼 j, f ω j) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun j _ => hf j).div_const _

variable [IsProbabilityMeasure μ]

/-- **Common bias of the preliminary estimators.** Let $\mu$ be a probability measure on
outcomes $\omega$, let $X$ be a design matrix with $X^{\mathsf T}X$ invertible, and suppose there
is at least one taxon. Suppose the centered log counts follow

$$y_{ij}(\omega)=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}(\omega),$$

where every error $\epsilon_{ij}$ is integrable with $\mathbb E\epsilon_{ij}=0$. Let
$(\theta^*(\omega),\beta^*(\omega))$ be, for almost every outcome, a fixed point of the
alternating algorithm, with integrable components $\theta_i^*$. Set
$\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(\theta-\mathbb E\theta^*)$. Then

$$\mathbb E\theta^*=\theta-X\delta\qquad\text{and}\qquad
\mathbb E\beta_j^*=\beta_j+\delta\quad\text{for every taxon }j.$$

No independence across samples or taxa is required.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (5)–(7). -/
theorem integral_of_isAlternatingFixedPoint [Nonempty τ] {X : Matrix ι κ ℝ}
    (hX : IsUnit (Xᵀ * X)) (θ : ι → ℝ) (β : τ → κ → ℝ) {ϵ : Ω → ι → τ → ℝ}
    (hint : ∀ i j, Integrable (fun ω => ϵ ω i j) μ) (hmean : ∀ i j, ∫ ω, ϵ ω i j ∂μ = 0)
    {θs : Ω → ι → ℝ} {βs : Ω → τ → κ → ℝ} (hθs : ∀ i, Integrable (fun ω => θs ω i) μ)
    (hfix : ∀ᵐ ω ∂μ, IsAlternatingFixedPoint X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j)
      (θs ω) (βs ω)) :
    (fun i => ∫ ω, θs ω i ∂μ) =
        θ - X *ᵥ (olsMatrix X *ᵥ (θ - fun i => ∫ ω, θs ω i ∂μ)) ∧
      ∀ j k, ∫ ω, βs ω j k ∂μ = β j k + (olsMatrix X *ᵥ (θ - fun i => ∫ ω, θs ω i ∂μ)) k := by
  set m : ι → ℝ := fun i => ∫ ω, θs ω i ∂μ with hm
  set δ : κ → ℝ := olsMatrix X *ᵥ (θ - m) with hδ
  -- `(I - P)(𝔼θ* - θ) = 0`.
  have hR : residualMatrix X *ᵥ (m - θ) = 0 := by
    funext i
    have hsub : ∀ l, Integrable (fun ω => (θs ω - θ) l) μ := fun l =>
      (hθs l).sub (integrable_const _)
    have hbar : ∀ l, Integrable (fun ω => 𝔼 j, ϵ ω l j) μ := fun l =>
      integrable_expect fun j => hint l j
    have h1 : (residualMatrix X *ᵥ (m - θ)) i =
        ∫ ω, (residualMatrix X *ᵥ (θs ω - θ)) i ∂μ := by
      rw [integral_mulVec_apply _ hsub]
      congr 2
      funext l
      simp only [Pi.sub_apply, hm]
      rw [integral_sub (hθs l) (integrable_const _), integral_const, probReal_univ, one_smul]
    have h2 : ∫ ω, (residualMatrix X *ᵥ (θs ω - θ)) i ∂μ =
        ∫ ω, (residualMatrix X *ᵥ fun l => 𝔼 j, ϵ ω l j) i ∂μ := by
      refine integral_congr_ae (hfix.mono fun ω hω => ?_)
      exact congrFun (residualMatrix_mulVec_sub_of_isAlternatingFixedPoint hX hω) i
    rw [h1, h2, integral_mulVec_apply _ hbar]
    have h0 : (fun l => ∫ ω, 𝔼 j, ϵ ω l j ∂μ) = 0 := by
      funext l
      rw [integral_expect fun j => hint l j]
      simp [hmean]
    rw [h0, mulVec_zero]
  -- Hence `𝔼θ* = θ - X δ`.
  have hθ : m = θ - X *ᵥ δ := by
    have hP : m - θ = (X * olsMatrix X) *ᵥ (m - θ) := by
      rw [← one_sub_residualMatrix, sub_mulVec, one_mulVec, hR, sub_zero]
    rw [hδ, ← neg_sub m θ, mulVec_neg, mulVec_neg, mulVec_mulVec, ← hP]
    abel
  refine ⟨hθ, fun j k => ?_⟩
  -- The error of taxon `j`'s fit has mean zero.
  set η : Ω → ι → ℝ := fun ω i => ϵ ω i j + (m i - θs ω i) with hη
  have hηint : ∀ i, Integrable (fun ω => η ω i) μ := fun i =>
    (hint i j).add ((integrable_const _).sub (hθs i))
  have hηmean : ∀ i, ∫ ω, η ω i ∂μ = 0 := by
    intro i
    have hc : Integrable (fun ω => m i - θs ω i) μ := (integrable_const _).sub (hθs i)
    simp only [hη]
    rw [integral_add (hint i j) hc, integral_sub (integrable_const _) (hθs i), integral_const,
      probReal_univ, one_smul, hmean]
    simp [hm]
  have hfit : ∀ᵐ ω ∂μ, βs ω j k = olsEstimator X (X *ᵥ (β j + δ) + η ω) k := by
    filter_upwards [hfix] with ω hω
    rw [hω.2, betaStep]
    congr 2
    funext i
    have hi := congrFun hθ i
    simp only [Pi.sub_apply] at hi
    simp only [hη, Pi.add_apply, mulVec_add]
    rw [hi]
    ring
  rw [integral_congr_ae hfit, integral_olsEstimator_apply hX (β j + δ) hηint hηmean k,
    Pi.add_apply]

/-- **A single shift for every taxon.** Let $\mu$ be a probability measure on outcomes $\omega$,
let $X$ be a design matrix with $X^{\mathsf T}X$ invertible, and suppose there is at least one
taxon. Suppose the centered log counts follow
$y_{ij}(\omega)=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}(\omega)$, where every error
$\epsilon_{ij}$ is integrable with $\mathbb E\epsilon_{ij}=0$, and let
$(\theta^*(\omega),\beta^*(\omega))$ be, for almost every outcome, a fixed point of the
alternating algorithm, with integrable components $\theta_i^*$. Then there is exactly one vector
$\delta$ of covariate coefficients with

$$\mathbb E\theta^*=\theta-X\delta\qquad\text{and}\qquad
\mathbb E\beta_j^*=\beta_j+\delta\quad\text{for every taxon }j.$$

The shift $\delta$ does not depend on the taxon.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (6) and (7). -/
theorem existsUnique_commonShift [Nonempty τ] {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X))
    (θ : ι → ℝ) (β : τ → κ → ℝ) {ϵ : Ω → ι → τ → ℝ}
    (hint : ∀ i j, Integrable (fun ω => ϵ ω i j) μ) (hmean : ∀ i j, ∫ ω, ϵ ω i j ∂μ = 0)
    {θs : Ω → ι → ℝ} {βs : Ω → τ → κ → ℝ} (hθs : ∀ i, Integrable (fun ω => θs ω i) μ)
    (hfix : ∀ᵐ ω ∂μ, IsAlternatingFixedPoint X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j)
      (θs ω) (βs ω)) :
    ∃! δ : κ → ℝ, (fun i => ∫ ω, θs ω i ∂μ) = θ - X *ᵥ δ ∧
      ∀ j k, ∫ ω, βs ω j k ∂μ = β j k + δ k := by
  obtain ⟨h1, h2⟩ := integral_of_isAlternatingFixedPoint hX θ β hint hmean hθs hfix
  refine ⟨_, ⟨h1, h2⟩, fun δ' hδ' => ?_⟩
  have hX' : X *ᵥ δ' = X *ᵥ (olsMatrix X *ᵥ (θ - fun i => ∫ ω, θs ω i ∂μ)) := by
    have h := hδ'.1.symm.trans h1
    exact sub_right_injective h
  have h := congrArg (olsMatrix X *ᵥ ·) hX'
  rwa [mulVec_mulVec, mulVec_mulVec, olsMatrix_mul_self hX, one_mulVec, one_mulVec] at h

private theorem prelimBeta_model {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X))
    (θ : ι → ℝ) (β : τ → κ → ℝ) (ϵ : ι → τ → ℝ) (j : τ) :
    prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ i j) j =
      β j + olsMatrix X *ᵥ (θ + fun i => ϵ i j) := by
  rw [prelimBeta_eq_olsEstimator hX, ← olsEstimator_add hX]
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

private theorem integrable_prelimBeta {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X)) (θ : ι → ℝ)
    (β : τ → κ → ℝ) {ϵ : Ω → ι → τ → ℝ} (hint : ∀ i j, Integrable (fun ω => ϵ ω i j) μ)
    (j : τ) (k : κ) :
    Integrable (fun ω => prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j k) μ := by
  classical
  simp only [prelimBeta_model hX, Pi.add_apply]
  exact (integrable_const _).add
    (integrable_mulVec_apply _ (fun l => (integrable_const (θ l)).add (hint l j)) k)

/-- **Means of the preliminary estimators.** Let $\mu$ be a probability measure, let $X$ be a
design matrix with $X^{\mathsf T}X$ invertible, suppose there is at least one taxon, and let the
centered log counts follow
$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ with integrable errors of mean zero. With
$\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ (`commonShift`), the preliminary estimators
$\theta^*=(I-P)\bar y$ and $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$, where
$P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$, satisfy

$$\mathbb E\theta^*=\theta-X\delta\qquad\text{and}\qquad
\mathbb E\beta_j^*=\beta_j+\delta\quad\text{for every taxon }j.$$

In particular a taxon with $\beta_{jk}=0$ has $\mathbb E\beta_{jk}^*=\delta_k$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (4), (6) and (7). -/
theorem integral_prelim [Nonempty τ] {X : Matrix ι κ ℝ} (hX : IsUnit (Xᵀ * X)) (θ : ι → ℝ)
    (β : τ → κ → ℝ) {ϵ : Ω → ι → τ → ℝ} (hint : ∀ i j, Integrable (fun ω => ϵ ω i j) μ)
    (hmean : ∀ i j, ∫ ω, ϵ ω i j ∂μ = 0) :
    (fun i => ∫ ω, prelimTheta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) i ∂μ) =
        θ - X *ᵥ commonShift X θ ∧
      ∀ j k, ∫ ω, prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j k ∂μ =
        β j k + commonShift X θ k := by
  have hy : ∀ j l, Integrable (fun ω => θ l + (X *ᵥ β j) l + ϵ ω l j) μ := fun j l =>
    (integrable_const _).add (hint l j)
  have hEy : ∀ j l, ∫ ω, (θ l + (X *ᵥ β j) l + ϵ ω l j) ∂μ = θ l + (X *ᵥ β j) l := by
    intro j l
    rw [integral_add (integrable_const _) (hint l j), integral_const, probReal_univ, one_smul,
      hmean, add_zero]
  refine ⟨?_, fun j k => ?_⟩
  · funext i
    have hbar : ∀ l, Integrable (fun ω => 𝔼 j, (θ l + (X *ᵥ β j) l + ϵ ω l j)) μ := fun l =>
      integrable_expect fun j => hy j l
    simp only [prelimTheta]
    rw [integral_mulVec_apply _ hbar]
    have hE : (fun l => ∫ ω, 𝔼 j, (θ l + (X *ᵥ β j) l + ϵ ω l j) ∂μ) =
        θ + X *ᵥ (fun k => 𝔼 j, β j k) := by
      funext l
      rw [integral_expect fun j => hy j l]
      simp only [hEy, expect_add_distrib, Fintype.expect_const, Pi.add_apply,
        expect_mulVec_apply X β l]
    rw [hE, mulVec_add, mulVec_mulVec, residualMatrix_mul hX, zero_mulVec, add_zero, commonShift,
      mulVec_mulVec, residualMatrix, sub_mulVec, one_mulVec]
  · have hj : ∀ ω, prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j =
        β j + olsMatrix X *ᵥ (θ + fun i => ϵ ω i j) := fun ω =>
      prelimBeta_model hX θ β (ϵ ω) j
    have hl : ∀ l, Integrable (fun ω => (θ + fun i => ϵ ω i j) l) μ := fun l =>
      (integrable_const (θ l)).add (hint l j)
    simp only [hj, Pi.add_apply]
    rw [integral_add (integrable_const _) (integrable_mulVec_apply _ hl k), integral_const,
      probReal_univ, one_smul, integral_mulVec_apply _ hl, commonShift]
    congr 3
    funext l
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hint l j), integral_const, probReal_univ, one_smul,
      hmean, add_zero]

/-- **Taxon classes for one covariate.** For coefficients $\beta$ and a covariate $k$, taxon $j$ is
in class $0$ (not differentially abundant) when $\beta_{jk}=0$, in class $1$ (decreasing) when
$\beta_{jk}<0$, and in class $2$ (increasing) when $\beta_{jk}>0$; these are the sets
$C_0,C_1,C_2$ of the source.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, the paragraph before
equation (13). -/
noncomputable def taxonClass (β : τ → κ → ℝ) (k : κ) (j : τ) : Fin 3 :=
  if β j k = 0 then 0 else if β j k < 0 then 1 else 2

/-- **The classes are centered at the common shift.** Let $\mu$ be a probability measure, let
$X$ be a design matrix with $X^{\mathsf T}X$ invertible, suppose there is at least one taxon,
and let the centered log counts follow $y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$
with integrable errors of mean zero. Let $\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ and
let $\beta_j^*$ be the preliminary coefficient estimators. For every taxon $j$ and covariate $k$,
the mean $\mathbb E\beta_{jk}^*$ equals $\delta_k$ exactly for a taxon of class $0$
($\beta_{jk}=0$), is less than $\delta_k$ exactly for class $1$ ($\beta_{jk}<0$), and is greater
than $\delta_k$ exactly for class $2$ ($\beta_{jk}>0$).

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (7) and (13). -/
theorem taxonClass_iff_integral_prelimBeta [Nonempty τ] {X : Matrix ι κ ℝ}
    (hX : IsUnit (Xᵀ * X)) (θ : ι → ℝ) (β : τ → κ → ℝ) {ϵ : Ω → ι → τ → ℝ}
    (hint : ∀ i j, Integrable (fun ω => ϵ ω i j) μ) (hmean : ∀ i j, ∫ ω, ϵ ω i j ∂μ = 0)
    (j : τ) (k : κ) :
    (taxonClass β k j = 0 ↔
        ∫ ω, prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j k ∂μ =
          commonShift X θ k) ∧
      (taxonClass β k j = 1 ↔
        ∫ ω, prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j k ∂μ <
          commonShift X θ k) ∧
      (taxonClass β k j = 2 ↔
        commonShift X θ k <
          ∫ ω, prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j k ∂μ) := by
  rw [(integral_prelim hX θ β hint hmean).2 j k, taxonClass]
  split_ifs with h0 h1
  · exact ⟨iff_of_true rfl (by rw [h0, zero_add]), iff_of_false (by decide) (fun h' => by linarith),
      iff_of_false (by decide) (fun h' => by linarith)⟩
  · exact ⟨iff_of_false (by decide) (fun h' => h0 (by linarith)), iff_of_true rfl (by linarith),
      iff_of_false (by decide) (fun h' => by linarith)⟩
  · have h2 : 0 < β j k := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h0)
    exact ⟨iff_of_false (by decide) (fun h' => h0 (by linarith)),
      iff_of_false (by decide) (fun h' => by linarith), iff_of_true rfl (by linarith)⟩

/-- **Bias-corrected contrast.** For a contrast matrix $A$, coefficient estimates $\beta_j^*$ of a
taxon and an estimate $\hat\delta$ of the common shift, the bias-corrected contrast is
$A(\beta_j^*-\hat\delta)$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (16) and the test statistic
after Algorithm 2. -/
noncomputable def correctedContrast {q : Type*} (A : Matrix q κ ℝ) (βj δhat : κ → ℝ) : q → ℝ :=
  A *ᵥ (βj - δhat)

/-- **Correcting by the common shift removes the bias.** Let $\mu$ be a probability measure,
let $X$ be a design matrix with $X^{\mathsf T}X$ invertible, and let the centered log counts
follow $y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ with integrable errors of mean
zero. Let $\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ and let $\beta_j^*$ be the
preliminary coefficient estimator of taxon $j$. For every contrast matrix $A$ and taxon $j$,

$$\mathbb E\bigl[A(\beta_j^*-\delta)\bigr]=A\beta_j,\qquad\text{while}\qquad
\mathbb E\bigl[A\beta_j^*\bigr]=A\beta_j+A\delta.$$

So under a null hypothesis $A\beta_j=A\beta_j^0$ the uncorrected contrast has mean
$A\beta_j^0+A\delta$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, the paragraph after equation (7)
and equation (16). -/
theorem integral_correctedContrast {q : Type*} {X : Matrix ι κ ℝ}
    (hX : IsUnit (Xᵀ * X)) (θ : ι → ℝ) (β : τ → κ → ℝ) {ϵ : Ω → ι → τ → ℝ}
    (hint : ∀ i j, Integrable (fun ω => ϵ ω i j) μ) (hmean : ∀ i j, ∫ ω, ϵ ω i j ∂μ = 0)
    (A : Matrix q κ ℝ) (j : τ) (a : q) :
    ∫ ω, correctedContrast A (prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j)
        (commonShift X θ) a ∂μ = (A *ᵥ β j) a ∧
      ∫ ω, (A *ᵥ prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j) a ∂μ =
        (A *ᵥ β j) a + (A *ᵥ commonShift X θ) a := by
  have : Nonempty τ := ⟨j⟩
  have hb := integrable_prelimBeta hX θ β hint j
  have hE : ∀ k, ∫ ω, prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j k ∂μ =
      β j k + commonShift X θ k := (integral_prelim hX θ β hint hmean).2 j
  have hbs : ∀ k, Integrable (fun ω =>
      (prelimBeta X (fun i j => θ i + (X *ᵥ β j) i + ϵ ω i j) j - commonShift X θ) k) μ :=
    fun k => (hb k).sub (integrable_const _)
  refine ⟨?_, ?_⟩
  · simp only [correctedContrast]
    rw [integral_mulVec_apply A hbs a]
    congr 2
    funext k
    simp only [Pi.sub_apply]
    rw [integral_sub (hb k) (integrable_const _), integral_const, probReal_univ, one_smul, hE]
    ring
  · rw [integral_mulVec_apply A hb a, ← Pi.add_apply (A *ᵥ β j), ← mulVec_add]
    congr 2
    funext k
    rw [hE, Pi.add_apply]

end Expectation

/-! ### The sandwich variance estimator -/

/-- **Sandwich matrix.** For a design matrix $X$ with rows $x_i$ and sample weights $w_i$,

$$(X^{\mathsf T}X)^{-1}\Bigl(\sum_i w_i\,x_ix_i^{\mathsf T}\Bigr)(X^{\mathsf T}X)^{-1}.$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse `⁻¹` (`Matrix.inv`) is the zero
matrix, so the Lean value of the sandwich matrix is $0$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (9) and (10). -/
noncomputable def sandwich (X : Matrix ι κ ℝ) (w : ι → ℝ) : Matrix κ κ ℝ :=
  (Xᵀ * X)⁻¹ * (∑ i, w i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹

omit [Fintype κ] [DecidableEq κ] in
private theorem sum_smul_vecMulVec (X : Matrix ι κ ℝ) (w : ι → ℝ) :
    ∑ i, w i • vecMulVec (X i) (X i) = Xᵀ * diagonal w * X := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_diagonal,
    transpose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The sandwich as a product with the least-squares matrix.** With
$B=(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $W$ the diagonal matrix of the weights $w_i$, the
sandwich matrix is $BWB^{\mathsf T}$. The identity holds for every design matrix $X$, with
Mathlib's matrix inverse, which is the zero matrix when $X^{\mathsf T}X$ is singular. -/
theorem sandwich_eq (X : Matrix ι κ ℝ) (w : ι → ℝ) :
    sandwich X w = olsMatrix X * diagonal w * (olsMatrix X)ᵀ := by
  rw [sandwich, sum_smul_vecMulVec, olsMatrix_eq, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem sandwich_transpose (X : Matrix ι κ ℝ) (w : ι → ℝ) : (sandwich X w)ᵀ = sandwich X w := by
  classical
  rw [sandwich_eq, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- **The sandwich matrix is positive semidefinite** when every weight $w_i$ is nonnegative:
it is symmetric and $v^{\mathsf T}\bigl((X^{\mathsf T}X)^{-1}(\sum_iw_ix_ix_i^{\mathsf T})
(X^{\mathsf T}X)^{-1}\bigr)v\ge0$ for every vector $v$. No rank condition on $X$ is needed: when
$X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix and the Lean value of
the sandwich matrix is $0$. -/
theorem sandwich_posSemidef (X : Matrix ι κ ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (sandwich X w).PosSemidef := by
  classical
  rw [sandwich_eq]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_diagonal_iff.mpr hw).mul_mul_conjTranspose_same (olsMatrix X)

/-- **Diagonal entries of the sandwich matrix.** Entry $(k,k)$ of the sandwich matrix is
$\sum_iw_iB_{ki}^2$, where $B=(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ is computed with Mathlib's
matrix inverse, the zero matrix when $X^{\mathsf T}X$ is singular. -/
theorem sandwich_apply_self (X : Matrix ι κ ℝ) (w : ι → ℝ) (k : κ) :
    sandwich X w k k = ∑ i, w i * olsMatrix X k i ^ 2 := by
  rw [sandwich_eq, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Residuals of a fit.** For a design matrix $X$, centered log counts $y$, a sample-specific
bias $\theta$ and coefficients $\beta_j$, the residual of sample $i$ and taxon $j$ is
$r_{ij}=y_{ij}-\theta_i-\beta_j^{\mathsf T}x_i$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (10). -/
noncomputable def fitResidual (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ) (β : τ → κ → ℝ) :
    ι → τ → ℝ :=
  fun i j => y i j - θ i - X i ⬝ᵥ β j

/-- **Sandwich variance estimator.** For a design matrix $X$, centered log counts $y$, a
sample-specific bias $\theta^*$ and coefficients $\beta^*$, the estimator for taxon $j$ is

$$\hat\Sigma_j=(X^{\mathsf T}X)^{-1}
\Bigl(\sum_{i}\bigl(y_{ij}-\theta_i^*-\beta_j^{*\mathsf T}x_i\bigr)^2x_ix_i^{\mathsf T}\Bigr)
(X^{\mathsf T}X)^{-1}.$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so the Lean
value of $\hat\Sigma_j$ is $0$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (10). -/
noncomputable def sandwichEstimator (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ)
    (β : τ → κ → ℝ) (j : τ) : Matrix κ κ ℝ :=
  sandwich X fun i => fitResidual X y θ β i j ^ 2

omit [DecidableEq ι] [Fintype τ] in
/-- **The sandwich variance estimator is symmetric and positive semidefinite.** For every design
matrix $X$, centered log counts $y$, bias $\theta^*$, coefficients $\beta^*$ and taxon $j$,
$\hat\Sigma_j^{\mathsf T}=\hat\Sigma_j$ and $v^{\mathsf T}\hat\Sigma_jv\ge0$ for every vector
$v$. No rank condition on $X$ is needed: when $X^{\mathsf T}X$ is singular, Mathlib's matrix
inverse is the zero matrix and the Lean value of $\hat\Sigma_j$ is $0$. -/
theorem sandwichEstimator_posSemidef (X : Matrix ι κ ℝ) (y : ι → τ → ℝ) (θ : ι → ℝ)
    (β : τ → κ → ℝ) (j : τ) : (sandwichEstimator X y θ β j).PosSemidef :=
  sandwich_posSemidef X fun _ => sq_nonneg _

/-- **Residuals at a fixed point.** Suppose there is at least one taxon. At every fixed point
$(\theta^*,\beta^*)$ of the alternating algorithm, the residuals of taxon $j$ are

$$y_{ij}-\theta_i^*-\beta_j^{*\mathsf T}x_i=\bigl((I-P)(y_j-\bar y)\bigr)_i,$$

where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_{j'}y_{ij'}$ is the mean over
taxa. -/
theorem fitResidual_of_isAlternatingFixedPoint [Nonempty τ] {X : Matrix ι κ ℝ} {y : ι → τ → ℝ}
    {θ : ι → ℝ} {β : τ → κ → ℝ} (h : IsAlternatingFixedPoint X y θ β) (i : ι) (j : τ) :
    fitResidual X y θ β i j = (residualMatrix X *ᵥ fun i' => y i' j - 𝔼 j', y i' j') i := by
  rw [isAlternatingFixedPoint_iff] at h
  change y i j - θ i - (X *ᵥ β j) i = _
  rw [h.2, mulVec_betaStep, sub_mulVec, one_mulVec,
    show (fun i' => y i' j - θ i') = (fun i' => y i' j) - θ from rfl,
    show (fun i' => y i' j - 𝔼 j', y i' j') = (fun i' => y i' j) - fun i' => 𝔼 j', y i' j'
      from rfl, mulVec_sub, mulVec_sub, h.1]
  simp only [Pi.sub_apply]
  ring

/-! ### The Gaussian mixture for the common shift -/

/-- **Means of the three mixture components.** For a covariate $k$ with common shift $\delta_k$,
the components for taxa that are not differentially abundant, decreasing and increasing have
means $\delta_k$, $\delta_k+l_1$ and $\delta_k+l_2$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (13). -/
noncomputable def mixtureMean (δk l₁ l₂ : ℝ) : Fin 3 → ℝ :=
  ![δk, δk + l₁, δk + l₂]

/-- **Three-component Gaussian mixture density.** For weights $\pi_0,\pi_1,\pi_2$, component
means $\delta_k,\delta_k+l_1,\delta_k+l_2$ and variances $\nu_0,\nu_1,\nu_2$,

$$f(x)=\sum_{r=0}^{2}\pi_r\,\varphi(x;m_r,\nu_r),$$

where $\varphi(x;m,\nu)$ is the normal density with mean $m$ and variance $\nu$ (for $\nu=0$
Mathlib's convention gives the zero function). In the source it is the working model for the
coefficients $\beta_{jk}^*$, $j=1,\dots,d$, of one covariate, which are treated as independent
across taxa.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (13). -/
noncomputable def mixtureDensity (π : Fin 3 → ℝ) (δk l₁ l₂ : ℝ) (ν : Fin 3 → ℝ≥0) (x : ℝ) : ℝ :=
  ∑ r, π r * gaussianPDFReal (mixtureMean δk l₁ l₂ r) (ν r) x

/-- **Admissible mixture parameters.** The weights $\pi_r$ are nonnegative and sum to $1$, the
decreasing component is shifted by $l_1<0$ and the increasing one by $l_2>0$, every variance is
nonzero, and the variance of the null component is at most those of the other two,
$\nu_0\le\nu_1$ and $\nu_0\le\nu_2$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (13) and the paragraph
after it. -/
structure IsMixtureParameter (π : Fin 3 → ℝ) (l₁ l₂ : ℝ) (ν : Fin 3 → ℝ≥0) : Prop where
  weight_nonneg : ∀ r, 0 ≤ π r
  sum_weight : ∑ r, π r = 1
  decrease_neg : l₁ < 0
  increase_pos : 0 < l₂
  variance_ne_zero : ∀ r, ν r ≠ 0
  null_le_decrease : ν 0 ≤ ν 1
  null_le_increase : ν 0 ≤ ν 2

/-- **Posterior class probabilities (E step).** For mixture weights $\pi_r$, means
$m_r=\delta_k+l_r$ ($l_0=0$) and variances $\nu_r$, the conditional probability that a value $x$
comes from component $r$ is

$$P_r(x)=\frac{\pi_r\,\varphi(x;m_r,\nu_r)}{\sum_{r'}\pi_{r'}\,\varphi(x;m_{r'},\nu_{r'})}.$$

Where the denominator is $0$, Lean's division gives $P_r(x)=0$.

Source: Lin and Peddada, *Nature Methods* 21 (2024), Methods, the E step after equation (14). -/
noncomputable def posteriorClass (π : Fin 3 → ℝ) (δk l₁ l₂ : ℝ) (ν : Fin 3 → ℝ≥0) (x : ℝ)
    (r : Fin 3) : ℝ :=
  π r * gaussianPDFReal (mixtureMean δk l₁ l₂ r) (ν r) x / mixtureDensity π δk l₁ l₂ ν x

/-- **The mixture density integrates to one.** Suppose the weights $\pi_r$ are
nonnegative and sum to $1$, $l_1<0<l_2$, every variance $\nu_r$ is nonzero, and $\nu_0\le\nu_1$,
$\nu_0\le\nu_2$ (`IsMixtureParameter`). Then for every common shift $\delta_k$ the
three-component density integrates to $1$ over the real line. -/
theorem integral_mixtureDensity {π : Fin 3 → ℝ} {l₁ l₂ : ℝ} {ν : Fin 3 → ℝ≥0}
    (h : IsMixtureParameter π l₁ l₂ ν) (δk : ℝ) : ∫ x, mixtureDensity π δk l₁ l₂ ν x = 1 := by
  simp only [mixtureDensity]
  rw [integral_finsetSum _ fun r _ => (integrable_gaussianPDFReal _ _).const_mul _]
  rw [Finset.sum_congr rfl fun r _ => by
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (h.variance_ne_zero r), mul_one]]
  exact h.sum_weight

/-- **The mixture density is positive.** Suppose the weights $\pi_r$ are
nonnegative and sum to $1$, $l_1<0<l_2$, every variance $\nu_r$ is nonzero, and $\nu_0\le\nu_1$,
$\nu_0\le\nu_2$ (`IsMixtureParameter`). Then for every common shift $\delta_k$ the
three-component density is positive at every point. -/
theorem mixtureDensity_pos {π : Fin 3 → ℝ} {l₁ l₂ : ℝ} {ν : Fin 3 → ℝ≥0}
    (h : IsMixtureParameter π l₁ l₂ ν) (δk x : ℝ) : 0 < mixtureDensity π δk l₁ l₂ ν x := by
  obtain ⟨r, hr⟩ : ∃ r, 0 < π r := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have : ∑ r, π r ≤ 0 := Finset.sum_nonpos fun r _ => hne r
    linarith [h.sum_weight]
  exact Finset.sum_pos' (fun r _ => mul_nonneg (h.weight_nonneg r) (gaussianPDFReal_nonneg _ _ _))
    ⟨r, Finset.mem_univ _, mul_pos hr (gaussianPDFReal_pos _ _ _ (h.variance_ne_zero r))⟩

/-- **The posterior class probabilities form a distribution.** Suppose the weights $\pi_r$ are
nonnegative and sum to $1$, $l_1<0<l_2$, every variance $\nu_r$ is nonzero, and $\nu_0\le\nu_1$,
$\nu_0\le\nu_2$ (`IsMixtureParameter`). Then for every common shift $\delta_k$ and every
value $x$, each $P_r(x)$ is nonnegative and $P_0(x)+P_1(x)+P_2(x)=1$. -/
theorem posteriorClass_nonneg_and_sum {π : Fin 3 → ℝ} {l₁ l₂ : ℝ} {ν : Fin 3 → ℝ≥0}
    (h : IsMixtureParameter π l₁ l₂ ν) (δk x : ℝ) :
    (∀ r, 0 ≤ posteriorClass π δk l₁ l₂ ν x r) ∧ ∑ r, posteriorClass π δk l₁ l₂ ν x r = 1 := by
  refine ⟨fun r => div_nonneg (mul_nonneg (h.weight_nonneg r) (gaussianPDFReal_nonneg _ _ _))
    (mixtureDensity_pos h δk x).le, ?_⟩
  simp only [posteriorClass]
  rw [← Finset.sum_div]
  exact div_self (mixtureDensity_pos h δk x).ne'

end Domains.Biology.Omics.PreliminaryLogLinearBias
