/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # SCAD-penalized logistic regression for SNP–SNP interactions -/

@[expose] public section

namespace WantedExt.Biology.ScadLogisticWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Main effects and unordered pairs of distinct SNPs, represented in increasing order. -/
abbrev CoefficientIndex (m : ℕ) :=
  Fin m ⊕ {jk : Fin m × Fin m // jk.1 < jk.2}

/-- The interaction design matrix of the genotypes $X_{ij}$ of $n$ subjects at $m$ SNPs: row $i$ has
entry $X_{ij}$ in the main-effect column $j$ and entry $X_{ij} X_{ik}$ in the interaction column
$(j, k)$ with $j < k$; there is no intercept column. -/
def interactionDesign (n m : ℕ) (X : Fin n → Fin m → ℝ) :
    Matrix (Fin n) (CoefficientIndex m) ℝ :=
  fun i j => match j with
    | .inl k => X i k
    | .inr jk => X i jk.val.1 * X i jk.val.2

noncomputable def linearPredictor (n m : ℕ) (X : Fin n → Fin m → ℝ)
    (b : ℝ) (θ : CoefficientIndex m → ℝ) (i : Fin n) : ℝ :=
  b + ∑ j, θ j * interactionDesign n m X i j

noncomputable def diseaseProbability (n m : ℕ) (X : Fin n → Fin m → ℝ)
    (b : ℝ) (θ : CoefficientIndex m → ℝ) (i : Fin n) : unitInterval :=
  ⟨Real.sigmoid (linearPredictor n m X b θ i),
    Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

/-- The disease law: the product over subjects $i$ of the Bernoulli laws on $\{true, false\}$ that
give true probability $\pi_i = 1 / (1 + e^{-\eta_i})$, where $\eta_i = b + \sum_j \theta_j X_{ij} +
\sum_{j<k} \theta_{jk} X_{ij} X_{ik}$ is the linear predictor of subject $i$ for the intercept $b$
and the coefficients $\theta$. -/
noncomputable def diseaseLaw (n m : ℕ) (X : Fin n → Fin m → ℝ)
    (b : ℝ) (θ : CoefficientIndex m → ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun i => bernoulliMeasure true false (diseaseProbability n m X b θ i)

noncomputable def likelihood (n m : ℕ) (X : Fin n → Fin m → ℝ)
    (y : Fin n → Bool) (b : ℝ) (θ : CoefficientIndex m → ℝ) : ℝ :=
  ∏ i, if y i then (diseaseProbability n m X b θ i : ℝ)
    else 1 - (diseaseProbability n m X b θ i : ℝ)

noncomputable def deviance (n m : ℕ) (X : Fin n → Fin m → ℝ)
    (y : Fin n → Bool) (b : ℝ) (θ : CoefficientIndex m → ℝ) : ℝ :=
  2 * ∑ i, (Real.log (1 + Real.exp (linearPredictor n m X b θ i)) -
    (if y i then 1 else 0) * linearPredictor n m X b θ i)

/-- The penalized deviance $D(b, \theta) + \sum_c P(|\theta_c|)$ for a penalty function $P$, where
$c$ runs over the main-effect and interaction indices (the intercept $b$ is not penalized) and $D(b,
\theta) = 2 \sum_i (\log(1 + e^{\eta_i}) - y_i \eta_i)$ is the logistic deviance, with $y_i = 1$ for
true, $y_i = 0$ for false and $\eta_i$ the linear predictor of subject $i$. -/
noncomputable def penalizedDeviance (P : ℝ → ℝ) (n m : ℕ)
    (X : Fin n → Fin m → ℝ) (y : Fin n → Bool) (b : ℝ)
    (θ : CoefficientIndex m → ℝ) : ℝ :=
  deviance n m X y b θ + ∑ j, P |θ j|

/-- The SCAD slope: $s(t) = \lambda$ for $t \le \lambda$, and $s(t) = \max(a\lambda - t, 0) / (a -
1)$ for $t > \lambda$, for all real $\lambda$, $a$ and $t$, with real division ($x / 0 = 0$). -/
noncomputable def scadSlope (lam a t : ℝ) : ℝ :=
  lam * ((if t ≤ lam then 1 else 0) +
    max (a * lam - t) 0 / ((a - 1) * lam) * (if lam < t then 1 else 0))

/-- The SCAD penalty $p(t) = \int_0^t s(u)\,du$, the oriented integral of the SCAD slope $s$ from
$0$ to $t$, for every real $t$; in particular $p(0) = 0$. -/
noncomputable def scadPenalty (lam a t : ℝ) : ℝ :=
  ∫ s in 0..t, scadSlope lam a s

/-- The scalar SCAD criterion $Q_z(t) = (z - t)^2 / 2 + p(|t|)$, with $p$ the SCAD penalty. -/
noncomputable def thresholdObjective (lam a z t : ℝ) : ℝ :=
  (z - t) ^ 2 / 2 + scadPenalty lam a |t|

/-- SCAD-penalized logistic regression with all SNP main effects and pairwise interactions.
The Bernoulli law, log odds, candidate count, and likelihood identify the model. The lasso
comparison extracts the penalty from `Cslib.MachineLearning.LeastSquares.lasso`, retaining
logistic deviance as the loss. Estimates are minimizers of `penalizedDeviance`; no existence
of a logistic minimizer is assumed.

For the positive tuning parameter `lam` and shape parameter `a > 2`, the normalized SCAD
penalty agrees with lasso up to `lam`, has linearly decreasing derivative up to `a * lam`, and
is constant afterwards. The scalar criterion has a unique minimizer, which is exactly zero
for `|z| ≤ lam` and equals the unpenalized estimate `z` for `a * lam ≤ |z|`; lasso still shrinks
such a nonzero estimate. For logistic local minima, large fitted coefficients have zero
penalty derivative and satisfy the unpenalized coordinate score equation. A sufficiently
small coordinate score at zero makes zero a strict coordinate local minimum, and a fitted
coefficient in the lasso region with score magnitude below `lam` must be exactly zero.
These are deterministic shrinkage and selection properties, without a claim of finite-sample
statistical unbiasedness or equality to a global unpenalized logistic estimate.

Sources: Gou et al., "Stability SCAD: a powerful approach to detect interactions in
large-scale genomic study", BMC Bioinformatics 15:62 (2014), Methods, equations (1)–(2),
https://doi.org/10.1186/1471-2105-15-62; Fan and Li, "Variable selection via nonconcave
penalized likelihood and its oracle properties", JASA 96 (2001), 1348–1360, §2 and Theorem 2,
https://doi.org/10.1198/016214501753382273. The positive tuning parameter and normalization
are the standard SCAD convention; conditional independence is encoded by the product
likelihood. The scalar thresholding criterion is the source's one-dimensional illustration
of the shrinkage and sparsity properties. -/
theorem_wanted scad_logistic_model (n m : ℕ) (X : Fin n → Fin m → ℝ)
    (y : Fin n → Bool) (lam a : ℝ) (hlam : 0 < lam) (ha : 2 < a) :
    Fintype.card (CoefficientIndex m) = m + m * (m - 1) / 2 ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ) (i : Fin n),
      Real.log ((diseaseProbability n m X b θ i : ℝ) /
        (1 - (diseaseProbability n m X b θ i : ℝ))) =
      b + (∑ j : Fin m, θ (.inl j) * X i j) +
        ∑ jk : {jk : Fin m × Fin m // jk.1 < jk.2},
          θ (.inr jk) * X i jk.val.1 * X i jk.val.2) ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ) (i : Fin n),
      Measure.map (fun outcomes : Fin n → Bool => outcomes i) (diseaseLaw n m X b θ) =
        bernoulliMeasure true false (diseaseProbability n m X b θ i)) ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ),
      (diseaseLaw n m X b θ).real {y} = likelihood n m X y b θ ∧
      deviance n m X y b θ = -2 * Real.log (likelihood n m X y b θ)) ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ),
      penalizedDeviance (fun t => lam * t) n m X y b θ =
        -2 * Real.log (likelihood n m X y b θ) +
          Cslib.MachineLearning.LeastSquares.lasso (interactionDesign n m X)
            (fun i => if y i then 1 else 0) lam θ -
          Cslib.MachineLearning.LeastSquares.rss (interactionDesign n m X)
            (fun i => if y i then 1 else 0) θ) ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ),
      penalizedDeviance (scadPenalty lam a) n m X y b θ =
        -2 * Real.log (likelihood n m X y b θ) + ∑ j, scadPenalty lam a |θ j| ∧
      (IsMinOn (penalizedDeviance (scadPenalty lam a) n m X y b) Set.univ θ ↔
        ∀ θ' : CoefficientIndex m → ℝ,
          -2 * Real.log (likelihood n m X y b θ) + ∑ j, scadPenalty lam a |θ j| ≤
            -2 * Real.log (likelihood n m X y b θ') + ∑ j, scadPenalty lam a |θ' j|)) ∧
    scadPenalty lam a 0 = 0 ∧
    (¬ DifferentiableAt ℝ (fun t => scadPenalty lam a |t|) 0) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt (scadPenalty lam a) (scadSlope lam a t) t) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ lam →
      scadPenalty lam a t = lam * t ∧ scadSlope lam a t = lam) ∧
    (∀ t : ℝ, lam < t → t ≤ a * lam →
      scadSlope lam a t = (a * lam - t) / (a - 1)) ∧
    (∀ t : ℝ, a * lam ≤ t →
      scadSlope lam a t = 0 ∧ scadPenalty lam a t = (a + 1) * lam ^ 2 / 2) ∧
    (∀ z : ℝ, ∃! t : ℝ, IsMinOn (thresholdObjective lam a z) Set.univ t) ∧
    (∀ z t : ℝ, IsMinOn (thresholdObjective lam a z) Set.univ t →
      (|z| ≤ lam → t = 0) ∧
      (a * lam ≤ |z| → t = z ∧
        Cslib.MachineLearning.LeastSquares.softThreshold lam z ≠ z)) ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ),
      IsLocalMin (penalizedDeviance (scadPenalty lam a) n m X y b) θ →
      ∀ j : CoefficientIndex m,
        (a * lam < |θ j| →
          HasDerivAt (fun t => scadPenalty lam a |t|) 0 (θ j) ∧
          deriv (fun t => deviance n m X y b (Function.update θ j t)) (θ j) = 0) ∧
        (|θ j| < lam →
          |deriv (fun t => deviance n m X y b (Function.update θ j t)) (θ j)| < lam →
          θ j = 0)) ∧
    (∀ (b : ℝ) (θ : CoefficientIndex m → ℝ) (j : CoefficientIndex m),
      |deriv (fun t => deviance n m X y b (Function.update θ j t)) 0| < lam →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < |t| → |t| < ε →
        penalizedDeviance (scadPenalty lam a) n m X y b (Function.update θ j 0) <
          penalizedDeviance (scadPenalty lam a) n m X y b (Function.update θ j t))

end WantedExt.Biology.ScadLogisticWanted
