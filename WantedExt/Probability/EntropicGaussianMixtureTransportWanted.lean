/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Entropic Gaussian-mixture optimal transport

Regularization acts on the finite matrix of component masses. In contrast, the competitors in
mixture-restricted quadratic transport are *measures*: arbitrary finite mixtures of joint
Gaussian laws with the prescribed marginals. Joint Gaussian laws can be singular. In particular,
the coupling induced by an affine transport map is supported on its graph.

## References

* T. Yachimura et al., BMC Bioinformatics **25** (2024), 388,
  [Theory of EGOT, equations (1)–(8), Propositions 1–2 and Theorem 3](https://doi.org/10.1186/s12859-024-05988-z).
* J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian mixture
  models*, SIAM J. Imaging Sci. **13** (2020), 936–970.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology NNReal ENNReal

namespace EntropicGaussianMixtureTransportWanted

/-- A labelled finite Gaussian mixture in Euclidean space. Each component has positive mass
and a real symmetric positive-definite covariance matrix. Labels need not be identifiable. -/
structure GaussianMixture (n k : ℕ) where
  /-- Component probabilities. -/
  weight : Fin k → ℝ
  /-- All component labels have positive mass. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The weights sum to one. -/
  weight_sum : ∑ i, weight i = 1
  /-- Component means. -/
  mean : Fin k → EuclideanSpace ℝ (Fin n)
  /-- Component covariance matrices. -/
  cov : Fin k → Matrix (Fin n) (Fin n) ℝ
  /-- Positive definiteness includes symmetry over the reals. -/
  cov_posDef : ∀ i, (cov i).PosDef

/-- The probability law obtained by forgetting the label. -/
noncomputable def GaussianMixture.law {n k : ℕ} (P : GaussianMixture n k) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ∑ i, ENNReal.ofReal (P.weight i) • multivariateGaussian (P.mean i) (P.cov i)

instance GaussianMixture.isProbabilityMeasure_law {n k : ℕ} (P : GaussianMixture n k) :
    IsProbabilityMeasure P.law where
  measure_univ := by
    simp only [GaussianMixture.law, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (P.weight_pos i).le), P.weight_sum]
    simp

/-- All joint measures with the two given marginals, without a Gaussian or graph restriction. -/
def couplings {E : Type*} [MeasurableSpace E] (μ ν : Measure E) : Set (Measure (E × E)) :=
  {γ | γ.fst = μ ∧ γ.snd = ν}

/-- The real Bochner integral of squared displacement. It gives the transport cost when squared
displacement is integrable; otherwise Mathlib's integral is zero, not an infinite cost.
Every coupling considered below has integrable squared displacement: its Euclidean marginals
have finite second moments and `‖x - y‖² ≤ 2 * (‖x‖² + ‖y‖²)`. -/
noncomputable def quadraticCost {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (γ : Measure (E × E)) : ℝ := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ

/-- Closed formula for the squared Gaussian transport cost (squared Bures term plus location). -/
noncomputable def gaussianCost {n : ℕ} (m m' : EuclideanSpace ℝ (Fin n))
    (S R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖m - m'‖ ^ 2 + (S + R - (2 : ℝ) • CFC.sqrt (CFC.sqrt S * R * CFC.sqrt S)).trace

/-- The affine optimal map for positive-definite covariances `S`, `R`. -/
noncomputable def gaussianMap {n : ℕ} (m m' : EuclideanSpace ℝ (Fin n))
    (S R : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  m' + Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * R * CFC.sqrt S) * (CFC.sqrt S)⁻¹) (x - m)

/-- Push a source law onto the graph of a measurable map, retaining its first coordinate. -/
noncomputable def graphLaw {E : Type*} [MeasurableSpace E] (μ : Measure E) (T : E → E) :
    Measure (E × E) := μ.map (fun x ↦ (x, T x))

/-- The affine graph couples the Gaussian marginals and attains the closed cost formula;
no joint measure of these marginals has smaller quadratic cost. -/
theorem_wanted gaussian_graph_optimal {d : ℕ} (m m' : EuclideanSpace ℝ (Fin (d + 1)))
    (S R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hS : S.PosDef) (hR : R.PosDef) :
    let μ := multivariateGaussian m S
    let ν := multivariateGaussian m' R
    let γ := graphLaw μ (gaussianMap m m' S R)
    γ ∈ couplings μ ν ∧ quadraticCost γ = gaussianCost m m' S R ∧
      IsLeast (quadraticCost '' couplings μ ν) (gaussianCost m m' S R)

/-- The transportation polytope: entrywise nonnegative mass with both prescribed marginals. -/
def transportPolytope {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) :
    Set (Matrix (Fin k) (Fin l) ℝ) :=
  {w | (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j)}

/-- Discrete entropy in the convention `-∑ w (log w - 1)`, including the mass term. -/
noncomputable def planEntropy {k l : ℕ} (w : Matrix (Fin k) (Fin l) ℝ) : ℝ :=
  -(∑ i, ∑ j, w i j * (Real.log (w i j) - 1))

/-- The matrix of squared Gaussian transport costs between the labelled components. -/
noncomputable def pairCosts {n k l : ℕ} (P : GaussianMixture n k) (Q : GaussianMixture n l) :
    Matrix (Fin k) (Fin l) ℝ := fun i j ↦ gaussianCost (P.mean i) (Q.mean j) (P.cov i) (Q.cov j)

/-- The regularized objective; at parameter zero it is just the linear cost. -/
noncomputable def objective {k l : ℕ} (C : Matrix (Fin k) (Fin l) ℝ) (ε : ℝ)
    (w : Matrix (Fin k) (Fin l) ℝ) : ℝ := (∑ i, ∑ j, w i j * C i j) - ε * planEntropy w

/-- The infimum of the regularized objective over the whole transportation polytope. -/
noncomputable def discreteValue {n k l : ℕ} (P : GaussianMixture n k) (Q : GaussianMixture n l)
    (ε : ℝ) : ℝ := sInf (objective (pairCosts P Q) ε '' transportPolytope P.weight Q.weight)

/-- Lift a feasible mass matrix to the weighted sum of the componentwise affine graph laws. -/
noncomputable def liftPlan {n k l : ℕ} (P : GaussianMixture n k) (Q : GaussianMixture n l)
    (w : Matrix (Fin k) (Fin l) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ∑ i, ∑ j, ENNReal.ofReal (w i j) • graphLaw (multivariateGaussian (P.mean i) (P.cov i))
    (gaussianMap (P.mean i) (Q.mean j) (P.cov i) (Q.cov j))

/-- A finite mixture of Gaussian laws on the *joint space*. Neither the number of components nor
any component marginal, covariance rank, or dependence on a graph is prescribed. -/
def IsFiniteGaussianMixture {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (γ : Measure E) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℝ≥0) (η : Fin r → Measure E),
    ∑ i, a i = 1 ∧ (∀ i, IsGaussian (η i)) ∧ γ = ∑ i, (a i : ℝ≥0∞) • η i

/-- The measure-level admissible class is the intersection of the marginal constraints and all
finite joint Gaussian mixtures, not just the measures obtained from `liftPlan`. -/
def mixtureCouplings {n k l : ℕ} (P : GaussianMixture n k) (Q : GaussianMixture n l) :
    Set (Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {γ ∈ couplings P.law Q.law | IsFiniteGaussianMixture γ}

/-- Squared mixture-restricted Wasserstein value: the infimum of the actual quadratic integral
over the measure-level class. -/
noncomputable def mixtureWassersteinSq {n k l : ℕ} (P : GaussianMixture n k)
    (Q : GaussianMixture n l) : ℝ := sInf (quadraticCost '' mixtureCouplings P Q)

/-- Entropic Gaussian-mixture transport and its zero-regularization limit. For every positive
regularization the unique minimum has positive Gibbs scaling. It selects the unique entropy
maximizer on the unregularized optimal face, with exponential entrywise ℓ¹ error. The lifted
limit plan attains the measure-level mixture infimum; the lifted regularized plans converge
against all bounded continuous tests. The two zero-parameter values agree, so the same bound
controls the error relative to either one. -/
theorem_wanted entropicGaussianMixtureTransport {d k l : ℕ} (P : GaussianMixture (d + 1) k)
    (Q : GaussianMixture (d + 1) l) :
    let C := pairCosts P Q
    let feasible := transportPolytope P.weight Q.weight
    let opt := fun ε : ℝ ↦ {w ∈ feasible | objective C ε w = discreteValue P Q ε}
    let Cmax := sSup (Set.range (fun ij : Fin k × Fin l ↦ C ij.1 ij.2))
    ∃ (w : ℝ → Matrix (Fin k) (Fin l) ℝ) (wStar : Matrix (Fin k) (Fin l) ℝ),
      (∀ ε > 0, opt ε = {w ε} ∧
        ∃ (u : Fin k → ℝ) (v : Fin l → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
          ∀ i j, w ε i j = u i * Real.exp (-C i j / ε) * v j) ∧
      wStar ∈ opt 0 ∧ (∀ z ∈ opt 0, planEntropy z ≤ planEntropy wStar) ∧
      (∀ z ∈ opt 0, planEntropy z = planEntropy wStar → z = wStar) ∧
      (∃ M > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
        (∑ i, ∑ j, |w ε i j - wStar i j|) ≤ Real.exp (-M / ε) ∧
        |discreteValue P Q ε - discreteValue P Q 0| ≤
          Cmax * Real.exp (-M / ε) + (1 + Real.log ((k : ℝ) * (l : ℝ))) * ε) ∧
      Tendsto w (𝓝[>] 0) (𝓝 wStar) ∧
      (∀ ε > 0, liftPlan P Q (w ε) ∈ mixtureCouplings P Q) ∧
      liftPlan P Q wStar ∈ mixtureCouplings P Q ∧
      quadraticCost (liftPlan P Q wStar) = mixtureWassersteinSq P Q ∧
      mixtureWassersteinSq P Q = discreteValue P Q 0 ∧
      (∀ f : BoundedContinuousFunction
          (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))) ℝ,
        Tendsto (fun ε ↦ ∫ z, f z ∂(liftPlan P Q (w ε))) (𝓝[>] 0)
          (𝓝 (∫ z, f z ∂(liftPlan P Q wStar)))) ∧
      Tendsto (discreteValue P Q) (𝓝[>] 0) (𝓝 (mixtureWassersteinSq P Q))

end EntropicGaussianMixtureTransportWanted
