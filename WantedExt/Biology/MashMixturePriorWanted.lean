/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution

/-! # The mash mixture prior and its marginal likelihood -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Biology.MashMixturePriorWanted

open MeasureTheory ProbabilityTheory MetaMathlibExt

/-- The multivariate adaptive shrinkage (mash) model has observation law
`N(b_j, V_j)`, where `V_j = S_j C S_j` and `S_j` contains the positive standard errors.
For a positive definite correlation matrix `C`, positive semidefinite sharing covariances
`U_k`, a strictly decreasing positive finite scale grid, and nonnegative mixture weights
summing to one, its prior is the probability measure
`sum_(k,l) pi_(k,l) N(0, omega_l U_k)`. Prior components may be singular.

Independent Gaussian measurement error is represented by convolution with `N(0, V_j)`.
Integrating the observation density against the prior gives
`sum_(k,l) pi_(k,l) N(x; 0, omega_l U_k + V_j)`, and all these marginal covariances are
positive definite. Under independent rows, the joint density is the product of these
marginal densities. Any bijection from `Fin (K * L)` to the component pairs gives the
single-index likelihood formula. Its logarithm is concave on the weight simplex, so
its negative is convex. The marginal-density product requires no row independence;
with dependent rows it is interpreted as a composite likelihood.

The numbers of rows, conditions, sharing patterns, and scales are positive and finite,
as in the source's indexing. Covariance fitting, canonical matrices, covariance
standardization, grid construction, and estimation of `C` are construction context.

Source: S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods
for estimating and testing effects in genomic studies with multiple conditions",
Nature Genetics 51 (2019), 187–195, Online Methods, "Model and fitting", Equations (2)–(5),
and "Estimate pi by maximum likelihood", https://doi.org/10.1038/s41588-018-0268-8. -/
public theorem_wanted mash_mixture_prior_and_marginal_likelihood
    (J R K L : ℕ) (hJ : 0 < J) (hR : 0 < R) (hK : 0 < K) (hL : 0 < L)
    (s : Fin J → Fin R → ℝ) (hs : ∀ j r, 0 < s j r)
    (C : Matrix (Fin R) (Fin R) ℝ) (hC : C.PosDef) (hC_diag : ∀ r, C r r = 1)
    (U : Fin K → Matrix (Fin R) (Fin R) ℝ) (hU : ∀ k, (U k).PosSemidef)
    (ω : Fin L → ℝ) (hω_pos : ∀ l, 0 < ω l) (hω_order : StrictAnti ω)
    (π : Convexity.StdSimplex ℝ (Fin K × Fin L)) :
    let S := fun j => Matrix.diagonal (s j)
    let V := fun j => S j * C * S j
    let cov := fun p : Fin K × Fin L => ω p.2 • U p.1
    let prior : Measure (EuclideanSpace ℝ (Fin R)) :=
      ∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) • multivariateGaussian 0 (cov p)
    let marginal := fun j => prior.conv (multivariateGaussian 0 (V j))
    let density := fun (w : Fin K × Fin L → ℝ) j (x : EuclideanSpace ℝ (Fin R)) =>
      ∑ p : Fin K × Fin L, w p * multivariateGaussianPDFReal 0 (cov p + V j) x
    let likelihood := fun w (x : Fin J → EuclideanSpace ℝ (Fin R)) =>
      ∏ j, density w j (x j)
    let simplex := Set.range
      (fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) => fun p => w.weights p)
    IsProbabilityMeasure prior ∧
      (∀ j, (V j).PosDef ∧
        (∀ p, (cov p + V j).PosDef) ∧
        (∀ b : EuclideanSpace ℝ (Fin R),
          multivariateGaussian b (V j) = volume.withDensity
            (fun x => ENNReal.ofReal (multivariateGaussianPDFReal b (V j) x))) ∧
        (∀ x : EuclideanSpace ℝ (Fin R),
          Integrable (fun b => multivariateGaussianPDFReal b (V j) x) prior ∧
          (∫ b, multivariateGaussianPDFReal b (V j) x ∂prior) = density π.weights j x) ∧
        marginal j = volume.withDensity (fun x => ENNReal.ofReal (density π.weights j x))) ∧
      Measure.pi marginal = (Measure.pi fun _ : Fin J =>
        (volume : Measure (EuclideanSpace ℝ (Fin R)))).withDensity
          (fun x => ENNReal.ofReal (likelihood π.weights x)) ∧
      (∀ (e : Fin (K * L) ≃ Fin K × Fin L) (x : Fin J → EuclideanSpace ℝ (Fin R)),
        likelihood π.weights x = ∏ j, ∑ p : Fin (K * L),
          π.weights (e p) * multivariateGaussianPDFReal 0 (cov (e p) + V j) (x j)) ∧
      (∀ x : Fin J → EuclideanSpace ℝ (Fin R),
        0 < likelihood π.weights x ∧
        likelihood π.weights x =
          ∏ j, ∫ b, multivariateGaussianPDFReal b (V j) (x j) ∂prior) ∧
      (∀ x : Fin J → EuclideanSpace ℝ (Fin R),
        ConcaveOn ℝ simplex (fun w => Real.log (likelihood w x)) ∧
        ConvexOn ℝ simplex (fun w => -Real.log (likelihood w x)))

end WantedExt.Biology.MashMixturePriorWanted
