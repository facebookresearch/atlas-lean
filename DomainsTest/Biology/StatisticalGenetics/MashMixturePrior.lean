/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.MashMixturePrior
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Tests for the mash mixture prior and its marginal likelihood

Instantiates
`Domains.Biology.StatisticalGenetics.MashMixturePrior.mash_mixture_prior_and_marginal_likelihood`
on a concrete two-row, two-condition model with two sharing patterns, two scales, and
uniform mixture weights, and checks each of its conclusions there.
-/

namespace DomainsTest.Biology.StatisticalGenetics.MashMixturePrior

open MeasureTheory ProbabilityTheory MetaMathlibExt
open Domains.Biology.StatisticalGenetics.MashMixturePrior

/-- Positive standard errors, varying across rows and conditions. -/
private def testS : Fin 2 → Fin 2 → ℝ := fun j r => 2 + j.val + r.val

private theorem testS_pos : ∀ j r, 0 < testS j r := by
  intro j r
  unfold testS
  positivity

/-- The identity correlation matrix. -/
private def testC : Matrix (Fin 2) (Fin 2) ℝ := 1

private theorem testC_pos : testC.PosDef := Matrix.PosDef.one

private theorem testC_diag : ∀ r, testC r r = 1 := fun r => by simp [testC]

/-- Diagonal sharing covariances with distinct positive entries. -/
private def testU : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k => Matrix.diagonal (fun r => 1 + k.val + r.val)

private theorem testU_psd : ∀ k, (testU k).PosSemidef := by
  intro k
  exact Matrix.PosSemidef.diagonal (fun r => by positivity)

/-- A strictly decreasing positive two-point scale grid. -/
private def testΩ : Fin 2 → ℝ := fun l => 3 - l.val

private theorem testΩ_pos : ∀ l, 0 < testΩ l := by
  intro l
  fin_cases l <;> simp [testΩ]

private theorem testΩ_order : StrictAnti testΩ := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [testΩ]

/-- Uniform mixture weights over the four components. -/
private noncomputable def testWeights : Convexity.StdSimplex ℝ (Fin 2 × Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => (1/4 : ℝ))
  nonneg := by
    intro m
    simp
  total := by
    simp [Finsupp.equivFunOnFinite_symm_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]

/-- The mash theorem instantiated on the test model. -/
private abbrev testThm :=
  mash_mixture_prior_and_marginal_likelihood 2 2 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    testS testS_pos testC testC_pos testC_diag testU testU_psd testΩ testΩ_pos
    testΩ_order testWeights

-- The uniform mixture prior is a probability measure.
example : IsProbabilityMeasure
    (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (testWeights.weights p) •
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (testΩ p.2 • testU p.1)) :=
  testThm.1

-- Each observation covariance is positive definite.
example (j : Fin 2) : (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)).PosDef :=
  (testThm.2.1 j).1

-- Each marginal covariance is positive definite.
example (j : Fin 2) (p : Fin 2 × Fin 2) :
    (testΩ p.2 • testU p.1 + Matrix.diagonal (testS j) * testC *
      Matrix.diagonal (testS j)).PosDef :=
  (testThm.2.1 j).2.1 p

-- Each observation law has the Gaussian density.
example (j : Fin 2) (b : EuclideanSpace ℝ (Fin 2)) :
    multivariateGaussian b (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) =
      volume.withDensity (fun x => ENNReal.ofReal (multivariateGaussianPDFReal b
        (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) x)) :=
  (testThm.2.1 j).2.2.1 b

-- Integrating the observation density against the prior gives the mixture density.
example (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun b => multivariateGaussianPDFReal b
        (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) x)
        (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (testWeights.weights p) •
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (testΩ p.2 • testU p.1)) ∧
      (∫ b, multivariateGaussianPDFReal b
          (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) x ∂
          (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (testWeights.weights p) •
            multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (testΩ p.2 • testU p.1)))
        = ∑ p : Fin 2 × Fin 2, testWeights.weights p * multivariateGaussianPDFReal 0
          (testΩ p.2 • testU p.1 +
            Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) x :=
  (testThm.2.1 j).2.2.2.1 x

-- Each convolved row has the mixture-of-marginals density.
example (j : Fin 2) :
    (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (testWeights.weights p) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (testΩ p.2 • testU p.1)).conv
        (multivariateGaussian 0
          (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)))
      = volume.withDensity (fun x => ENNReal.ofReal
        (∑ p : Fin 2 × Fin 2, testWeights.weights p * multivariateGaussianPDFReal 0
          (testΩ p.2 • testU p.1 +
            Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) x)) :=
  (testThm.2.1 j).2.2.2.2

-- The joint density over both rows is the product of the marginal densities.
example : Measure.pi (fun j : Fin 2 => (∑ p : Fin 2 × Fin 2,
      ENNReal.ofReal (testWeights.weights p) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (testΩ p.2 • testU p.1)).conv
      (multivariateGaussian 0
        (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j))))
    = (Measure.pi fun _ : Fin 2 => (volume : Measure (EuclideanSpace ℝ (Fin 2)))).withDensity
      (fun x => ENNReal.ofReal (∏ j, ∑ p : Fin 2 × Fin 2, testWeights.weights p *
        multivariateGaussianPDFReal 0 (testΩ p.2 • testU p.1 +
          Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j))) :=
  testThm.2.2.1

-- The single-index likelihood formula holds for the canonical bijection.
example (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (∏ j, ∑ p : Fin 2 × Fin 2, testWeights.weights p * multivariateGaussianPDFReal 0
        (testΩ p.2 • testU p.1 +
          Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j))
      = ∏ j, ∑ p : Fin (2 * 2), testWeights.weights (finProdFinEquiv.symm p) *
        multivariateGaussianPDFReal 0
          (testΩ (finProdFinEquiv.symm p).2 • testU (finProdFinEquiv.symm p).1 +
            Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j) :=
  testThm.2.2.2.1 finProdFinEquiv.symm x

-- The likelihood is positive.
example (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    0 < ∏ j, ∑ p : Fin 2 × Fin 2, testWeights.weights p * multivariateGaussianPDFReal 0
      (testΩ p.2 • testU p.1 +
        Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j) :=
  (testThm.2.2.2.2.1 x).1

-- The likelihood is the product of the row integrals against the prior.
example (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (∏ j, ∑ p : Fin 2 × Fin 2, testWeights.weights p * multivariateGaussianPDFReal 0
      (testΩ p.2 • testU p.1 +
        Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j))
      = ∏ j, ∫ b, multivariateGaussianPDFReal b
        (Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j) ∂
        (∑ p : Fin 2 × Fin 2, ENNReal.ofReal (testWeights.weights p) •
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (testΩ p.2 • testU p.1)) :=
  (testThm.2.2.2.2.1 x).2

-- The log-likelihood is concave on the weight simplex.
example (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ConcaveOn ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin 2 × Fin 2) =>
      fun p => w.weights p)
      (fun w : Fin 2 × Fin 2 → ℝ => Real.log
        (∏ j, ∑ p : Fin 2 × Fin 2, w p * multivariateGaussianPDFReal 0
          (testΩ p.2 • testU p.1 +
            Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j))) :=
  (testThm.2.2.2.2.2 x).1

-- The negative log-likelihood is convex on the weight simplex.
example (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin 2 × Fin 2) =>
      fun p => w.weights p)
      (fun w : Fin 2 × Fin 2 → ℝ => -Real.log
        (∏ j, ∑ p : Fin 2 × Fin 2, w p * multivariateGaussianPDFReal 0
          (testΩ p.2 • testU p.1 +
            Matrix.diagonal (testS j) * testC * Matrix.diagonal (testS j)) (x j))) :=
  (testThm.2.2.2.2.2 x).2

end DomainsTest.Biology.StatisticalGenetics.MashMixturePrior
