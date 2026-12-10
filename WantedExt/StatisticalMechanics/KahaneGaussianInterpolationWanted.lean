/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.SteinLemma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory WithLp Filter Set

namespace ProbabilityTheory

/-- **Kahane's Gaussian interpolation identity and sign-comparison inequality** (J.-P. Kahane,
"Une inégalité du type de Slepian et Gordon sur les processus gaussiens", _Israel Journal of
Mathematics_ 55 (1986), Theorem; R. Vershynin, _High-Dimensional Probability_, Cambridge
University Press, 2018, Theorem 7.2.5 and Lemma 7.2.7).

Let `X, Y` be independent centered Gaussian vectors in `ℝⁿ` with covariance matrices `SX, SY`
(positive semidefinite) and `Z(t) = √t X + √(1-t) Y` for `t ∈ [0, 1]`, so `Z(t)` has law
`multivariateGaussian 0 (t • SX + (1 - t) • SY)`. Let `f` be `C²` of moderate growth, with first
partials `df i` and second partials `d2f i j = ∂ᵢ∂ⱼf` witnessed by slice derivatives, where
`∑ j, x j ^ 2` is `‖x‖₂²`. Then `t ↦ E[f(Z(t))]` is continuous on `[0, 1]`, differentiable on
`(0, 1)`, with `d/dt E[f(Z(t))] = ½ ∑ i j, (SX i j - SY i j) E[d2f i j (Z(t))]`. Moreover, for
disjoint index-pair sets `A, B` with matching covariances off `A ∪ B`, `SX ≤ SY` and `d2f ≥ 0`
on `A`, and `SY ≤ SX` and `d2f ≤ 0` on `B`, the derivative is nonpositive on `(0, 1)` and
`E[f(X)] ≤ E[f(Y)]`. -/
theorem_wanted kahane_gaussian_interpolation (n : ℕ) (hn : 1 ≤ n)
    (SX SY : Matrix (Fin n) (Fin n) ℝ) (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 2 f)
    (df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hdf : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      HasDerivAt (fun s : ℝ => f (toLp 2 (Function.update (ofLp x) i s)))
        (df i (toLp 2 (Function.update (ofLp x) i t))) t)
    (d2f : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd2f : ∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      HasDerivAt (fun s : ℝ => df j (toLp 2 (Function.update (ofLp x) i s)))
        (d2f i j (toLp 2 (Function.update (ofLp x) i t))) t)
    (hgrowth_f : ∀ (a : ℝ), 0 < a →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |f x| * Real.exp (-a * ∑ j, x j ^ 2))
        (cocompact _) (nhds 0))
    (hgrowth_df : ∀ (i : Fin n) (a : ℝ), 0 < a →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |df i x| * Real.exp (-a * ∑ j, x j ^ 2))
        (cocompact _) (nhds 0))
    (hgrowth_d2f : ∀ (i j : Fin n) (a : ℝ), 0 < a →
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |d2f i j x| * Real.exp (-a * ∑ j, x j ^ 2))
        (cocompact _) (nhds 0)) :
    ContinuousOn (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY)))
      (Icc 0 1) ∧
    DifferentiableOn ℝ (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY)))
      (Ioo 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY))) t =
        (1 / 2) * ∑ i, ∑ j, (SX i j - SY i j) *
          ∫ x, d2f i j x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY))) ∧
    ∀ (A B : Set (Fin n × Fin n)), Disjoint A B →
      (∀ (i j : Fin n), (i, j) ∉ A ∪ B → SX i j = SY i j) →
      (∀ (i j : Fin n), (i, j) ∈ A → SX i j ≤ SY i j) →
      (∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)), (i, j) ∈ A → 0 ≤ d2f i j x) →
      (∀ (i j : Fin n), (i, j) ∈ B → SY i j ≤ SX i j) →
      (∀ (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)), (i, j) ∈ B → d2f i j x ≤ 0) →
      ((∀ t ∈ Ioo (0 : ℝ) 1,
        deriv (fun t : ℝ => ∫ x, f x ∂(multivariateGaussian 0 (t • SX + (1 - t) • SY))) t ≤ 0) ∧
        ∫ x, f x ∂(multivariateGaussian 0 SX) ≤ ∫ x, f x ∂(multivariateGaussian 0 SY))

end ProbabilityTheory
