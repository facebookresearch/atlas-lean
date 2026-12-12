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
University Press, 2018, Lemma 7.2.7).

Let $n \ge 1$, let $\Sigma^X, \Sigma^Y$ be positive semidefinite real $n \times n$ matrices (the
arguments `SX` and `SY`), the covariance matrices of independent centered Gaussian vectors $X, Y$
in $\mathbb{R}^n$, and let $Z(t) = \sqrt{t}\, X + \sqrt{1-t}\, Y$ for $t \in [0, 1]$, so that $Z(t)$
has law $N(0, t \Sigma^X + (1-t) \Sigma^Y)$ (`multivariateGaussian`). Let
$f : \mathbb{R}^n \to \mathbb{R}$ be $C^2$, with first partial derivatives $\partial_i f$ and second
partial derivatives $\partial_i \partial_j f$ (the arguments `df` and `d2f`), of moderate growth:
for every $a > 0$ and every $u \in \{f, \partial_i f, \partial_i \partial_j f\}$,
$|u(x)|\, e^{-a \|x\|_2^2} \to 0$ as $\|x\|_2 \to \infty$. Then $t \mapsto \mathbb{E}[f(Z(t))]$ is
continuous on $[0, 1]$ and differentiable on $(0, 1)$, and for every $t \in (0, 1)$,
$\frac{d}{dt} \mathbb{E}[f(Z(t))] = \frac{1}{2} \sum_{i, j} (\Sigma^X_{ij} - \Sigma^Y_{ij})\,
\mathbb{E}[\partial_i \partial_j f(Z(t))]$. Moreover, if $A, B$ are disjoint sets of index pairs
such that $\Sigma^X_{ij} = \Sigma^Y_{ij}$ for $(i, j) \notin A \cup B$,
$\Sigma^X_{ij} \le \Sigma^Y_{ij}$ and $\partial_i \partial_j f \ge 0$ on $\mathbb{R}^n$ for
$(i, j) \in A$, and $\Sigma^Y_{ij} \le \Sigma^X_{ij}$ and $\partial_i \partial_j f \le 0$ on
$\mathbb{R}^n$ for $(i, j) \in B$, then the derivative is nonpositive on $(0, 1)$ and
$\mathbb{E}[f(X)] \le \mathbb{E}[f(Y)]$. -/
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
