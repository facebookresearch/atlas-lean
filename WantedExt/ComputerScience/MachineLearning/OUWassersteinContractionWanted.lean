/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.ScoreDiffusion

open MeasureTheory ProbabilityTheory
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal

/-- **Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup.** On Euclidean
$\mathbb R^d$ with $d\ge 1$, the forward Ornstein–Uhlenbeck marginal `ouMarginal` contracts
$W_2$ between two probability laws with finite second moments to at most $e^{-t}$ times its
initial value for each $t\ge 0$. A probability law is fixed by all these marginals exactly when
it is the standard Gaussian $\gamma^d$. For a law $p$ with finite second moment, the distance to
equilibrium is bounded by $e^{-t}W_2(p,\gamma^d)$, which in turn is at most
$e^{-t}\sqrt{\int \|x\|_2^2\,dp(x)+d}$.

`Integrable` expresses the finite second moments of the two input laws. Scalar factors in the
inequalities are embedded into the extended nonnegative reals via `ENNReal.ofReal`. The
hypothesis `_hd` records the positive dimension in the statement; the formulas are also
well-typed in dimension zero. Gaussian stationarity is already `ouMarginal_stdGaussian`.

Source: A. Eberle, *Reflection couplings and contraction rates for diffusions*,
[Probability Theory and Related Fields 166 (2016)](https://doi.org/10.1007/s00440-015-0673-1),
§1, for synchronous Wasserstein contraction with strictly convex potential. S. Chen et al.,
[*Sampling is as easy as learning the score*](https://par.nsf.gov/servlets/purl/10502932),
ICLR 2023, §2.1, Eq. (1), record the OU normalization, Gaussian stationarity and exponential
$W_2$ mixing, citing Bakry, Gentil and Ledoux (2014). These passages do not prove the explicit
second-moment bound, which is the independent Gaussian coupling estimate, or the uniqueness
clause as stated here for all probability laws. -/
theorem_wanted ouMarginal_wasserstein_two_contraction (d : ℕ) (_hd : 1 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
    let marginal (p : ProbabilityMeasure E) (t : ℝ) : ProbabilityMeasure E :=
      ⟨ouMarginal (p : Measure E) t, inferInstance⟩
    let sqNorm := fun x : E => ‖x‖ ^ 2
    (∀ (p q : ProbabilityMeasure E) (t : ℝ), 0 ≤ t →
      Integrable sqNorm (p : Measure E) → Integrable sqNorm (q : Measure E) →
      wasserstein 2 (marginal p t) (marginal q t) ≤
        ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p q) ∧
    (∀ p : ProbabilityMeasure E, (∀ t : ℝ, 0 ≤ t → marginal p t = p) ↔ p = γ) ∧
    (∀ (p : ProbabilityMeasure E) (t : ℝ), 0 ≤ t → Integrable sqNorm (p : Measure E) →
      wasserstein 2 (marginal p t) γ ≤
        ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p γ ∧
      ENNReal.ofReal (Real.exp (-t)) * wasserstein 2 p γ ≤
        ENNReal.ofReal (Real.exp (-t) * Real.sqrt ((∫ x, sqNorm x ∂(p : Measure E)) + d)))

end Cslib.MachineLearning.ScoreDiffusion
