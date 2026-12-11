/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp

namespace InformationTheory

open MeasureTheory Set Real

/-- **Achievability by a likelihood threshold.** For probability densities $p,q$ with respect
to a common dominating measure $\mu$, accept precisely on $S=\{p>e^t q\}$, and let
$\alpha=\int_S p\,d\mu$ and $\beta=\int_S q\,d\mu$ be the acceptance probabilities under $p$ and
$q$. Then $S$ is measurable and $\beta\le e^{-t}\alpha\le e^{-t}$ for every real threshold $t$.
This deterministic test does not include ties and needs no mutual absolute continuity.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.4, Corollary 14.12, pp. 285–286, gives the strict likelihood-threshold
bound for two probability laws. The integral inequality is proved here for a nonnegative
unit-mass density $p$ and any measurable integrable real $q$; the latter need not itself be a
probability density.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem likelihood_threshold_achievability {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (p q : A → ℝ) (hp : Integrable p μ) (hq : Integrable q μ) (mp : Measurable p)
    (mq : Measurable q) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∫ x, p x ∂μ = 1) (t : ℝ) :
    let S := {x | exp t * q x < p x}
    MeasurableSet S ∧ (∫ x in S, q x ∂μ) ≤ exp (-t) * (∫ x in S, p x ∂μ) ∧
      exp (-t) * (∫ x in S, p x ∂μ) ≤ exp (-t) := by
  let S := {x | exp t * q x < p x}
  have hs : MeasurableSet S := measurableSet_lt (measurable_const.mul mq) mp
  refine ⟨hs, ?_, ?_⟩
  · rw [← integral_const_mul]
    apply setIntegral_mono_on hq.integrableOn ((hp.const_mul _).integrableOn) hs
    intro x hx
    change exp t * q x < p x at hx
    rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos t)]
    simpa only [mul_comm (q x)] using hx.le
  · have hle : (∫ x in S, p x ∂μ) ≤ ∫ x, p x ∂μ :=
      setIntegral_le_integral hp (Filter.Eventually.of_forall hp₀)
    rw [hp₁] at hle
    exact mul_le_of_le_one_right (exp_pos _).le hle

end InformationTheory
