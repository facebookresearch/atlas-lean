/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Monotone convergence, Fatou's lemma and additivity for nonnegative integrals

Three basic facts about the integral of functions with values in $[0, \infty]$:

* the monotone convergence theorem, with the measurability of the limit and the identification
  of the limit with the supremum;
* Fatou's lemma, with the measurability of the lower limit;
* additivity and positive homogeneity of the integral.

Mathlib proves the analytic content (`MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone`,
`MeasureTheory.lintegral_liminf_le`, `MeasureTheory.lintegral_add_left`,
`MeasureTheory.lintegral_const_mul`); the declarations here state the results in full,
measurability claims included.

## Main results

* `MathlibExt.MeasureTheory.monotone_convergence`
* `MathlibExt.MeasureTheory.fatou_lemma`
* `MathlibExt.MeasureTheory.lintegral_add_and_const_mul`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MathlibExt.MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Monotone convergence theorem.** Let $(X, \mathcal{M}, \mu)$ be a measure space and let
$f_1, f_2, \ldots \colon X \to [0, \infty]$ be measurable functions with
$f_1(x) \le f_2(x) \le \cdots$ for every $x \in X$. Define $f(x)=\sup_k f_k(x)$.
Then $f_k(x)\to f(x)$ for every $x\in X$, the function $f$ is measurable, and

$$\int f \, d\mu = \lim_{k \to \infty} \int f_k \, d\mu,$$

where the limit exists in $[0, \infty]$.

Source: proved here. For convergence of the integrals to the integral of a given pointwise limit,
see Richard F. Bass, *Real Analysis for Graduate Students*, v5.0, Theorem 7.1, p. 57.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem monotone_convergence (μ : Measure X) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hmono : Monotone f) :
    (∀ x, Tendsto (fun k => f k x) atTop (𝓝 (⨆ k, f k x))) ∧
      Measurable (fun x => ⨆ k, f k x) ∧
      Tendsto (fun k => ∫⁻ x, f k x ∂μ) atTop (𝓝 (∫⁻ x, (⨆ k, f k x) ∂μ)) := by
  have hlim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (⨆ k, f k x)) :=
    fun x => tendsto_atTop_iSup fun _ _ hij => hmono hij x
  exact ⟨hlim, Measurable.iSup hf,
    lintegral_tendsto_of_tendsto_of_monotone (fun k => (hf k).aemeasurable)
      (Eventually.of_forall fun x _ _ hij => hmono hij x) (Eventually.of_forall hlim)⟩

/-- **Fatou's lemma.** Let $(X, \mathcal{M}, \mu)$ be a measure space and let
$f_1, f_2, \ldots \colon X \to [0, \infty]$ be measurable functions. Define
$f \colon X \to [0, \infty]$ by $f(x) = \liminf_{k \to \infty} f_k(x)$. Then $f$ is measurable
and

$$\int f \, d\mu \le \liminf_{k \to \infty} \int f_k \, d\mu.$$

Source: proved here. For the integral inequality see Richard F. Bass, *Real Analysis for Graduate
Students*, v5.0,
Theorem 7.8, p. 62.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem fatou_lemma (μ : Measure X) {f : ℕ → X → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x => liminf (fun k => f k x) atTop) ∧
      ∫⁻ x, liminf (fun k => f k x) atTop ∂μ ≤ liminf (fun k => ∫⁻ x, f k x ∂μ) atTop :=
  ⟨Measurable.liminf hf, lintegral_liminf_le hf⟩

/-- **Additivity and positive homogeneity of the integral.** Let $(X, \mathcal{M}, \mu)$ be a
measure space, let $f, g \colon X \to [0, \infty]$ be measurable, and let $c \in [0, \infty)$. Then

$$\int (f + g) \, d\mu = \int f \, d\mu + \int g \, d\mu \qquad\text{and}\qquad
\int c f \, d\mu = c \int f \, d\mu,$$

with arithmetic in $[0, \infty]$, where $a + \infty = \infty$, $0 \cdot \infty = 0$ and
$a \cdot \infty = \infty$ for $a > 0$. The measurability of $g$ is an assumption of the
statement but is not needed: the measurability of $f$ suffices.

Source: proved here. See Richard F. Bass, *Real Analysis for Graduate Students*, v5.0, Theorem 7.4,
p. 58, for additivity, and Proposition 6.3(3), p. 54, for homogeneity of nonnegative integrable
real functions. The identities here also allow infinite integrals.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem lintegral_add_and_const_mul (μ : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f)
    (_hg : Measurable g) (c : ℝ≥0) :
    ∫⁻ x, (f x + g x) ∂μ = ∫⁻ x, f x ∂μ + ∫⁻ x, g x ∂μ ∧
      ∫⁻ x, (c : ℝ≥0∞) * f x ∂μ = (c : ℝ≥0∞) * ∫⁻ x, f x ∂μ :=
  ⟨lintegral_add_left hf g, lintegral_const_mul (c : ℝ≥0∞) hf⟩

end MathlibExt.MeasureTheory
