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

Textbook forms of three basic facts about the integral of functions with values in `[0, ∞]`,
following S. Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020), §3A:

* the monotone convergence theorem (result 3.11), with the measurability of the limit
  (result 2.53) and the identification of the limit with the supremum;
* Fatou's lemma (Exercise 17 in §3A), with the measurability of the lower limit;
* additivity and positive homogeneity of the integral (results 3.16 and 3.20).

Mathlib proves the analytic content (`MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone`,
`MeasureTheory.lintegral_liminf_le`, `MeasureTheory.lintegral_add_left`,
`MeasureTheory.lintegral_const_mul`); the declarations here state the textbook results in
full, measurability claims included.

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
$f_1(x) \le f_2(x) \le \cdots$ for every $x \in X$. Let $f \colon X \to [0, \infty]$ be the
pointwise limit, $f(x) = \lim_{k \to \infty} f_k(x)$ for every $x \in X$. Then
$f(x) = \sup_k f_k(x)$ for every $x \in X$, the function $f$ is measurable, and

$$\int f \, d\mu = \lim_{k \to \infty} \int f_k \, d\mu,$$

where the limit exists in $[0, \infty]$.

S. Axler, *Measure, Integration & Real Analysis*, results 3.11 and 2.53. -/
theorem monotone_convergence (μ : Measure X) {f : ℕ → X → ℝ≥0∞} {F : X → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hmono : Monotone f)
    (hF : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (F x))) :
    (∀ x, F x = ⨆ k, f k x) ∧ Measurable F ∧
      Tendsto (fun k => ∫⁻ x, f k x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
  have hsup : ∀ x, F x = ⨆ k, f k x := fun x =>
    tendsto_nhds_unique (hF x) (tendsto_atTop_iSup fun _ _ hij => hmono hij x)
  have hmeas : Measurable F := by
    have hF_eq : F = fun x => ⨆ k, f k x := funext hsup
    rw [hF_eq]
    exact Measurable.iSup hf
  exact ⟨hsup, hmeas,
    lintegral_tendsto_of_tendsto_of_monotone (fun k => (hf k).aemeasurable)
      (Eventually.of_forall fun x _ _ hij => hmono hij x) (Eventually.of_forall hF)⟩

/-- **Fatou's lemma.** Let $(X, \mathcal{M}, \mu)$ be a measure space and let
$f_1, f_2, \ldots \colon X \to [0, \infty]$ be measurable functions. Define
$f \colon X \to [0, \infty]$ by $f(x) = \liminf_{k \to \infty} f_k(x)$. Then $f$ is measurable
and

$$\int f \, d\mu \le \liminf_{k \to \infty} \int f_k \, d\mu.$$

S. Axler, *Measure, Integration & Real Analysis*, Exercise 17 in §3A. -/
theorem fatou_lemma (μ : Measure X) {f : ℕ → X → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x => liminf (fun k => f k x) atTop) ∧
      ∫⁻ x, liminf (fun k => f k x) atTop ∂μ ≤ liminf (fun k => ∫⁻ x, f k x ∂μ) atTop :=
  ⟨Measurable.liminf hf, lintegral_liminf_le hf⟩

/-- **Additivity and positive homogeneity of the integral.** Let $(X, \mathcal{M}, \mu)$ be a
measure space, let $f, g \colon X \to [0, \infty]$ be measurable, and let $c \in [0, \infty)$. Then

$$\int (f + g) \, d\mu = \int f \, d\mu + \int g \, d\mu \qquad\text{and}\qquad
\int c f \, d\mu = c \int f \, d\mu,$$

with arithmetic in $[0, \infty]$, where $a + \infty = \infty$, $0 \cdot \infty = 0$ and
$a \cdot \infty = \infty$ for $a > 0$. The measurability of $g$ is part of the source's
statement but is not needed: the measurability of $f$ suffices.

S. Axler, *Measure, Integration & Real Analysis*, results 3.16 and 3.20. -/
theorem lintegral_add_and_const_mul (μ : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f)
    (_hg : Measurable g) (c : ℝ≥0) :
    ∫⁻ x, (f x + g x) ∂μ = ∫⁻ x, f x ∂μ + ∫⁻ x, g x ∂μ ∧
      ∫⁻ x, (c : ℝ≥0∞) * f x ∂μ = (c : ℝ≥0∞) * ∫⁻ x, f x ∂μ :=
  ⟨lintegral_add_left hf g, lintegral_const_mul (c : ℝ≥0∞) hf⟩

end MathlibExt.MeasureTheory
