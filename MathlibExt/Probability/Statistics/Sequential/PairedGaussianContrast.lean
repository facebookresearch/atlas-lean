/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import MathlibExt.Probability.Statistics.SequentialAnalysis

/-!
# The standardized paired contrast under the paired Gaussian null

In the paired Gaussian A/B model, observations arrive as pairs $W_n = (X_n, Y_n)$ of a control
observation $X_n$ and a treatment observation $Y_n$. Under the null hypothesis of equal means,
the pairs are independent and each has law $N(\mu, v) \otimes N(\mu, v)$, for a common mean
$\mu$ and a common known variance $v$. The pairs are modelled on the coordinate space
`ℕ → ℝ × ℝ`: coordinate `n` is the pair $W_{n+1}$, its first component the control and its
second component the treatment observation.

## Main definitions

* `ProbabilityTheory.pairedGaussianNullLaw μ v`: the law of the sequence of pairs under the null.
* `ProbabilityTheory.standardizedPairedContrast v`: the process $D_0 = 0$,
  $D_{n+1} = (Y_{n+1} - X_{n+1})/\sqrt{2v}$.

## Main statements

* `ProbabilityTheory.map_snd_sub_fst_gaussianReal_prod`: for independent $X \sim N(\mu_0, v)$
  and $Y \sim N(\mu_1, v)$, the difference $Y - X$ has law $N(\mu_1 - \mu_0, 2v)$.
* `ProbabilityTheory.hasLaw_standardizedPairedContrast`: for $v > 0$, each $D_{n+1}$ is standard
  normal under the null.
* `ProbabilityTheory.stronglyAdapted_standardizedPairedContrast`: $(D_n)$ is adapted to the
  filtration `MeasureTheory.observationFiltration (ℝ × ℝ)` of the pairs.
* `ProbabilityTheory.indep_observationFiltration_comap_eval`: on the canonical i.i.d. path
  space, the first $n$ coordinates are independent of the next one.
* `ProbabilityTheory.HasSubgaussianMGF.hasCondSubgaussianMGF_of_indep`: a sub-Gaussian random
  variable independent of a sub-$\sigma$-algebra is conditionally sub-Gaussian given it, with the
  same variance proxy.
* `ProbabilityTheory.condExp_exp_mul_standardizedPairedContrast`: for $v > 0$,
  $E[e^{t D_{n+1}} \mid W_1, \ldots, W_n] = e^{t^2/2}$ almost surely under the null.
* `ProbabilityTheory.hasCondSubgaussianMGF_standardizedPairedContrast`: under the null, $D_{n+1}$
  is conditionally sub-Gaussian with variance proxy $1$ given the first $n$ pairs.

## References

* R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous Monitoring of
  A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135. Locators
  refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
  arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
  <https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated).
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### The law of the paired difference -/

/-- **Law of the paired difference.** Let $v \ge 0$ and $\mu_0, \mu_1 \in \mathbb{R}$. If the
pair $(X, Y)$ has the product law $N(\mu_0, v) \otimes N(\mu_1, v)$ on $\mathbb{R}^2$ (so $X$ and
$Y$ are independent), then the difference $Y - X$ has law $N(\mu_1 - \mu_0, 2v)$. Here $N(m, 0)$
is the point mass at $m$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states that, for
$X_n \sim N(\mu_0, \sigma^2)$ and $Y_n \sim N(\mu_1, \sigma^2)$ with a known common variance and a
fixed value of $(\mu_0 + \mu_1)/2$, the law of the pair $w = (x, y)$ is the family
$f_\theta(w) \propto \phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$, $\theta = \mu_1 - \mu_0$);
the preprint does not state the law of the difference $Y - X$ as such. -/
theorem map_snd_sub_fst_gaussianReal_prod (μ₀ μ₁ : ℝ) (v : ℝ≥0) :
    ((gaussianReal μ₀ v).prod (gaussianReal μ₁ v)).map (fun w : ℝ × ℝ ↦ w.2 - w.1) =
      gaussianReal (μ₁ - μ₀) (2 * v) := by
  have hind := indepFun_prod (μ := gaussianReal μ₀ v) (ν := gaussianReal μ₁ v)
    (X := fun x : ℝ ↦ -x) (Y := fun y : ℝ ↦ y) measurable_neg measurable_id
  have hX : HasLaw (fun w : ℝ × ℝ ↦ -w.1) (gaussianReal (-μ₀) v)
      ((gaussianReal μ₀ v).prod (gaussianReal μ₁ v)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun w : ℝ × ℝ ↦ -w.1) = (fun x : ℝ ↦ -x) ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_neg measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, gaussianReal_map_neg]
  have hY : HasLaw (fun w : ℝ × ℝ ↦ w.2) (gaussianReal μ₁ v)
      ((gaussianReal μ₀ v).prod (gaussianReal μ₁ v)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun w : ℝ × ℝ ↦ w.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ,
      one_smul]
  have h : ((gaussianReal μ₀ v).prod (gaussianReal μ₁ v)).map
      ((fun w : ℝ × ℝ ↦ -w.1) + fun w ↦ w.2) = gaussianReal (-μ₀ + μ₁) (v + v) :=
    gaussianReal_add_gaussianReal_of_indepFun hind hX hY
  have he : ((fun w : ℝ × ℝ ↦ -w.1) + fun w ↦ w.2) = fun w ↦ w.2 - w.1 := by
    funext w; simp only [Pi.add_apply]; ring
  rw [he] at h
  rw [h, two_mul]
  congr 1
  ring

/-- **Standardized paired difference.** Let $\mu \in \mathbb{R}$ and $v > 0$. If the pair
$(X, Y)$ has the product law $N(\mu, v) \otimes N(\mu, v)$ on $\mathbb{R}^2$, then
$(Y - X)/\sqrt{2v}$ has the standard normal law $N(0, 1)$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states that, for
$X_n \sim N(\mu_0, \sigma^2)$ and $Y_n \sim N(\mu_1, \sigma^2)$ with a known common variance and a
fixed value of $(\mu_0 + \mu_1)/2$, the law of the pair $w = (x, y)$ is the family
$f_\theta(w) \propto \phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$, $\theta = \mu_1 - \mu_0$);
the preprint does not state the law of the standardized difference as such. -/
theorem map_snd_sub_fst_div_sqrt_gaussianReal_prod (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ((gaussianReal μ v).prod (gaussianReal μ v)).map
        (fun w : ℝ × ℝ ↦ (w.2 - w.1) / √(2 * (v : ℝ))) = gaussianReal 0 1 := by
  have hcomp : (fun w : ℝ × ℝ ↦ (w.2 - w.1) / √(2 * (v : ℝ))) =
      (fun x : ℝ ↦ x / √(2 * (v : ℝ))) ∘ (fun w : ℝ × ℝ ↦ w.2 - w.1) := rfl
  have hsq : (2 * v : ℝ≥0) = NNReal.mk (√(2 * (v : ℝ)) ^ 2) (sq_nonneg _) := by
    apply NNReal.eq
    rw [NNReal.coe_mk, Real.sq_sqrt (by positivity)]
    norm_num
  have h2v : (2 * v : ℝ≥0) ≠ 0 := mul_ne_zero two_ne_zero hv
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_snd_sub_fst_gaussianReal_prod, sub_self, gaussianReal_map_div_const, zero_div, ← hsq,
    div_self h2v]

/-! ### The paired Gaussian null law and the standardized contrast -/

/-- **Paired Gaussian null law.** For $\mu \in \mathbb{R}$ and $v \ge 0$, the law of a sequence
of pairs $w_1, w_2, \ldots$, $w_i = (x_i, y_i) \in \mathbb{R}^2$, under which the pairs are
independent and each pair has the product law $N(\mu, v) \otimes N(\mu, v)$: the control
observation $x_i$ and the treatment observation $y_i$ are independent and normal with the common
mean $\mu$ and the common variance $v$. Here $N(\mu, 0)$ is the point mass at $\mu$.

In Lean, a sequence of pairs is a point `ω : ℕ → ℝ × ℝ`, with `ω i` the pair $w_{i+1}$,
`(ω i).1` its control and `(ω i).2` its treatment observation, and the law is the infinite
product measure `Measure.infinitePi`.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states the two-stream model of
i.i.d. observations $X_n \sim N(\mu_0, \sigma^2)$ and $Y_n \sim N(\mu_1, \sigma^2)$ with $\sigma^2$
known and common, observed as the pairs $W_n = (X_n, Y_n)$, and the composite null hypothesis
$\theta = \mu_1 - \mu_0 = 0$); the preprint does not state the independence of $X_n$ and $Y_n$
explicitly. -/
noncomputable def pairedGaussianNullLaw (μ : ℝ) (v : ℝ≥0) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (gaussianReal μ v).prod (gaussianReal μ v))

/-- **The paired Gaussian null law is a probability measure.** For $\mu \in \mathbb{R}$ and
$v \ge 0$, the paired Gaussian null law (`pairedGaussianNullLaw μ v`) has total mass $1$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states the model of i.i.d. pairs
$W_n = (X_n, Y_n)$ with $X_n \sim N(\mu_0, \sigma^2)$ and $Y_n \sim N(\mu_1, \sigma^2)$, which this
law models under the null hypothesis $\mu_0 = \mu_1$); the preprint does not state that this law is
a probability measure. -/
instance isProbabilityMeasure_pairedGaussianNullLaw (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (pairedGaussianNullLaw μ v) := by
  unfold pairedGaussianNullLaw
  infer_instance

/-- **Law of one pair under the null.** For $\mu \in \mathbb{R}$, $v \ge 0$ and $n \ge 0$, under
the paired Gaussian null law (`pairedGaussianNullLaw μ v`) the pair $W_{n+1}$, coordinate `n` of the
sequence of pairs, has the product law $N(\mu, v) \otimes N(\mu, v)$: the map taking a sequence of
pairs to its pair $W_{n+1}$ is measure-preserving (`MeasurePreserving`).

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states the two-stream model
$X_n \sim N(\mu_0, \sigma^2)$, $Y_n \sim N(\mu_1, \sigma^2)$ observed as the pairs
$W_n = (X_n, Y_n)$); the preprint does not state the law of a pair as a product law. -/
theorem measurePreserving_eval_pairedGaussianNullLaw (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ ω n) (pairedGaussianNullLaw μ v)
      ((gaussianReal μ v).prod (gaussianReal μ v)) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (gaussianReal μ v).prod (gaussianReal μ v)) n

/-- **Standardized paired contrast.** For $v \ge 0$ and a sequence of pairs
$w_i = (x_i, y_i) \in \mathbb{R}^2$, the process $D_0 = 0$ and

$$D_{n+1} = \frac{y_{n+1} - x_{n+1}}{\sqrt{2v}},$$

the treatment observation minus the control observation of the $(n+1)$-st pair, divided by
$\sqrt{2v}$. For $v = 0$ the divisor is $0$ and $D_{n+1} = 0$, by the convention $a / 0 = 0$.

In Lean, a sequence of pairs is a point `ω : ℕ → ℝ × ℝ` with `ω i` the pair $w_{i+1}$, so
`standardizedPairedContrast v (n + 1) ω` reads the pair `ω n`.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (writes the law of a pair
$w = (x, y)$ through $\phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$); the preprint does not
define the process $(D_n)$. -/
noncomputable def standardizedPairedContrast (v : ℝ≥0) : ℕ → (ℕ → ℝ × ℝ) → ℝ
  | 0, _ => 0
  | n + 1, ω => ((ω n).2 - (ω n).1) / √(2 * (v : ℝ))

/-- **The contrast at time $0$.** For $v \ge 0$ and every sequence of pairs, the standardized
paired contrast (`standardizedPairedContrast`) at time $0$ is $D_0 = 0$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (writes the law of a pair
$w = (x, y)$ through $\phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$); the preprint does not
define the process $(D_n)$ or state this equation. -/
@[simp]
theorem standardizedPairedContrast_zero (v : ℝ≥0) (ω : ℕ → ℝ × ℝ) :
    standardizedPairedContrast v 0 ω = 0 :=
  rfl

/-- **The contrast at time $n + 1$.** For $v \ge 0$, $n \ge 0$ and a sequence of pairs
$w_i = (x_i, y_i)$, the standardized paired contrast (`standardizedPairedContrast`) at time $n + 1$
is $D_{n+1} = (y_{n+1} - x_{n+1})/\sqrt{2v}$; for a sequence of pairs `ω : ℕ → ℝ × ℝ` it reads the
pair `ω n`.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (writes the law of a pair
$w = (x, y)$ through $\phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$); the preprint does not
define the process $(D_n)$ or state this equation. -/
@[simp]
theorem standardizedPairedContrast_succ (v : ℝ≥0) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    standardizedPairedContrast v (n + 1) ω = ((ω n).2 - (ω n).1) / √(2 * (v : ℝ)) :=
  rfl

private theorem standardizedPairedContrast_succ_eq_comp (v : ℝ≥0) (n : ℕ) :
    standardizedPairedContrast v (n + 1) =
      (fun w : ℝ × ℝ ↦ (w.2 - w.1) / √(2 * (v : ℝ))) ∘ fun ω : ℕ → ℝ × ℝ ↦ ω n :=
  rfl

/-- **The contrast is measurable.** For $v \ge 0$ and $n \ge 0$, the standardized paired contrast
$D_n$ (`standardizedPairedContrast v n`) is a measurable function of the sequence of pairs, for the
product $\sigma$-algebra on `ℕ → ℝ × ℝ`.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (writes the law of a pair
$w = (x, y)$ through $\phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$); the preprint does not state
the measurability of $(D_n)$. -/
@[fun_prop]
theorem measurable_standardizedPairedContrast (v : ℝ≥0) (n : ℕ) :
    Measurable (standardizedPairedContrast v n) := by
  cases n with
  | zero => exact (measurable_const : Measurable fun _ : ℕ → ℝ × ℝ ↦ (0 : ℝ))
  | succ n =>
    rw [standardizedPairedContrast_succ_eq_comp]
    exact Measurable.comp (by fun_prop) (measurable_pi_apply n)

/-! ### Adaptedness and independence -/

/-- **The paired contrast is adapted to the pairs.** For every $v \ge 0$, the process $(D_n)$ of
standardized paired contrasts (`standardizedPairedContrast v`) is adapted to the filtration
$(\mathcal{F}_n)$ of the pairs, where $\mathcal{F}_n = \sigma(W_1, \ldots, W_n)$ is generated by
the first $n$ pairs $W_i = (X_i, Y_i)$, each observed as a whole ($\mathcal{F}_0$ is trivial):
every $D_n$ is $\mathcal{F}_n$-strongly measurable, which for a real function is
$\mathcal{F}_n$-measurability.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (takes always valid p-values to be
processes adapted to the filtration generated by the pairs $W_n$); the preprint does not state that
$(D_n)$ is adapted. -/
theorem stronglyAdapted_standardizedPairedContrast (v : ℝ≥0) :
    StronglyAdapted (observationFiltration (ℝ × ℝ)) (standardizedPairedContrast v) := by
  intro n
  cases n with
  | zero =>
    exact (stronglyMeasurable_const :
      StronglyMeasurable[observationFiltration (ℝ × ℝ) 0] fun _ : ℕ → ℝ × ℝ ↦ (0 : ℝ))
  | succ n =>
    refine Measurable.stronglyMeasurable ?_
    have hcoord : Measurable[observationFiltration (ℝ × ℝ) (n + 1)]
        fun ω : ℕ → ℝ × ℝ ↦ ω n := by
      change Measurable[MeasurableSpace.pi.comap (range (n + 1)).restrict]
        fun ω : ℕ → ℝ × ℝ ↦ ω n
      exact (@measurable_pi_apply (range (n + 1)) (fun _ ↦ ℝ × ℝ) (fun _ ↦ inferInstance)
        ⟨n, mem_range.2 (Nat.lt_add_one n)⟩).comp (comap_measurable _)
    rw [standardizedPairedContrast_succ_eq_comp]
    exact Measurable.comp (by fun_prop) hcoord

/-- **On the i.i.d. path space, the next coordinate is independent of the past.** Let $P$ be a
probability measure on a measurable space $\alpha$ and equip the path space $\alpha^{\mathbb{N}}$
(`ℕ → α`) with the product law $P^{\otimes \mathbb{N}}$ (`Measure.infinitePi fun _ ↦ P`). For every
$n \ge 0$, the $\sigma$-algebra generated by the coordinates $0, \ldots, n - 1$
(`observationFiltration α n`, trivial for $n = 0$) is independent of the $\sigma$-algebra generated
by coordinate $n$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (treats the pairs $W_n$ as one i.i.d.
stream with the filtration they generate, the setting to which this general fact is applied here);
the preprint does not state this general fact. -/
theorem indep_observationFiltration_comap_eval {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (n : ℕ) :
    Indep (observationFiltration α n)
      (MeasurableSpace.comap (fun ω : ℕ → α ↦ ω n) inferInstance)
      (Measure.infinitePi fun _ : ℕ ↦ P) := by
  have hi : iIndepFun (fun i (ω : ℕ → α) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ (x : α) ↦ x)
      (fun _ ↦ measurable_id)
  have hST : Disjoint (range n) ({n} : Finset ℕ) := by simp
  have h := hi.indepFun_finset (range n) {n} hST (fun i ↦ measurable_pi_apply i)
  rw [IndepFun_iff_Indep] at h
  change Indep (MeasurableSpace.comap (fun (ω : ℕ → α) (i : ↥(range n)) ↦ ω i)
    MeasurableSpace.pi) _ _
  refine indep_of_indep_of_le_right h ?_
  have hmeas : Measurable[MeasurableSpace.comap (fun (ω : ℕ → α) (i : ({n} : Finset ℕ)) ↦ ω i)
      MeasurableSpace.pi] fun ω : ℕ → α ↦ ω n :=
    (@measurable_pi_apply ({n} : Finset ℕ) (fun _ ↦ α) (fun _ ↦ inferInstance)
      ⟨n, mem_singleton_self n⟩).comp (comap_measurable _)
  exact hmeas.comap_le

/-- **The next contrast is independent of the past pairs.** For $\mu \in \mathbb{R}$, $v \ge 0$ and
$n \ge 0$, under the paired Gaussian null law (`pairedGaussianNullLaw μ v`) the $\sigma$-algebra
generated by the standardized paired contrast $D_{n+1}$ (`standardizedPairedContrast`) is
independent of the $\sigma$-algebra $\mathcal{F}_n = \sigma(W_1, \ldots, W_n)$ of the first $n$
pairs (`observationFiltration (ℝ × ℝ) n`).

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (treats the pairs $W_n$ as one i.i.d.
stream, with the filtration they generate); the preprint does not state this independence. -/
theorem indep_standardizedPairedContrast_observationFiltration (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    Indep (MeasurableSpace.comap (standardizedPairedContrast v (n + 1)) inferInstance)
      (observationFiltration (ℝ × ℝ) n) (pairedGaussianNullLaw μ v) := by
  have h := indep_observationFiltration_comap_eval
    ((gaussianReal μ v).prod (gaussianReal μ v)) n
  refine (indep_of_indep_of_le_right h ?_).symm
  have hmeas : Measurable[MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ ↦ ω n) inferInstance]
      (standardizedPairedContrast v (n + 1)) := by
    rw [standardizedPairedContrast_succ_eq_comp]
    exact Measurable.comp (by fun_prop) (comap_measurable _)
  exact hmeas.comap_le

/-! ### Conditional sub-Gaussian moment-generating functions from independence -/

/-- **Independence turns a sub-Gaussian bound into a conditional one.** Let $\mu$ be a probability
measure on a standard Borel space $\Omega$, let $\mathcal{G}$ be a sub-$\sigma$-algebra, let
$c \ge 0$, and let $X$ be a measurable real random variable whose $\sigma$-algebra $\sigma(X)$ is
independent of $\mathcal{G}$. If $X$ is sub-Gaussian with variance proxy $c$ (`HasSubgaussianMGF`:
$e^{tX}$ is integrable and $E[e^{tX}] \le e^{c t^2/2}$ for every real $t$), then $X$ is
conditionally sub-Gaussian given $\mathcal{G}$ with variance proxy $c$ (`HasCondSubgaussianMGF`):
$e^{tX}$ is integrable for every $t$ and, for almost every point, the moment-generating function of
$X$ under the regular conditional distribution given $\mathcal{G}$ (`condExpKernel`) is at most
$e^{c t^2/2}$ for every real $t$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (supplies the model of independent
pairs $W_n$ to which this general lemma is applied here, for the standardized paired contrast); the
preprint does not state this general lemma. -/
theorem HasSubgaussianMGF.hasCondSubgaussianMGF_of_indep {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hm : m ≤ mΩ) (hXm : Measurable X)
    (hind : Indep (MeasurableSpace.comap X inferInstance) m μ) :
    HasCondSubgaussianMGF m hm X c μ := by
  change Kernel.HasSubgaussianMGF X c (condExpKernel μ m) (μ.trim hm)
  have hint : ∀ t : ℝ,
      Integrable (fun ω ↦ exp (t * X ω)) (condExpKernel μ m ∘ₘ μ.trim hm) := by
    intro t
    rw [condExpKernel_comp_trim hm]
    exact hX.integrable_exp_mul t
  refine Kernel.HasSubgaussianMGF.of_rat hint fun q ↦ ?_
  have hmeas : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ exp ((q : ℝ) * X ω)) :=
    (((comap_measurable X).const_mul (q : ℝ)).exp).stronglyMeasurable
  have h1 : μ[fun ω ↦ exp ((q : ℝ) * X ω) | m] =ᵐ[μ.trim hm] fun _ ↦ mgf X μ q :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
      stronglyMeasurable_const
      (condExp_indep_eq hXm.comap_le hm hmeas hind)
  have h2 := condExp_ae_eq_trim_integral_condExpKernel hm (hX.integrable_exp_mul q)
  filter_upwards [h1, h2] with ω h1ω h2ω
  calc mgf X (condExpKernel μ m ω) q = μ[fun ω ↦ exp ((q : ℝ) * X ω) | m] ω := h2ω.symm
    _ = mgf X μ q := h1ω
    _ ≤ exp (c * (q : ℝ) ^ 2 / 2) := hX.mgf_le q

/-! ### The standardized contrast under the null -/

/-- **The standardized paired contrast is standard normal under the null.** Let
$\mu \in \mathbb{R}$ and $v > 0$. Under the paired Gaussian null law
(`pairedGaussianNullLaw μ v`), for every $n \ge 0$ the standardized difference
$D_{n+1} = (Y_{n+1} - X_{n+1})/\sqrt{2v}$ of the $(n+1)$-st pair (`standardizedPairedContrast`)
has the standard normal law $N(0, 1)$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states that, for a fixed value of
$(\mu_0 + \mu_1)/2$, the law of a pair is the family
$f_\theta(w) \propto \phi\big((y - x - \theta)/(\sigma\sqrt{2})\big)$ in $\theta = \mu_1 - \mu_0$,
with null hypothesis $\theta = 0$); the preprint does not state the law of the standardized
difference as such. -/
theorem hasLaw_standardizedPairedContrast (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    HasLaw (standardizedPairedContrast v (n + 1)) (gaussianReal 0 1)
      (pairedGaussianNullLaw μ v) where
  aemeasurable := (measurable_standardizedPairedContrast v (n + 1)).aemeasurable
  map_eq := by
    rw [standardizedPairedContrast_succ_eq_comp,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_eval_pairedGaussianNullLaw μ v n).map_eq,
      map_snd_sub_fst_div_sqrt_gaussianReal_prod μ hv]

/-- **Conditional moment-generating function of the next contrast.** Let $\mu \in \mathbb{R}$,
$v > 0$, $n \ge 0$ and $t \in \mathbb{R}$. Under the paired Gaussian null law
(`pairedGaussianNullLaw μ v`), the conditional expectation of $e^{t D_{n+1}}$, for the
standardized paired contrast $D_{n+1}$ (`standardizedPairedContrast`), given the first $n$ pairs
$\mathcal{F}_n = \sigma(W_1, \ldots, W_n)$ is almost surely the constant $e^{t^2/2}$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states the two-stream normal model
with a known common variance observed as the pairs $W_n$, the filtration generated by the pairs, and
the null hypothesis $\theta = \mu_1 - \mu_0 = 0$); the preprint does not state a conditional
moment-generating function. -/
theorem condExp_exp_mul_standardizedPairedContrast (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ)
    (t : ℝ) :
    (pairedGaussianNullLaw μ v)[fun ω ↦ exp (t * standardizedPairedContrast v (n + 1) ω) |
        observationFiltration (ℝ × ℝ) n] =ᵐ[pairedGaussianNullLaw μ v]
      fun _ ↦ exp (t ^ 2 / 2) := by
  have hX := hasLaw_standardizedPairedContrast μ hv n
  have hmeas : StronglyMeasurable[MeasurableSpace.comap (standardizedPairedContrast v (n + 1))
      inferInstance] (fun ω ↦ exp (t * standardizedPairedContrast v (n + 1) ω)) :=
    (((comap_measurable (standardizedPairedContrast v (n + 1))).const_mul t).exp).stronglyMeasurable
  refine (condExp_indep_eq (measurable_standardizedPairedContrast v (n + 1)).comap_le
    ((observationFiltration (ℝ × ℝ)).le n) hmeas
    (indep_standardizedPairedContrast_observationFiltration μ v n)).trans ?_
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  change mgf (standardizedPairedContrast v (n + 1)) (pairedGaussianNullLaw μ v) t =
    exp (t ^ 2 / 2)
  rw [mgf_gaussianReal hX]
  simp

/-- **The standardized paired contrast is sub-Gaussian under the null.** For $\mu \in \mathbb{R}$,
$v \ge 0$ and $n \ge 0$, under the paired Gaussian null law (`pairedGaussianNullLaw μ v`) the
standardized paired contrast $D_{n+1}$ (`standardizedPairedContrast`) is sub-Gaussian with variance
proxy $1$ (`HasSubgaussianMGF`): $e^{t D_{n+1}}$ is integrable and $E[e^{t D_{n+1}}] \le e^{t^2/2}$
for every real $t$. For $v = 0$ the contrast is $0$, by the convention $a / 0 = 0$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states the two-stream normal model
with a known common variance observed as the pairs $W_n$, and the null hypothesis
$\theta = \mu_1 - \mu_0 = 0$); the preprint does not state a sub-Gaussian bound. -/
theorem hasSubgaussianMGF_standardizedPairedContrast (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    HasSubgaussianMGF (standardizedPairedContrast v (n + 1)) 1 (pairedGaussianNullLaw μ v) := by
  by_cases hv : v = 0
  · subst hv
    have h0 : standardizedPairedContrast 0 (n + 1) = fun _ ↦ 0 := by
      funext ω
      simp
    rw [h0]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · simp
    rw [mgf_const]
    simpa using one_le_exp (by positivity : 0 ≤ t ^ 2 / 2)
  · have hX := hasLaw_standardizedPairedContrast μ hv n
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← mgf_pos_iff, mgf_gaussianReal hX]
      exact exp_pos _
    · exact (mgf_gaussianReal hX t).trans_le (by simp)

/-- **The standardized paired contrast is conditionally sub-Gaussian under the null.** For every
common mean $\mu \in \mathbb{R}$, common variance $v \ge 0$ and $n \ge 0$, under the paired
Gaussian null law (`pairedGaussianNullLaw μ v`) the standardized paired contrast $D_{n+1}$
(`standardizedPairedContrast`) is conditionally sub-Gaussian with variance proxy $1$ given the
first $n$ pairs $\mathcal{F}_n = \sigma(W_1, \ldots, W_n)$ (`observationFiltration (ℝ × ℝ) n`),
in the sense of Mathlib's `HasCondSubgaussianMGF`: $e^{t D_{n+1}}$ is integrable for every $t$
and, for almost every point, the moment-generating function of $D_{n+1}$ under the regular
conditional distribution given $\mathcal{F}_n$ is at most $e^{t^2/2}$ for every real $t$. For
$v = 0$ the contrast is $0$, by the convention $a / 0 = 0$.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always Valid Inference: Continuous
Monitoring of A/B Tests*, Operations Research 70(3) (2022), 1806–1821, DOI 10.1287/opre.2021.2135;
locators refer to the three-author preprint of the same title, R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read at
<https://arxiv.org/html/1512.04922>, Section 6.1 (unpaginated) (states the two-stream normal model
with known common variance observed as pairs, and the null hypothesis $\theta = \mu_1 - \mu_0 = 0$
composite over $(\mu_0 + \mu_1)/2$); the preprint does not state a conditional sub-Gaussian bound.
-/
theorem hasCondSubgaussianMGF_standardizedPairedContrast (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    HasCondSubgaussianMGF (observationFiltration (ℝ × ℝ) n)
      ((observationFiltration (ℝ × ℝ)).le n) (standardizedPairedContrast v (n + 1)) 1
      (pairedGaussianNullLaw μ v) :=
  (hasSubgaussianMGF_standardizedPairedContrast μ v n).hasCondSubgaussianMGF_of_indep _
    (measurable_standardizedPairedContrast v (n + 1))
    (indep_standardizedPairedContrast_observationFiltration μ v n)

end ProbabilityTheory
