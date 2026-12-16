/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.ExponentialMaximum
public import MathlibExt.Probability.Distributions.Gumbel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # The Gumbel limit for exponential sample maxima -/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℝ}

-- Below the moving lower endpoint, the finite-sample CDF is zero, not the binomial power.
private lemma normalized_maximum_cdf (hr : 0 < r) (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (expMeasure r) μ) (n : ℕ+) (x : ℝ) :
    μ.real {ω | r * (⨆ i : Fin (n : ℕ), X i ω) - log (n : ℕ) ≤ x} =
      if -log (n : ℕ) ≤ x then (1 - exp (-x) / (n : ℕ)) ^ (n : ℕ) else 0 := by
  let u := (x + log (n : ℕ)) / r
  have hevent : {ω | r * (⨆ i : Fin (n : ℕ), X i ω) - log (n : ℕ) ≤ x} =
      {ω | (⨆ i : Fin (n : ℕ), X i ω) ≤ u} := by
    ext ω
    change r * _ - _ ≤ x ↔ _ ≤ (x + log (n : ℕ)) / r
    rw [sub_le_iff_le_add, le_div_iff₀ hr, mul_comm r]
  have hsupport : 0 ≤ u ↔ -log (n : ℕ) ≤ x := by
    change 0 ≤ (x + log (n : ℕ)) / r ↔ _
    rw [le_div_iff₀ hr, zero_mul]
    constructor <;> intro h <;> linarith
  have hi := hind.precomp (Fin.val_injective (n := (n : ℕ)))
  have := isProbabilityMeasure_expMeasure hr
  have hsingle (i : Fin (n : ℕ)) : μ.real {ω | X i ω ≤ u} =
      if 0 ≤ u then 1 - exp (-(r * u)) else 0 := by
    rw [(hX i).measureReal_eq (p := fun y ↦ y ≤ u) measurableSet_Iic]
    exact (cdf_eq_real _ _).symm.trans (cdf_expMeasure_eq hr u)
  have hfactor : exp (-(r * u)) = exp (-x) / (n : ℕ) := by
    rw [show r * u = x + log (n : ℕ) from mul_div_cancel₀ _ hr.ne', neg_add_rev, add_comm,
      exp_add, exp_neg (log _), exp_log (by exact_mod_cast n.pos), div_eq_mul_inv]
  rw [hevent, hi.measureReal_iSup_le u]
  simp_rw [hsingle, hfactor, hsupport]
  split <;> simp [n.pos.ne']

/-- **Gumbel limit of exponential sample maxima.** Let $X_1,X_2,\ldots$ be mutually independent
exponential random variables with common rate $\lambda>0$. For each positive integer $n$, write
$M_n=\max_{1\le i\le n}X_i$. For every real $x$ the probability that
$\lambda M_n-\log n\le x$ tends to $\exp(-\exp(-x))$ as $n\to\infty$.

Sources:
- QRM Tutorial, *Extreme value theory*,
  [§5.1.1, Example 5.4](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=8).
- R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008),
  [slide 7, example 2](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=4),
  for unit rate. -/
theorem tendsto_measureReal_exponential_maximum (hr : 0 < r) (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (expMeasure r) μ) (x : ℝ) :
    Tendsto (fun n : ℕ+ ↦ μ.real {ω | r * (⨆ i : Fin (n : ℕ), X i ω) - log (n : ℕ) ≤ x})
      atTop (𝓝 (gumbelCDF 0 1 x)) := by
  have hn : Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlim := (tendsto_one_add_div_pow_exp (-exp (-x))).comp tendsto_PNat_val_atTop_atTop
  simp only [gumbelCDF, sub_zero, div_one]
  refine hlim.congr' ?_
  filter_upwards [(tendsto_log_atTop.comp hn).eventually_ge_atTop (-x)] with n hcut
  have hx : -log (n : ℕ) ≤ x := by change -x ≤ log (n : ℕ) at hcut; linarith
  rw [normalized_maximum_cdf hr hind hX, ite_eq_left hx]
  simp [sub_eq_add_neg, neg_div]

end ProbabilityTheory
