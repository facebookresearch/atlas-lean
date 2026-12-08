/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.SpecialFunctions.InvOneSubPow
import MathlibExt.Probability.Distributions.NegativeBinomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Expected abnormal-protein load under error-prone protein synthesis

A cell has `K` genes. Gene `i` encodes `n i` amino acids, and `y i` functional copies of its
protein are needed. Each codon is synthesized wrongly, making the protein nonfunctional, with
probability `u ∈ (0, 1)`, independently, so a protein of gene `i` is functional with probability
`(1 - u) ^ n i`. The number of nonfunctional proteins made before the `y i`-th functional one has
the negative binomial law `negBinomialPMF (y i) ((1 - u) ^ n i)`, the law of the number of
failures before the `y i`-th success (`ProbabilityTheory.measureReal_sum_eq_negBinomialPMF`).

The expected number of amino acids spent on abnormal proteins is
`x̄(u) = ∑ i, n i * E x_i` (`abnormalLoad`). For `0 < u < 1`:

* `E x_i = y_i (1 - (1 - u)^{n_i}) / (1 - u)^{n_i}` and
  `x̄(u) = ∑ i, n_i y_i ((1 - u)^{-n_i} - 1)`;
* `x̄(u) ≥ u ∑ i, n_i² y_i`, and `x̄(u) = u ∑ i, n_i² y_i + O(u²)` as `u → 0⁺`;
* `x̄` is monotone and convex on `(0, 1)`; if some gene has `n i ≠ 0` and `y i ≠ 0`, it is strictly
  increasing and tends to `+∞` as `u → 1⁻`.

## Main definitions

* `abnormalLoad`: the expected number of amino acids spent on abnormal proteins.

## Main results

* `abnormalLoad_closed_form_and_shape`: the statements above.

## Implementation notes

The mean of the negative binomial law is `ProbabilityTheory.hasSum_mul_negBinomialPMF`, the
mean-parametrized `ProbabilityTheory.hasSum_mul_negBinomialReal` in the success-probability
parametrization. The properties of `x̄` follow from those of `u ↦ (1 - u)⁻ⁿ`
(`MathlibExt/Analysis/SpecialFunctions/InvOneSubPow.lean`) on the closed form.

## References

* M. Willensdorfer, R. Bürger and M. A. Nowak, *Phenotypic mutation rates and the abundance of
  abnormal proteins in yeast*, PLoS Comput. Biol. 3 (2007) e203 (the published version, read on
  the journal's site and on PubMed Central, PMC2082502), Results, pp. 2059–2062.
-/

@[expose] public section

open Filter Topology Set Asymptotics ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.AbnormalProteinLoad

/-- **Expected amino acids spent on abnormal proteins.** For $K$ genes, where gene $i$ has $n_i$
codons and $y_i$ functional copies of its protein are needed, and a real number $u$,

$$\bar x(u) = \sum_{i} n_i \sum_{k \ge 0} k \, \mathrm{NB}\big(k; y_i, (1 - u)^{n_i}\big),$$

where $\mathrm{NB}(k; r, p) = \frac{r^{(k)}}{k!} p^r (1 - p)^k$, with the rising factorial
$r^{(k)}$, is the negative binomial mass of $k$ with shape $r$ and success probability $p$, and an
inner series that does not converge is read as $0$. For $0 < u < 1$, $\bar x(u)$ is called the
expected number of amino acids spent on abnormal proteins at the phenotypic mutation rate $u$, and
the inner series the mean number of nonfunctional proteins of gene $i$.

The source's version: Willensdorfer, Bürger and Nowak define $\bar x = \sum_i n_i \bar x_i$, with
$\bar x_i$ the expected value of the number $x_i$ of nonfunctional proteins of gene $i$, which
follows the negative binomial distribution $\mathrm{NB}(y_i, 1 - u_i)$ with
$u_i = 1 - (1 - u)^{n_i}$, for a phenotypic mutation rate $u > 0$.

Source: M. Willensdorfer, R. Bürger and M. A. Nowak, *Phenotypic mutation rates and the abundance
of abnormal proteins in yeast*, PLoS Comput. Biol. 3 (2007) e203 (the published version, read on
the journal's site and on PubMed Central, PMC2082502), Results: "The Model" (p. 2060) for $u$ and
$u_i$, and "Evolving Mutation Rates" (p. 2061) for the negative binomial law of $x_i$ and
Equation (7). -/
noncomputable def abnormalLoad {K : ℕ} (n y : Fin K → ℕ) (u : ℝ) : ℝ :=
  ∑ i, (n i : ℝ) * ∑' k : ℕ, (k : ℝ) * negBinomialPMF (y i) ((1 - u) ^ n i) k

variable {K : ℕ} (n y : Fin K → ℕ)

-- The closed form `∑ i, n_i y_i ((1 - u)^{-n_i} - 1)`.
private noncomputable def closedForm (u : ℝ) : ℝ :=
  ∑ i, (n i : ℝ) * y i * (((1 - u) ^ n i)⁻¹ - 1)

-- For `0 < u < 1`, the mean of gene `i`'s negative binomial law.
private theorem hasSum_mean {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (i : Fin K) :
    HasSum (fun k : ℕ => (k : ℝ) * negBinomialPMF (y i) ((1 - u) ^ n i) k)
      (y i * (1 - (1 - u) ^ n i) / (1 - u) ^ n i) :=
  hasSum_mul_negBinomialPMF (Nat.cast_nonneg _) (pow_pos (by linarith [hu.2]) _)
    (pow_le_one₀ (by linarith [hu.2]) (by linarith [hu.1]))

private theorem abnormalLoad_eq_closedForm {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    abnormalLoad n y u = closedForm n y u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq : (1 - u) ^ n i ≠ 0 := (pow_pos (by linarith [hu.2]) _).ne'
  rw [(hasSum_mean n y hu i).tsum_eq]
  field_simp

private theorem eqOn_closedForm : EqOn (abnormalLoad n y) (closedForm n y) (Ioo 0 1) :=
  fun _ hu => abnormalLoad_eq_closedForm n y hu

-- Each term of the closed form is at least its linear part, for `u < 1`.
private theorem term_ge {u : ℝ} (hu : u < 1) (i : Fin K) :
    u * ((n i : ℝ) ^ 2 * y i) ≤ (n i : ℝ) * y i * (((1 - u) ^ n i)⁻¹ - 1) := by
  have h := one_add_mul_le_inv_one_sub_pow (n i) hu
  have hc : (0 : ℝ) ≤ n i * y i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hc]

private theorem closedForm_sub_isBigO :
    (fun u => closedForm n y u - u * ∑ i, (n i : ℝ) ^ 2 * y i) =O[𝓝 0] fun u => u ^ 2 := by
  have h : (fun u => closedForm n y u - u * ∑ i, (n i : ℝ) ^ 2 * y i) =
      fun u => ∑ i, (n i : ℝ) * y i * (((1 - u) ^ n i)⁻¹ - 1 - n i * u) := by
    funext u
    simp only [closedForm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h]
  exact IsBigO.fun_sum fun i _ => (isBigO_inv_one_sub_pow_sub_one_sub_mul (n i)).const_mul_left _

private theorem monotoneOn_closedForm : MonotoneOn (closedForm n y) (Iio 1) := by
  intro a ha b hb hab
  refine Finset.sum_le_sum fun i _ => ?_
  have h := monotoneOn_inv_one_sub_pow (n i) ha hb hab
  have hc : (0 : ℝ) ≤ n i * y i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hc]

private theorem strictMonoOn_closedForm {j : Fin K} (hj : n j ≠ 0 ∧ y j ≠ 0) :
    StrictMonoOn (closedForm n y) (Iio 1) := by
  intro a ha b hb hab
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · have h := monotoneOn_inv_one_sub_pow (n i) ha hb hab.le
    have hc : (0 : ℝ) ≤ n i * y i := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hc]
  · have h := strictMonoOn_inv_one_sub_pow hj.1 ha hb hab
    have hc : (0 : ℝ) < n j * y j := by
      have h1 : (0 : ℝ) < n j := by exact_mod_cast Nat.pos_of_ne_zero hj.1
      have h2 : (0 : ℝ) < y j := by exact_mod_cast Nat.pos_of_ne_zero hj.2
      positivity
    nlinarith [mul_lt_mul_of_pos_left h hc]

private theorem convexOn_closedForm : ConvexOn ℝ (Iio 1) (closedForm n y) := by
  refine ⟨convex_Iio 1, fun x hx y' hy a b ha hb hab => ?_⟩
  simp only [closedForm, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (convexOn_inv_one_sub_pow (n i)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  have hc : (0 : ℝ) ≤ n i * y i := by positivity
  have := mul_le_mul_of_nonneg_left h hc
  linear_combination this + (n i * y i : ℝ) * hab

private theorem tendsto_closedForm {j : Fin K} (hj : n j ≠ 0 ∧ y j ≠ 0) :
    Tendsto (closedForm n y) (𝓝[<] 1) atTop := by
  have hc : (0 : ℝ) < n j * y j := by
    have h1 : (0 : ℝ) < n j := by exact_mod_cast Nat.pos_of_ne_zero hj.1
    have h2 : (0 : ℝ) < y j := by exact_mod_cast Nat.pos_of_ne_zero hj.2
    positivity
  have hj' : Tendsto (fun u : ℝ => (n j : ℝ) * y j * (((1 - u) ^ n j)⁻¹ - 1)) (𝓝[<] 1) atTop :=
    (tendsto_atTop_add_const_right _ (-1) (tendsto_inv_one_sub_pow_nhdsLT_one hj.1)).const_mul_atTop
      hc
  refine tendsto_atTop_mono' _ ?_ hj'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
  rw [closedForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
  have h := term_ge n y hu.2 i
  have : 0 ≤ u * ((n i : ℝ) ^ 2 * y i) := mul_nonneg hu.1.le (by positivity)
  linarith

/-- **Mean, closed form and shape of the abnormal-protein load.** Let $K$ genes be given, gene $i$
with $n_i$ codons and $y_i$ functional copies needed, and let $\bar x$ be the expected number of
amino acids spent on abnormal proteins. For $0 < u < 1$, the negative binomial masses
$\mathrm{NB}(k; y_i, q_i)$ with $q_i = (1 - u)^{n_i}$ have mean

$$\sum_{k \ge 0} k \, \mathrm{NB}(k; y_i, q_i) = \frac{y_i (1 - q_i)}{q_i},$$

and

$$\bar x(u) = \sum_i n_i y_i \big[(1 - u)^{-n_i} - 1\big] \ge u \sum_i n_i^2 y_i.$$

As $u \to 0$ from above, $\bar x(u) - u \sum_i n_i^2 y_i = O(u^2)$. The function $\bar x$ is
monotone and convex on $(0, 1)$. If some gene has $n_i \ne 0$ and $y_i \ne 0$, then $\bar x$ is
strictly increasing on $(0, 1)$ and $\bar x(u) \to +\infty$ as $u \to 1$ from below.

The source's version: Willensdorfer, Bürger and Nowak give the mean $\bar x_i = y_i u_i / (1 - u_i)$
of $x_i$ with $u_i = 1 - (1 - u)^{n_i}$ and Equation (7) for a phenotypic mutation rate $u > 0$,
and the approximation $\bar x \approx u \sum_i n_i^2 y_i$ for $u n_i < 1$ (Equation (8)).

Source: M. Willensdorfer, R. Bürger and M. A. Nowak, *Phenotypic mutation rates and the abundance
of abnormal proteins in yeast*, PLoS Comput. Biol. 3 (2007) e203 (the published version, read on
the journal's site and on PubMed Central, PMC2082502), Results, "Evolving Mutation Rates"
(p. 2061): the mean of $x_i$ and Equations (7) and (8). The lower bound, the $O(u^2)$ error, the
monotonicity, the convexity and the limit at $u = 1$ are derived here. -/
theorem abnormalLoad_closed_form_and_shape :
    (∀ u ∈ Ioo (0 : ℝ) 1, ∀ i,
      HasSum (fun k : ℕ => (k : ℝ) * negBinomialPMF (y i) ((1 - u) ^ n i) k)
        (y i * (1 - (1 - u) ^ n i) / (1 - u) ^ n i)) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, abnormalLoad n y u = ∑ i, (n i : ℝ) * y i * (((1 - u) ^ n i)⁻¹ - 1)) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, u * ∑ i, (n i : ℝ) ^ 2 * y i ≤ abnormalLoad n y u) ∧
    ((fun u => abnormalLoad n y u - u * ∑ i, (n i : ℝ) ^ 2 * y i) =O[𝓝[>] 0] fun u => u ^ 2) ∧
    MonotoneOn (abnormalLoad n y) (Ioo 0 1) ∧ ConvexOn ℝ (Ioo 0 1) (abnormalLoad n y) ∧
    ((∃ i, n i ≠ 0 ∧ y i ≠ 0) →
      StrictMonoOn (abnormalLoad n y) (Ioo 0 1) ∧ Tendsto (abnormalLoad n y) (𝓝[<] 1) atTop) := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Iio 1 := Ioo_subset_Iio_self
  refine ⟨fun u hu i => hasSum_mean n y hu i, fun u hu => abnormalLoad_eq_closedForm n y hu,
    fun u hu => ?_, ?_, ((monotoneOn_closedForm n y).mono hsub).congr (eqOn_closedForm n y).symm,
    ((convexOn_closedForm n y).subset hsub (convex_Ioo 0 1)).congr (eqOn_closedForm n y).symm,
    fun ⟨j, hj⟩ => ⟨((strictMonoOn_closedForm n y hj).mono hsub).congr
      (eqOn_closedForm n y).symm, ?_⟩⟩
  · rw [abnormalLoad_eq_closedForm n y hu, closedForm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => term_ge n y hu.2 i
  · refine ((closedForm_sub_isBigO n y).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    rw [abnormalLoad_eq_closedForm n y hu]
  · refine (tendsto_closedForm n y hj).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
    rw [abnormalLoad_eq_closedForm n y hu]

end Domains.Biology.PopulationGenetics.AbnormalProteinLoad
