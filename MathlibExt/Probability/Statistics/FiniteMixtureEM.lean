/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.FiniteDist
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalities

/-!
# EM for finite mixtures with nonnegative component weights

Observations `i` range over a finite type `ι` and components `j` over a finite type `κ`. A
nonnegative weight `w i j` is the contribution of component `j` to observation `i`, and the
observed-data likelihood is `∏ i, ∑ j, w i j`. The weights need not sum to one over `j`, and a
weight may be `0`: a component may contribute nothing to an observation. The E-step replaces the
latent membership of observation `i` by its responsibilities `w i j / ∑ k, w i k`. For a
categorical parameter with pseudo-counts, the M-step normalizes the expected counts plus
pseudo-counts.

## Main definitions

* `responsibility w i j`: the E-step weight `w i j / ∑ k, w i k`, which is `0` when the row sum
  `∑ k, w i k` is `0`.
* `proportions A j`: the normalized vector `A j / ∑ k, A k`, which is `0` when `∑ k, A k = 0`.

## Main results

* `responsibility_nonneg`: for nonnegative weights the responsibilities are nonnegative.
  `sum_responsibility`: for an observation whose row sum is nonzero they sum to one.
  `responsibility_eq_one`: if only the weight of `j` is nonzero, the responsibility of `j` is
  one. `responsibility_of_eq_const_mul`: if `w i j = c * v j` for every `j` with `c ≠ 0`, the
  responsibilities of observation `i` are `v j / ∑ k, v k`.
* `isDist_proportions`: for nonnegative `A` with positive total, `proportions A` is a probability
  vector. `prod_rpow_le_prod_proportions_rpow` (**Gibbs' inequality, product form**): for
  nonnegative `A` and every probability vector `p`, `∏ j, p j ^ A j ≤ ∏ j, proportions A j ^ A j`.
  `sum_mul_log_le_sum_mul_log_proportions`: its logarithmic form
  `∑ j, A j * log (p j) ≤ ∑ j, A j * log (proportions A j)`, for nonnegative `A` and a
  probability vector `p` with `p j > 0` wherever `A j > 0`.
* `prod_prod_rpow_responsibility_pos`: for nonnegative weights,
  `∏ i, ∏ j, w i j ^ responsibility w i j > 0`. `prod_sum_mul_prod_prod_rpow_le`
  (**EM minorization**): for nonnegative weights `w` and `w'`,
  `(∏ i, ∑ j, w i j) * ∏ i, ∏ j, w' i j ^ r i j ≤ (∏ i, ∑ j, w' i j) * ∏ i, ∏ j, w i j ^ r i j`
  with `r = responsibility w`.
  `prod_sum_mul_le_of_surrogate_le` (**EM ascent**): for nonnegative weights `w`, `w'` and
  `P' ≥ 0`, if the surrogate `(∏ i, ∏ j, w' i j ^ r i j) * P'` is at least its value
  `(∏ i, ∏ j, w i j ^ r i j) * P` at `w`, then the penalized likelihood does not decrease:
  `(∏ i, ∑ j, w i j) * P ≤ (∏ i, ∑ j, w' i j) * P'`.

Products of real powers are used instead of logarithms, so that a zero weight, a zero row sum or
a zero coordinate of a probability vector needs no special case: `0 ^ 0 = 1` and `0 ^ a = 0` for
`a > 0`. Probability vectors are `MathlibExt.Probability.FiniteDist.IsDist`.

## References

* M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
  estimation of transposable element expression*, PLoS Computational Biology 15 (2019) e1006453,
  <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
  and "Parameter estimation and fragment reassignment by EM": the E-step and M-step displays, the
  instance of these definitions in `Domains/Biology/Transcriptomics/FragmentReassignment.lean`.
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteDist

namespace ProbabilityTheory.FiniteMixtureEM

variable {ι κ : Type*}

/-- **Responsibilities of a nonnegative finite mixture.** For weights `w : ι → κ → ℝ` over a
finite type `κ`, the responsibility of component `j` for observation `i` is
$$r_{ij} = \frac{w_{ij}}{\sum_{k} w_{ik}}.$$
When the row sum `∑ k, w i k` is `0`, Lean's convention `x / 0 = 0` makes it `0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display for `E[x_ij]`. -/
noncomputable def responsibility [Fintype κ] (w : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  w i j / ∑ k, w i k

/-- **Normalized proportions.** For `A : κ → ℝ` over a finite type `κ`,
$$\operatorname{proportions}(A)_j = \frac{A_j}{\sum_k A_k}.$$
When `∑ k, A k = 0`, Lean's convention `x / 0 = 0` makes every coordinate `0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for the MAP estimates of `π` and `θ`. -/
noncomputable def proportions [Fintype κ] (A : κ → ℝ) (j : κ) : ℝ :=
  A j / ∑ k, A k

/-- **Nonnegativity of responsibilities.** If every weight `w i j` is nonnegative, then every
responsibility `responsibility w i j` is nonnegative.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display. -/
theorem responsibility_nonneg [Fintype κ] {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) (i : ι)
    (j : κ) : 0 ≤ responsibility w i j :=
  div_nonneg (hw i j) (sum_nonneg fun k _ => hw i k)

/-- **Responsibilities sum to one.** If the row sum `∑ k, w i k` of observation `i` is nonzero,
then `∑ j, responsibility w i j = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(`∑_j x_ij = 1`) and "Parameter estimation and fragment reassignment by EM", E-step display. -/
theorem sum_responsibility [Fintype κ] (w : ι → κ → ℝ) {i : ι} (hi : ∑ k, w i k ≠ 0) :
    ∑ j, responsibility w i j = 1 := by
  simp only [responsibility]
  rw [← sum_div, div_self hi]

/-- **Responsibility of a single contributing component.** If `w i j ≠ 0` and `w i k = 0` for
every `k ≠ j`, then `responsibility w i j = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display. -/
theorem responsibility_eq_one [Fintype κ] (w : ι → κ → ℝ) {i : ι} {j : κ} (hj : w i j ≠ 0)
    (h0 : ∀ k, k ≠ j → w i k = 0) : responsibility w i j = 1 := by
  have hsum : ∑ k, w i k = w i j :=
    sum_eq_single j (fun k _ hk => h0 k hk) (fun h => absurd (mem_univ j) h)
  rw [responsibility, hsum, div_self hj]

/-- **Responsibilities of proportional weights.** If `c ≠ 0` and `w i j = c * v j` for every
`j`, then `responsibility w i j = v j / ∑ k, v k` for every `j`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display. -/
theorem responsibility_of_eq_const_mul [Fintype κ] (w : ι → κ → ℝ) (v : κ → ℝ) {i : ι} {c : ℝ}
    (hc : c ≠ 0) (h : ∀ j, w i j = c * v j) (j : κ) :
    responsibility w i j = v j / ∑ k, v k := by
  simp only [responsibility, h, ← mul_sum]
  exact mul_div_mul_left _ _ hc

/-- **Normalized proportions form a probability vector.** If `A j ≥ 0` for every `j` and
`∑ j, A j > 0`, then `proportions A` is a probability vector.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display. -/
theorem isDist_proportions [Fintype κ] {A : κ → ℝ} (hA : ∀ j, 0 ≤ A j) (hpos : 0 < ∑ j, A j) :
    IsDist (proportions A) := by
  refine ⟨fun j => div_nonneg (hA j) hpos.le, ?_⟩
  simp only [proportions]
  rw [← sum_div, div_self hpos.ne']

private theorem rpow_self_pos {x : ℝ} (a : ℝ) (h : 0 < a → 0 < x) (ha : 0 ≤ a) :
    0 < x ^ a := by
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, Real.rpow_zero]
    exact one_pos
  · exact Real.rpow_pos_of_pos (h h0) a

private theorem prod_rpow_comm (s : Finset κ) (f : κ → ℝ) (hf : ∀ j ∈ s, 0 ≤ f j) (r : ℝ) :
    (∏ j ∈ s, f j) ^ r = ∏ j ∈ s, f j ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (prod_nonneg fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

/-- **Gibbs' inequality, product form.** If `A j ≥ 0` for every `j` and `p` is a probability
vector, then
$$\prod_j p_j^{A_j} \le \prod_j \operatorname{proportions}(A)_j^{A_j}.$$
Real powers follow Lean's convention `0 ^ 0 = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for the MAP estimates. -/
theorem prod_rpow_le_prod_proportions_rpow [Fintype κ] {A p : κ → ℝ} (hA : ∀ j, 0 ≤ A j)
    (hp : IsDist p) : ∏ j, p j ^ A j ≤ ∏ j, proportions A j ^ A j := by
  rcases (sum_nonneg fun j (_ : j ∈ univ) => hA j).eq_or_lt with h0 | hpos
  · have hz : ∀ j, A j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun j _ => hA j).1 h0.symm j (mem_univ j)
    simp [hz]
  set W := ∑ j, A j with hW
  have hv : ∀ j, 0 ≤ proportions A j := fun j => div_nonneg (hA j) hpos.le
  have hv1 : ∑ j, proportions A j = 1 := (isDist_proportions hA hpos).2
  have hvv : ∀ j, 0 < proportions A j ^ proportions A j := fun j =>
    rpow_self_pos _ (fun h => h) (hv j)
  have hsum : ∑ j, proportions A j * (p j / proportions A j) ≤ 1 := by
    calc ∑ j, proportions A j * (p j / proportions A j) ≤ ∑ j, p j := by
          refine sum_le_sum fun j _ => ?_
          rcases (hv j).eq_or_lt with h | h
          · rw [← h, zero_mul]
            exact hp.1 j
          · rw [mul_div_cancel₀ _ h.ne']
      _ = 1 := hp.2
  have hamgm : ∏ j, (p j / proportions A j) ^ proportions A j
      ≤ ∑ j, proportions A j * (p j / proportions A j) :=
    Real.geom_mean_le_arith_mean_weighted univ _ _ (fun j _ => hv j) hv1
      (fun j _ => div_nonneg (hp.1 j) (hv j))
  have hdiv : ∏ j, (p j / proportions A j) ^ proportions A j
      = (∏ j, p j ^ proportions A j) / ∏ j, proportions A j ^ proportions A j := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ => Real.div_rpow (hp.1 j) (hv j) _
  have hle := hamgm.trans hsum
  rw [hdiv, div_le_one (prod_pos fun j _ => hvv j)] at hle
  have hpow : ∀ q : κ → ℝ, (∀ j, 0 ≤ q j) →
      ∏ j, q j ^ A j = (∏ j, q j ^ proportions A j) ^ W := by
    intro q hq
    rw [prod_rpow_comm _ _ (fun j _ => Real.rpow_nonneg (hq j) _)]
    refine prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_mul (hq j), proportions, ← hW, div_mul_cancel₀ _ hpos.ne']
  rw [hpow p hp.1, hpow _ hv]
  exact Real.rpow_le_rpow (prod_nonneg fun j _ => Real.rpow_nonneg (hp.1 j) _) hle hpos.le

private theorem log_rpow_eq {x a : ℝ} (h : 0 < x ∨ a = 0) :
    Real.log (x ^ a) = a * Real.log x := by
  rcases h with h | rfl
  · exact Real.log_rpow h a
  · simp

/-- **Gibbs' inequality, logarithmic form.** If `A j ≥ 0` for every `j`, `p` is a probability
vector and `p j > 0` whenever `A j > 0`, then
$$\sum_j A_j \log p_j \le \sum_j A_j \log \operatorname{proportions}(A)_j.$$

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for the MAP estimates. -/
theorem sum_mul_log_le_sum_mul_log_proportions [Fintype κ] {A p : κ → ℝ} (hA : ∀ j, 0 ≤ A j)
    (hp : IsDist p) (hpos : ∀ j, 0 < A j → 0 < p j) :
    ∑ j, A j * Real.log (p j) ≤ ∑ j, A j * Real.log (proportions A j) := by
  have hv : ∀ j, 0 ≤ proportions A j := fun j =>
    div_nonneg (hA j) (sum_nonneg fun k _ => hA k)
  have hvpos : ∀ j, 0 < A j → 0 < proportions A j := fun j h =>
    div_pos h (h.trans_le (single_le_sum (fun k _ => hA k) (mem_univ j)))
  have hp' : ∀ j, 0 < p j ^ A j := fun j => rpow_self_pos _ (hpos j) (hA j)
  have hv' : ∀ j, 0 < proportions A j ^ A j := fun j => rpow_self_pos _ (hvpos j) (hA j)
  have hor : ∀ (x : κ → ℝ), (∀ j, 0 < A j → 0 < x j) → ∀ j, 0 < x j ∨ A j = 0 := by
    intro x hx j
    rcases (hA j).eq_or_lt with h | h
    · exact Or.inr h.symm
    · exact Or.inl (hx j h)
  calc ∑ j, A j * Real.log (p j) = ∑ j, Real.log (p j ^ A j) :=
        sum_congr rfl fun j _ => (log_rpow_eq (hor p hpos j)).symm
    _ = Real.log (∏ j, p j ^ A j) := (Real.log_prod (fun j _ => (hp' j).ne')).symm
    _ ≤ Real.log (∏ j, proportions A j ^ A j) :=
        Real.log_le_log (prod_pos fun j _ => hp' j) (prod_rpow_le_prod_proportions_rpow hA hp)
    _ = ∑ j, Real.log (proportions A j ^ A j) := Real.log_prod (fun j _ => (hv' j).ne')
    _ = ∑ j, A j * Real.log (proportions A j) :=
        sum_congr rfl fun j _ => log_rpow_eq (hor _ hvpos j)

/-- **Positivity of the responsibility-weighted geometric product.** If every weight `w i j` is
nonnegative, then `∏ i, ∏ j, w i j ^ responsibility w i j > 0`, with Lean's convention
`0 ^ 0 = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display. -/
theorem prod_prod_rpow_responsibility_pos [Fintype ι] [Fintype κ] {w : ι → κ → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) : 0 < ∏ i, ∏ j, w i j ^ responsibility w i j :=
  prod_pos fun i _ => prod_pos fun j _ => by
    rcases (hw i j).eq_or_lt with h | h
    · rw [responsibility, ← h, zero_div, Real.rpow_zero]
      exact one_pos
    · exact Real.rpow_pos_of_pos h _

private theorem sum_mul_prod_rpow_le [Fintype κ] {u u' : κ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hu' : ∀ j, 0 ≤ u' j) :
    (∑ j, u j) * ∏ j, u' j ^ (u j / ∑ k, u k)
      ≤ (∑ j, u' j) * ∏ j, u j ^ (u j / ∑ k, u k) := by
  rcases (sum_nonneg fun j (_ : j ∈ univ) => hu j).eq_or_lt with h0 | hS
  · rw [← h0, zero_mul]
    exact mul_nonneg (sum_nonneg fun j _ => hu' j)
      (prod_nonneg fun j _ => Real.rpow_nonneg (hu j) _)
  set S := ∑ k, u k with hSdef
  have hr : ∀ j, 0 ≤ u j / S := fun j => div_nonneg (hu j) hS.le
  have hr1 : ∑ j, u j / S = 1 := by rw [← sum_div, div_self hS.ne']
  have hG : ∀ j, 0 < u j ^ (u j / S) := fun j =>
    rpow_self_pos _ (fun h => by
      rcases (hu j).eq_or_lt with h' | h'
      · rw [← h', zero_div] at h
        exact absurd h (lt_irrefl 0)
      · exact h') (hr j)
  have hamgm : ∏ j, (u' j / u j) ^ (u j / S) ≤ ∑ j, u j / S * (u' j / u j) :=
    Real.geom_mean_le_arith_mean_weighted univ _ _ (fun j _ => hr j) hr1
      (fun j _ => div_nonneg (hu' j) (hu j))
  have hsum : ∑ j, u j / S * (u' j / u j) ≤ (∑ j, u' j) / S := by
    rw [sum_div]
    refine sum_le_sum fun j _ => ?_
    rcases (hu j).eq_or_lt with h | h
    · rw [← h, zero_div, zero_mul]
      exact div_nonneg (hu' j) hS.le
    · exact le_of_eq (by field_simp)
  have hdiv : ∏ j, (u' j / u j) ^ (u j / S)
      = (∏ j, u' j ^ (u j / S)) / ∏ j, u j ^ (u j / S) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ => Real.div_rpow (hu' j) (hu j) _
  have hle := hamgm.trans hsum
  rw [hdiv, div_le_div_iff₀ (prod_pos fun j _ => hG j) hS] at hle
  linarith

/-- **EM minorization for nonnegative finite mixtures.** If `w i j ≥ 0` and `w' i j ≥ 0` for
every `i` and `j`, then, with `r = responsibility w`,
$$\Bigl(\prod_i \sum_j w_{ij}\Bigr) \prod_{i,j} {w'_{ij}}^{r_{ij}}
  \le \Bigl(\prod_i \sum_j w'_{ij}\Bigr) \prod_{i,j} w_{ij}^{r_{ij}}.$$

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(complete-data likelihood) and "Parameter estimation and fragment reassignment by EM" (E-step
display). -/
theorem prod_sum_mul_prod_prod_rpow_le [Fintype ι] [Fintype κ] {w w' : ι → κ → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, 0 ≤ w' i j) :
    (∏ i, ∑ j, w i j) * ∏ i, ∏ j, w' i j ^ responsibility w i j
      ≤ (∏ i, ∑ j, w' i j) * ∏ i, ∏ j, w i j ^ responsibility w i j := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (sum_nonneg fun j _ => hw i j)
    (prod_nonneg fun j _ => Real.rpow_nonneg (hw' i j) _))
    fun i _ => sum_mul_prod_rpow_le (hw i) (hw' i)

/-- **EM ascent for nonnegative finite mixtures.** Let `w i j ≥ 0` and `w' i j ≥ 0` for every
`i` and `j`, let `P` be a real number and `P' ≥ 0`, and write `r = responsibility w`. If the
surrogate does not decrease,
$$\Bigl(\prod_{i,j} w_{ij}^{r_{ij}}\Bigr) P \le \Bigl(\prod_{i,j} {w'_{ij}}^{r_{ij}}\Bigr) P',$$
then the penalized likelihood does not decrease:
$$\Bigl(\prod_i \sum_j w_{ij}\Bigr) P \le \Bigl(\prod_i \sum_j w'_{ij}\Bigr) P'.$$

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM" (the EM iteration of the E-step and M-step displays). -/
theorem prod_sum_mul_le_of_surrogate_le [Fintype ι] [Fintype κ] {w w' : ι → κ → ℝ} {P P' : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, 0 ≤ w' i j) (hP' : 0 ≤ P')
    (h : (∏ i, ∏ j, w i j ^ responsibility w i j) * P
      ≤ (∏ i, ∏ j, w' i j ^ responsibility w i j) * P') :
    (∏ i, ∑ j, w i j) * P ≤ (∏ i, ∑ j, w' i j) * P' := by
  have hG := prod_prod_rpow_responsibility_pos hw
  have hL : 0 ≤ ∏ i, ∑ j, w i j := prod_nonneg fun i _ => sum_nonneg fun j _ => hw i j
  have hmin := prod_sum_mul_prod_prod_rpow_le hw hw'
  refine le_of_mul_le_mul_left ?_ hG
  calc (∏ i, ∏ j, w i j ^ responsibility w i j) * ((∏ i, ∑ j, w i j) * P)
      = (∏ i, ∑ j, w i j) * ((∏ i, ∏ j, w i j ^ responsibility w i j) * P) := by ring
    _ ≤ (∏ i, ∑ j, w i j) * ((∏ i, ∏ j, w' i j ^ responsibility w i j) * P') :=
        mul_le_mul_of_nonneg_left h hL
    _ = ((∏ i, ∑ j, w i j) * ∏ i, ∏ j, w' i j ^ responsibility w i j) * P' := by ring
    _ ≤ ((∏ i, ∑ j, w' i j) * ∏ i, ∏ j, w i j ^ responsibility w i j) * P' :=
        mul_le_mul_of_nonneg_right hmin hP'
    _ = (∏ i, ∏ j, w i j ^ responsibility w i j) * ((∏ i, ∑ j, w' i j) * P') := by ring

end ProbabilityTheory.FiniteMixtureEM
