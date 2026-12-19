/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Correlation order in a compound Poisson spike population

One independent Poisson count is shared by all neurons in each nonempty group. We compute the
log moment-generating function of the resulting bin counts under the product Poisson law, then
differentiate it. A mixed derivative counts a group exactly when it contains every coordinate
being differentiated, regardless of repetitions. Derivatives along the diagonal instead count a
group with its size raised to the order of differentiation.

The real log moment-generating function is used at the origin: its derivatives give the cumulants
whose characteristic-function expansion uses powers of the imaginary unit in the source.
-/

@[expose] public section

namespace Neuroscience.CompoundPoisson

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

noncomputable section

/-- A coincidence group for a population of `N` neurons is a nonempty subset of `Fin N`.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), Appendix A,
proof of Theorem 1, https://doi.org/10.1007/s10827-009-0195-x. -/
abbrev Group (N : ℕ) := {M : Finset (Fin N) // M.Nonempty}

variable {N : ℕ}

/-- For nonnegative group rates `r`, bin width `h ≥ 0` and real arguments `u`, the joint log
moment-generating function is `log E[exp(∑ M, Y_M ∑ i ∈ M, u_i)]`. The `Y_M` are independent
Poisson counts of means `h r_M`; a count from `M` contributes one spike to each member of `M`.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), Appendix A,
Eqs. (18), (21)–(22), https://doi.org/10.1007/s10827-009-0195-x (real arguments here). -/
def countCGF (r : Group N → ℝ≥0) (h : ℝ≥0) (u : Fin N → ℝ) : ℝ :=
  Real.log (∫ y : Group N → ℕ, Real.exp (∑ M, (∑ i ∈ M.val, u i) * y M)
    ∂Measure.pi (fun M ↦ poissonMeasure (h * r M)))

private lemma integral_poisson_exp (a : ℝ≥0) (t : ℝ) :
    ∫ y : ℕ, Real.exp (t * y) ∂poissonMeasure a = Real.exp (a * (Real.exp t - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, Real.exp (-a) * (((a : ℝ) * Real.exp t) ^ n / n.factorial) := by
      congr 1
      funext n
      rw [smul_eq_mul, mul_pow, mul_comm t (n : ℝ), Real.exp_nat_mul]
      ring
    _ = _ := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ) * Real.exp t)).tsum_eq,
        ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

private def groupSum (M : Group N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ M.val, (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ)

private lemma groupSum_apply (M : Group N) (u : Fin N → ℝ) : groupSum M u = ∑ i ∈ M.val, u i := by
  simp [groupSum]

private lemma countCGF_eq (r : Group N → ℝ≥0) (h : ℝ≥0) :
    countCGF r h = fun u ↦ ∑ M, ((h : ℝ) * r M) * (Real.exp (groupSum M u) - 1) := by
  funext u
  unfold countCGF
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (M : Group N) (n : ℕ) ↦
    Real.exp ((∑ i ∈ M.val, u i) * n))]
  simp_rw [integral_poisson_exp, NNReal.coe_mul, ← groupSum_apply]
  rw [← Real.exp_sum, Real.log_exp]

private lemma expGroup_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (k : ℕ) (v : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) (fun x ↦ a * (Real.exp (L x) - 1)) 0 v =
      a * ∏ j, L (v j) := by
  have hs : ContDiff ℝ (k + 1 : ℕ) (Real.exp ∘ L) := Real.contDiff_exp.comp L.contDiff
  change iteratedFDeriv ℝ (k + 1) (a • ((Real.exp ∘ L) - fun _ ↦ (1 : ℝ))) 0 v = _
  have hsub : ContDiffAt ℝ (k + 1 : ℕ) ((Real.exp ∘ L) - fun _ : E ↦ (1 : ℝ)) 0 :=
    hs.contDiffAt.sub contDiffAt_const
  rw [iteratedFDeriv_const_smul_apply (a := a) hsub,
    iteratedFDeriv_sub_apply (f := Real.exp ∘ L) (g := fun _ : E ↦ (1 : ℝ))
      hs.contDiffAt contDiffAt_const, iteratedFDeriv_succ_const,
    Pi.zero_apply, sub_zero, L.iteratedFDeriv_comp_right Real.contDiff_exp 0 (le_refl _)]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

private lemma countCGF_deriv (r : Group N → ℝ≥0) (h : ℝ≥0) (k : ℕ)
    (v : Fin (k + 1) → Fin N → ℝ) :
    iteratedFDeriv ℝ (k + 1) (countCGF r h) 0 v =
      ∑ M, ((h : ℝ) * r M) * ∏ j, groupSum M (v j) := by
  rw [countCGF_eq, iteratedFDeriv_fun_sum_apply (fun M _ ↦ by fun_prop)]
  simp only [sum_apply, expGroup_deriv]

/-- For nonnegative group rates and bin width, the mixed cumulant indexed by the nonempty tuple
`J` is the derivative at zero of the joint log moment-generating function, once in each listed
coordinate direction. Repeating a neuron repeats its derivative, not its correlation order.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), Appendix A,
Eqs. (18)–(20) and Definition 1, https://doi.org/10.1007/s10827-009-0195-x. -/
def mixedCumulant (r : Group N → ℝ≥0) (h : ℝ≥0) {k : ℕ} (J : Fin (k + 1) → Fin N) : ℝ :=
  iteratedFDeriv ℝ (k + 1) (countCGF r h) 0 (fun j ↦ Pi.single (J j) 1)

/-- For nonnegative group rates and bin width `h ≥ 0`, a mixed cumulant with nonempty index
tuple `J` equals `h` times the sum of rates of groups containing *every distinct neuron* in `J`.
In particular, the sum is nonnegative and a group containing only some of those neurons is omitted.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), Appendix A,
Eq. (23), https://doi.org/10.1007/s10827-009-0195-x. -/
theorem mixedCumulant_eq (r : Group N → ℝ≥0) (h : ℝ≥0) {k : ℕ} (J : Fin (k + 1) → Fin N) :
    mixedCumulant r h J = h * ∑ M : Group N with univ.image J ⊆ M.val, (r M : ℝ) := by
  rw [mixedCumulant, countCGF_deriv, Finset.mul_sum, Finset.sum_filter]
  refine sum_congr rfl fun M _ ↦ ?_
  have hs (j) : groupSum M (Pi.single (J j) 1) = if J j ∈ M.val then 1 else 0 := by
    simp [groupSum_apply, Pi.single_apply]
  by_cases hMJ : univ.image J ⊆ M.val
  · have hall (j) := hMJ (mem_image_of_mem J (mem_univ j))
    simp [hs, hall, hMJ]
  · have hex : ∃ j, J j ∉ M.val := by
      by_contra! hall
      exact hMJ (by simpa only [Finset.image_subset_iff, mem_univ, true_implies] using hall)
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [hs, hj])]
    simp [hMJ]

/-- For nonnegative subset rates and bin width, correlations of order `m` mean that some
nonempty mixed cumulant is nonzero and its index tuple has exactly `m` distinct neurons.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), Appendix A,
Definition 1, https://doi.org/10.1007/s10827-009-0195-x. -/
def HasCorrelationOrder (r : Group N → ℝ≥0) (h : ℝ≥0) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (J : Fin (k + 1) → Fin N), (univ.image J).card = m ∧ mixedCumulant r h J ≠ 0

private lemma mixed_ne_zero_iff (r : Group N → ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {k : ℕ} (J : Fin (k + 1) → Fin N) :
    mixedCumulant r h J ≠ 0 ↔ ∃ M : Group N, univ.image J ⊆ M.val ∧ 0 < r M := by
  rw [mixedCumulant_eq, mul_ne_zero_iff, and_iff_right (NNReal.coe_ne_zero.mpr hh.ne')]
  let s := univ.filter (fun M : Group N ↦ univ.image J ⊆ M.val)
  have hn : 0 ≤ ∑ M ∈ s, (r M : ℝ) := sum_nonneg fun M _ ↦ (r M).coe_nonneg
  change (∑ M ∈ s, (r M : ℝ)) ≠ 0 ↔ _
  have e : (∑ M ∈ s, (r M : ℝ)) ≠ 0 ↔ 0 < ∑ M ∈ s, (r M : ℝ) :=
    ⟨fun hne ↦ lt_of_le_of_ne hn hne.symm, fun hpos ↦ hpos.ne'⟩
  rw [e, Finset.sum_pos_iff_of_nonneg (fun M _ ↦ (r M).coe_nonneg)]
  simp [s]

/-- For nonnegative group rates, positive bin width, and `m ≥ 1`, correlation of order exactly
`m` occurs if and only if at least one positive-rate group contains at least `m` neurons.
This includes a silent population: in that case neither side holds for any positive order.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §2.4,
Theorem 1 and Appendix A, Eq. (23), https://doi.org/10.1007/s10827-009-0195-x. -/
theorem hasCorrelationOrder_iff_group (r : Group N → ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) :
    HasCorrelationOrder r h m ↔ ∃ M : Group N, m ≤ M.val.card ∧ 0 < r M := by
  constructor
  · rintro ⟨k, J, hJ, hne⟩
    obtain ⟨M, hM, hr⟩ := (mixed_ne_zero_iff r hh J).mp hne
    exact ⟨M, hJ ▸ card_le_card hM, hr⟩
  · rintro ⟨M, hM, hr⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hM
    refine ⟨k, S.orderEmbOfFin hcard, ?_, ?_⟩
    · simpa only [image_orderEmbOfFin_univ] using hcard
    · exact (mixed_ne_zero_iff r hh _).mpr ⟨M, by simpa using hS, hr⟩

/-- For nonnegative coincidence-group rates the mass at amplitude `l` is the sum of rates of
size-`l` groups divided by the total carrier rate. This is an amplitude distribution when the
carrier rate is positive. At zero total rate the quotient is totalized to zero, not a probability.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §§2.2–2.3
and Appendix A, proof of Theorem 1, https://doi.org/10.1007/s10827-009-0195-x. -/
def amplitudeMass (r : Group N → ℝ≥0) (l : ℕ) : ℝ :=
  (∑ M : Group N with M.val.card = l, (r M : ℝ)) / ∑ M, (r M : ℝ)

private lemma amplitudeMass_pos_iff (r : Group N → ℝ≥0) (hr : 0 < ∑ M, (r M : ℝ)) (l : ℕ) :
    0 < amplitudeMass r l ↔ ∃ M : Group N, M.val.card = l ∧ 0 < r M := by
  rw [amplitudeMass, div_pos_iff_of_pos_right hr, Finset.sum_pos_iff_of_nonneg]
  · simp
  · exact fun M _ ↦ (r M).coe_nonneg

/-- For a population with nonnegative coincidence-group rates, positive total carrier rate,
positive bin width and `m ≥ 1`, a nonzero mixed cumulant on exactly `m` distinct neurons exists
if and only if some amplitude `l ≥ m` has positive probability. Thus the attainable positive
orders run without gaps up to the largest supported amplitude, independently of the bin width.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §2.4,
Theorem 1 and Appendix A, Definition 1, https://doi.org/10.1007/s10827-009-0195-x. -/
theorem hasCorrelationOrder_iff_amplitude (r : Group N → ℝ≥0) (hr : 0 < ∑ M, (r M : ℝ))
    {h : ℝ≥0} (hh : 0 < h) {m : ℕ} (hm : 0 < m) :
    HasCorrelationOrder r h m ↔ ∃ l ≥ m, 0 < amplitudeMass r l := by
  rw [hasCorrelationOrder_iff_group r hh hm]
  constructor
  · rintro ⟨M, hM, hpos⟩
    exact ⟨M.val.card, hM, (amplitudeMass_pos_iff r hr _).mpr ⟨M, rfl, hpos⟩⟩
  · rintro ⟨l, hl, hmass⟩
    obtain ⟨M, rfl, hpos⟩ := (amplitudeMass_pos_iff r hr l).mp hmass
    exact ⟨M, hl, hpos⟩

private lemma group_by_card (r : Group N → ℝ≥0) (g : ℕ → ℝ) :
    ∑ l ∈ Icc 1 N, g l * (∑ M : Group N with M.val.card = l, (r M : ℝ)) =
      ∑ M, g M.val.card * r M := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun M _ ↦ ?_
  have hm : M.val.card ∈ Icc 1 N := mem_Icc.mpr
    ⟨Finset.card_pos.mpr M.property, by simpa using M.val.card_le_univ⟩
  simp [hm]

/-- If the nonnegative coincidence-group rates have positive total, the amplitude masses sum
to one over sizes `1` through `N` (inclusive).

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §§2.2–2.3
and Appendix A, proof of Theorem 1, https://doi.org/10.1007/s10827-009-0195-x. -/
theorem sum_amplitudeMass (r : Group N → ℝ≥0) (hr : 0 < ∑ M, (r M : ℝ)) :
    ∑ l ∈ Icc 1 N, amplitudeMass r l = 1 := by
  simp only [amplitudeMass, ← Finset.sum_div]
  rw [show (∑ l ∈ Icc 1 N, ∑ M : Group N with M.val.card = l, (r M : ℝ)) = ∑ M, (r M : ℝ) by
    simpa using group_by_card r (fun _ ↦ 1), div_self hr.ne']

/-- In a bin of nonnegative width with nonnegative group rates, the positive-order cumulant
of the population count is the derivative of order `k + 1` at zero of the diagonal log MGF.
It equals `h ∑ M, r_M |M|^(k+1)`, including when the bin width or all rates are zero.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §2.3,
Eq. (3) and Appendix A, https://doi.org/10.1007/s10827-009-0195-x. -/
theorem populationCumulant_eq (r : Group N → ℝ≥0) (h : ℝ≥0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t ↦ countCGF r h (fun _ ↦ t)) 0 =
      h * ∑ M, (M.val.card : ℝ) ^ (k + 1) * r M := by
  let D : ℝ →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hd : ContDiff ℝ (k + 1 : ℕ) (countCGF r h) := by rw [countCGF_eq]; fun_prop
  change iteratedDeriv (k + 1) (countCGF r h ∘ D) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, D.iteratedFDeriv_comp_right hd 0 (le_refl _)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, countCGF_deriv,
    groupSum_apply, D, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const, card_univ, Fintype.card_fin,
    Finset.mul_sum]
  exact sum_congr rfl fun M _ ↦ by ring

/-- For nonnegative group rates with positive carrier rate `ν` and bin width `h ≥ 0`, the
population count's cumulant of order `k + 1` equals `ν h` times the raw moment of that order
of the amplitude distribution on `{1,…,N}`.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §2.3,
Eq. (3), https://doi.org/10.1007/s10827-009-0195-x. -/
theorem populationCumulant_eq_amplitudeMoment (r : Group N → ℝ≥0) (hr : 0 < ∑ M, (r M : ℝ))
    (h : ℝ≥0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t ↦ countCGF r h (fun _ ↦ t)) 0 =
      (∑ M, (r M : ℝ)) * h * ∑ l ∈ Icc 1 N, (l : ℝ) ^ (k + 1) * amplitudeMass r l := by
  rw [populationCumulant_eq, ← group_by_card r (fun l ↦ (l : ℝ) ^ (k + 1))]
  simp only [amplitudeMass, ← mul_div_assoc, ← Finset.sum_div]
  field_simp [hr.ne']

/-- For nonnegative coincidence-group rates and bin width `h ≥ 0`, the positive-order
population count cumulants form a nondecreasing sequence. Each group's (nonzero) size is at
least one, so increasing the exponent cannot reduce any of the weighted summands.

Sources: B. Staude, S. Rotter, S. Grün, “CuBIC: cumulant based inference of higher-order
correlations in massively parallel spike trains”, J. Comput. Neurosci. 29 (2010), §2.3,
after Eq. (3), https://doi.org/10.1007/s10827-009-0195-x. -/
theorem monotone_populationCumulant (r : Group N → ℝ≥0) (h : ℝ≥0) :
    Monotone fun k : ℕ ↦ iteratedDeriv (k + 1) (fun t ↦ countCGF r h (fun _ ↦ t)) 0 := by
  intro j k hjk
  simp only [populationCumulant_eq]
  apply mul_le_mul_of_nonneg_left _ h.coe_nonneg
  refine sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_right ?_ (r M).coe_nonneg
  apply pow_le_pow_right₀ _ (Nat.succ_le_succ hjk)
  exact_mod_cast Finset.card_pos.mpr M.property

end

end Neuroscience.CompoundPoisson
