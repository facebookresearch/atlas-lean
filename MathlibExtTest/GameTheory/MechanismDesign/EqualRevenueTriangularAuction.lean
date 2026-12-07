/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EqualRevenueTriangularAuction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Clients and limiting-vs-finite tests for `EqualRevenueTriangularAuction`

1. Concrete Stieltjes construction `erLaw` of the shifted equal-revenue law `TRI(∞)` (`c = 1`,
   CDF `p / (p + 1)` on `[0, ∞)`), proving `IsEqualRevenueLaw erLaw 1`,
   `¬ IsFiniteTriangularLaw erLaw`, and comparing price-`1` (`1/2`) vs price-`2` (`2/3`)
   receipts (strictly increasing to `1`, unlike the Pareto law `1 / p` on `[1, ∞)`).
2. Three-buyer environment `Fin.cons erLaw ![TRI(4, q = 1/2), Measure.dirac 2]`:
   - `IsLUB` over both `IsSupportAdmissible` and `IsBayesianAdmissible` mechanisms is `4 = 1 + 3`,
   - `sequentialPostedPriceBenchmark = ENNReal.ofReal 4`,
   - finite price `H = 99` earns `99 / 25 < 4`.
3. Single shifted equal-revenue buyer (`n = 0`, `Fin.cons erLaw Fin.elim0`):
   - `IsLUB = 1`, `sequentialPostedPriceBenchmark = ENNReal.ofReal 1`, `H = 9` earns `9 / 10`.
4. One buyer alone, the strict bound (Exercise 6.5 of Unit 6 of the course): every mechanism
   of either single-agent class earns strictly less than `1`, posted prices `n` earn
   `n / (n + 1)`, a two-option lottery menu earns `5/8`, the supremum `1` is approached but not
   attained, and individual rationality cannot be dropped.
5. `#guard_msgs` axiom checks confirming `[propext, Classical.choice, Quot.sound]` only.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.EqualRevenueTriangularAuction

open MeasureTheory Set Filter Topology
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (truthfulUtility)

private noncomputable def erCDF : StieltjesFunction ℝ where
  toFun := triG 1
  mono' := monotone_triG one_pos
  right_continuous' _ := (continuous_triG one_pos).continuousAt.continuousWithinAt

private theorem erCDF_tendsto_atBot : Tendsto erCDF atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    change 0 = triG 1 x
    rw [triG, max_eq_right hx, zero_div])

private theorem erCDF_tendsto_atTop : Tendsto erCDF atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 / (1 + 1 / x)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hadd : Tendsto (fun x : ℝ => 1 + (1 : ℝ) / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hinv2 : Tendsto (fun x : ℝ => (1 + (1 : ℝ) / x)⁻¹) atTop (𝓝 1) := by
      simpa using hadd.inv₀ one_ne_zero
    simpa [one_div] using hinv2
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change 1 / (1 + 1 / x) = triG 1 x
  exact (triG_of_pos hx).symm

private noncomputable def erLaw : Measure ℝ := erCDF.measure

private theorem isEqualRevenueLaw_erLaw : IsEqualRevenueLaw erLaw 1 := by
  have hprob : IsProbabilityMeasure erLaw :=
    erCDF.isProbabilityMeasure erCDF_tendsto_atBot erCDF_tendsto_atTop
  have hIio : ∀ x : ℝ, erLaw (Iio x) = ENNReal.ofReal (triG 1 x) := fun x => by
    rw [erLaw, erCDF.measure_Iio erCDF_tendsto_atBot, sub_zero]
    congr 1
    exact leftLim_eq_of_tendsto
      (((continuous_triG one_pos).tendsto x).mono_left nhdsWithin_le_nhds)
  refine ⟨hprob, one_pos, ?_, ?_⟩
  · rw [hIio 0, triG, max_self, zero_div, ENNReal.ofReal_zero]
  · intro p hp
    rw [acceptProb, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
      measureReal_def, hIio p, ENNReal.toReal_ofReal (triG_nonneg one_pos p), triG,
      max_eq_left hp]
    have hden : (0 : ℝ) < p + 1 := by linarith
    field_simp
    ring

/-- **Finite vs limiting separation:** `erLaw` is not a finite-parameter triangular law. -/
theorem erLaw_not_finiteTriangular : ¬ IsFiniteTriangularLaw erLaw :=
  isEqualRevenueLaw_erLaw.not_isFiniteTriangularLaw

/-- **Shifted vs Pareto equal-revenue distinction (`c = 1`):** for `erLaw` (`TRI(∞)`, CDF
`p / (p + 1)`), posting price `1` earns `1 / 2` and posting price `2` earns `2 / 3`:
strictly increasing and strictly below `1`, tending to `1` as `p → ∞`, unlike the Pareto
law with tail `1 / p` on `[1, ∞)` whose posted revenue is constantly `1`. -/
theorem erLaw_postedRevenue_one_lt_two :
    (1 : ℝ) * acceptProb erLaw 1 = 1 / 2 ∧
      (2 : ℝ) * acceptProb erLaw 2 = 2 / 3 ∧
      (1 : ℝ) * acceptProb erLaw 1 < (2 : ℝ) * acceptProb erLaw 2 ∧
      (1 : ℝ) * acceptProb erLaw 1 ≠ (2 : ℝ) * acceptProb erLaw 2 ∧
      Tendsto (fun p => p * acceptProb erLaw p) atTop (𝓝 1) := by
  have h1 : (1 : ℝ) * acceptProb erLaw 1 = 1 / 2 := by
    rw [isEqualRevenueLaw_erLaw.postedRevenue_eq (by norm_num)]; norm_num
  have h2 : (2 : ℝ) * acceptProb erLaw 2 = 2 / 3 := by
    rw [isEqualRevenueLaw_erLaw.postedRevenue_eq (by norm_num)]; norm_num
  refine ⟨h1, h2, ?_, ?_, isEqualRevenueLaw_erLaw.tendsto_postedRevenue_atTop⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num

private def θ4 : TriParam := ⟨4, 4, by norm_num, by norm_num⟩
private noncomputable def νFin2 : Fin 2 → Measure ℝ := ![triLaw θ4, Measure.dirac 2]
private def vFin2 : Fin 2 → ℝ := ![4, 2]
private noncomputable def qFin2 : Fin 2 → ℝ := ![1 / 2, 1]

private theorem hFin2 :
    ∀ i : Fin 2, IsFiniteTriangularLawWith (νFin2 i) (vFin2 i) (qFin2 i) := by
  intro i
  fin_cases i
  · simpa [νFin2, vFin2, qFin2, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νFin2, vFin2, qFin2] using IsFiniteTriangularLawWith.dirac (show (0 : ℝ) ≤ 2 by norm_num)

private theorem hdescFin2 : Antitone (vFin2 ∘ (1 : Equiv.Perm (Fin 2))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vFin2]
  norm_num

private theorem fin2_rev : sequentialPostedPriceRevenue νFin2 1 vFin2 = 3 := by
  rw [sequentialPostedPriceRevenue_finiteTriangular_one νFin2 hFin2, Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
  rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
  norm_num [vFin2, qFin2]

/-- On `Fin.cons erLaw ![TRI(4, 1/2), dirac 2]`: `IsLUB = 4` (for both support-admissible and
Bayesian-admissible mechanisms), `sequentialPostedPriceBenchmark = ENNReal.ofReal 4`, and
finite price `H = 99` earns `99 / 25 < 4`. -/
theorem equalRevenue_cons_client :
    IsLUB
      {R | ∃ S p x, IsSupportAdmissible (Fin.cons erLaw νFin2) S p x ∧
        ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons erLaw νFin2)) = R} 4 ∧
    IsLUB
      {R | ∃ p x, IsBayesianAdmissible (Fin.cons erLaw νFin2) p x ∧
        ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons erLaw νFin2)) = R} 4 ∧
    sequentialPostedPriceBenchmark (Fin.cons erLaw νFin2) = ENNReal.ofReal 4 ∧
    sequentialPostedPriceRevenue (Fin.cons erLaw νFin2) (consOrder 1) (Fin.cons 99 vFin2) =
      99 / 25 := by
  have h1 : (1 : ℝ) + sequentialPostedPriceRevenue νFin2 1 vFin2 = 4 := by
    rw [fin2_rev]; norm_num
  have : ∀ i, IsProbabilityMeasure (νFin2 i) := fun i => (hFin2 i).isProbabilityMeasure
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]
    exact isLUB_equalRevenue_cons_supportOptimalRevenue isEqualRevenueLaw_erLaw νFin2 hFin2
      hdescFin2
  · rw [← h1]
    exact isLUB_equalRevenue_cons_optimalRevenue isEqualRevenueLaw_erLaw νFin2 hFin2 hdescFin2
  · rw [← h1]
    exact sequentialPostedPriceBenchmark_equalRevenue_cons isEqualRevenueLaw_erLaw νFin2 hFin2
      hdescFin2
  · rw [sequentialPostedPriceRevenue_equalRevenue_cons isEqualRevenueLaw_erLaw νFin2 1 vFin2
      (by norm_num : (0 : ℝ) ≤ 99), fin2_rev]
    norm_num

/-- Single equal-revenue buyer (`n = 0`): `IsLUB = 1`, `sequentialPostedPriceBenchmark = ofReal 1`,
and finite price `H = 9` earns `9 / 10`. -/
theorem equalRevenue_single_buyer :
    IsLUB
      {R | ∃ p x, IsBayesianAdmissible (Fin.cons erLaw Fin.elim0) p x ∧
        ∫ t, ∑ j, x t j ∂(Measure.pi (Fin.cons erLaw Fin.elim0)) = R} 1 ∧
    sequentialPostedPriceBenchmark (Fin.cons erLaw Fin.elim0) = ENNReal.ofReal 1 ∧
    sequentialPostedPriceRevenue (Fin.cons erLaw Fin.elim0) (consOrder 1)
      (Fin.cons (9 : ℝ) Fin.elim0) = 9 / 10 := by
  have h0 : ∀ i : Fin 0, IsFiniteTriangularLawWith (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i) :=
    fun i => i.elim0
  have hdesc : Antitone ((Fin.elim0 : Fin 0 → ℝ) ∘ (1 : Equiv.Perm (Fin 0))) :=
    fun i => i.elim0
  have hrev0 : sequentialPostedPriceRevenue (Fin.elim0 : Fin 0 → Measure ℝ) 1 Fin.elim0 = 0 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one _ h0]; simp
  have h1 : (1 : ℝ) + sequentialPostedPriceRevenue (Fin.elim0 : Fin 0 → Measure ℝ) 1 Fin.elim0 =
      1 := by rw [hrev0]; norm_num
  have : ∀ i : Fin 0, IsProbabilityMeasure ((Fin.elim0 : Fin 0 → Measure ℝ) i) := fun i => i.elim0
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]
    exact isLUB_equalRevenue_cons_optimalRevenue isEqualRevenueLaw_erLaw Fin.elim0 h0 hdesc
  · rw [← h1]
    exact sequentialPostedPriceBenchmark_equalRevenue_cons isEqualRevenueLaw_erLaw Fin.elim0 h0
      hdesc
  · rw [sequentialPostedPriceRevenue_equalRevenue_cons isEqualRevenueLaw_erLaw Fin.elim0 1
      Fin.elim0 (by norm_num : (0 : ℝ) ≤ 9), hrev0]
    norm_num

/-! ### One buyer alone: strictly below `1`, supremum `1` -/

/-- Any mechanism of the almost-everywhere class earns strictly less than `1` under `erLaw`. -/
example {Q P : ℝ → ℝ} (hIC : ∀ᵐ t ∂erLaw, ∀ s, 0 ≤ s → t * Q s - P s ≤
      truthfulUtility Q P t)
    (hQ : ∀ᵐ t ∂erLaw, Q t ∈ Icc (0 : ℝ) 1)
    (hIR : ∀ᵐ t ∂erLaw, 0 ≤ truthfulUtility Q P t) (hP : Integrable P erLaw) :
    ∫ t, P t ∂erLaw < 1 :=
  isEqualRevenueLaw_erLaw.integral_payment_lt_ae hIC hQ hIR hP

/-- Posting the price `p ≥ 0` to the single buyer earns `p / (p + 1)`. -/
private theorem erLaw_posted (p : ℝ) (hp : 0 ≤ p) :
    ∫ t, (Ici p).indicator (fun _ => p) t ∂erLaw = p / (p + 1) := by
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, ← acceptProb,
    isEqualRevenueLaw_erLaw.acceptProb_eq p hp]
  field_simp

/-- The truthful finite thresholds `n`: each is incentive compatible and individually rational at
every type and report, earns exactly `n / (n + 1) < 1`, and these revenues tend to `1`. -/
example (n : ℕ) :
    (∀ s t : ℝ, t * (Ici (n : ℝ)).indicator (fun _ => (1 : ℝ)) s -
        (Ici (n : ℝ)).indicator (fun _ => (n : ℝ)) s ≤
        truthfulUtility ((Ici (n : ℝ)).indicator fun _ => 1)
          ((Ici (n : ℝ)).indicator fun _ => (n : ℝ)) t) ∧
      (∀ t : ℝ, 0 ≤ truthfulUtility ((Ici (n : ℝ)).indicator fun _ => (1 : ℝ))
          ((Ici (n : ℝ)).indicator fun _ => (n : ℝ)) t) ∧
      ∫ t, (Ici (n : ℝ)).indicator (fun _ => (n : ℝ)) t ∂erLaw = n / (n + 1) ∧
      (n : ℝ) / (n + 1) < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨fun s t => ?_, fun t => ?_, erLaw_posted n hn, ?_⟩
  · simp only [truthfulUtility, Set.indicator_apply, Set.mem_Ici]
    split_ifs <;> nlinarith
  · simp only [truthfulUtility, Set.indicator_apply, Set.mem_Ici]
    split_ifs <;> nlinarith
  · rw [div_lt_one (by linarith)]; linarith

example : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop 1

/-- A randomized menu: half the item for `1/2` (types in `[1, 3)`) or the whole item for `2`
(types `≥ 3`). -/
private noncomputable def menuQ : ℝ → ℝ :=
  (Ici (1 : ℝ)).indicator (fun _ => 1 / 2) + (Ici (3 : ℝ)).indicator (fun _ => 1 / 2)

private noncomputable def menuP : ℝ → ℝ :=
  (Ici (1 : ℝ)).indicator (fun _ => 1 / 2) + (Ici (3 : ℝ)).indicator (fun _ => 3 / 2)

private theorem menu_ic (s t : ℝ) :
    t * menuQ s - menuP s ≤ truthfulUtility menuQ menuP t := by
  simp only [truthfulUtility, menuQ, menuP, Pi.add_apply, Set.indicator_apply,
    Set.mem_Ici]
  split_ifs <;> nlinarith

private theorem menu_ir (t : ℝ) : 0 ≤ truthfulUtility menuQ menuP t := by
  simp only [truthfulUtility, menuQ, menuP, Pi.add_apply, Set.indicator_apply,
    Set.mem_Ici]
  split_ifs <;> nlinarith

private theorem menu_mem (t : ℝ) : menuQ t ∈ Icc (0 : ℝ) 1 := by
  simp only [menuQ, Pi.add_apply, Set.indicator_apply, Set.mem_Ici]
  constructor <;> split_ifs <;> norm_num

private theorem menu_integrable : Integrable menuP erLaw := by
  have := isEqualRevenueLaw_erLaw.isProbabilityMeasure
  exact ((integrable_const _).indicator measurableSet_Ici).add
    ((integrable_const _).indicator measurableSet_Ici)

/-- The lottery menu allocates `1/2` with positive probability; it earns exactly `5/8`, strictly
below `1` as the strict bound requires. -/
example : menuQ 2 = 1 / 2 ∧ ∫ t, menuP t ∂erLaw = 5 / 8 ∧ ∫ t, menuP t ∂erLaw < 1 := by
  have := isEqualRevenueLaw_erLaw.isProbabilityMeasure
  refine ⟨by norm_num [menuQ, Set.indicator_apply], ?_,
    isEqualRevenueLaw_erLaw.integral_payment_lt_ae (Filter.Eventually.of_forall
      fun t s _ => menu_ic s t) (Filter.Eventually.of_forall menu_mem)
      (Filter.Eventually.of_forall menu_ir) menu_integrable⟩
  simp only [menuP, Pi.add_apply]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ici)
      ((integrable_const _).indicator measurableSet_Ici),
    integral_indicator_const _ measurableSet_Ici, integral_indicator_const _ measurableSet_Ici,
    smul_eq_mul, smul_eq_mul, ← acceptProb, ← acceptProb,
    isEqualRevenueLaw_erLaw.acceptProb_eq 1 (by norm_num),
    isEqualRevenueLaw_erLaw.acceptProb_eq 3 (by norm_num)]
  norm_num

/-- The supremum `1` is approached within every `ε > 0` by a mechanism of the class, but no
mechanism of the class earns `1`. -/
example {ε : ℝ} (hε : 0 < ε) :
    (∃ R ∈ {R | ∃ Q P : ℝ → ℝ,
        (∀ᵐ t ∂erLaw, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
        (∀ᵐ t ∂erLaw, Q t ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂erLaw, 0 ≤ truthfulUtility Q P t) ∧
        Integrable P erLaw ∧ ∫ t, P t ∂erLaw = R}, 1 - ε < R) ∧
      (1 : ℝ) ∉ {R | ∃ Q P : ℝ → ℝ,
        (∀ᵐ t ∂erLaw, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
        (∀ᵐ t ∂erLaw, Q t ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂erLaw, 0 ≤ truthfulUtility Q P t) ∧
        Integrable P erLaw ∧ ∫ t, P t ∂erLaw = R} := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, hlt, -⟩ :=
      isEqualRevenueLaw_erLaw.isLUB_integral_payment_ae.exists_between
        (show 1 - ε < 1 by linarith)
    exact ⟨R, hR, hlt⟩
  · rintro ⟨Q, P, hIC, hQ, hIR, hP, hR⟩
    exact absurd hR (isEqualRevenueLaw_erLaw.integral_payment_lt_ae hIC hQ hIR hP).ne

/-- The carrier class has the same supremum. -/
example : IsLUB {R | ∃ (S : Set ℝ) (Q P : ℝ → ℝ), erLaw Sᶜ = 0 ∧
      (∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t) ∧
      (∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∈ S, 0 ≤ truthfulUtility Q P t) ∧
      Integrable P erLaw ∧ ∫ t, P t ∂erLaw = R} 1 :=
  isEqualRevenueLaw_erLaw.isLUB_integral_payment_support

/-- Ties buy: at the price `2` the type `2` receives the item, pays `2` and keeps utility `0`. The
raw revenue curve is `0` at the quantile `0`, while its right limit `limitAtZero` is `1`. -/
example : (Ici (2 : ℝ)).indicator (fun _ => (1 : ℝ)) 2 = 1 ∧
    truthfulUtility ((Ici (2 : ℝ)).indicator fun _ => (1 : ℝ))
      ((Ici (2 : ℝ)).indicator fun _ => (2 : ℝ)) 2 = 0 ∧
    revenueCurve erLaw 0 = 0 ∧ limitAtZero (revenueCurve erLaw) = 1 := by
  refine ⟨by simp, by simp [truthfulUtility], by simp [revenueCurve],
    isEqualRevenueLaw_erLaw.limitAtZero_revenueCurve⟩

/-- Individual rationality cannot be dropped: charging `2` and allocating nothing is truthful and
earns `2 > 1`, but its truthful utility is `-2 < 0`. -/
example : ∫ _t, (2 : ℝ) ∂erLaw = 2 ∧
    ∀ s t : ℝ, t * (fun _ => (0 : ℝ)) s - (fun _ => (2 : ℝ)) s ≤
      truthfulUtility (fun _ => 0) (fun _ => 2) t ∧
    truthfulUtility (fun _ => (0 : ℝ)) (fun _ => 2) 0 < 0 := by
  have := isEqualRevenueLaw_erLaw.isProbabilityMeasure
  refine ⟨by simp, fun s t => ⟨by simp [truthfulUtility], ?_⟩⟩
  norm_num [truthfulUtility]

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.strictMonoOn_postedRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.strictMonoOn_postedRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.tendsto_postedRevenue_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.tendsto_postedRevenue_atTop

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.not_isFiniteTriangularLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.not_isFiniteTriangularLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_equalRevenue_add_descendingSPM_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_equalRevenue_add_descendingSPM_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_equalRevenue_add_descendingSPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_equalRevenue_add_descendingSPM

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isLUB_equalRevenue_cons_supportOptimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isLUB_equalRevenue_cons_supportOptimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isLUB_equalRevenue_cons_optimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isLUB_equalRevenue_cons_optimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_equalRevenue_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceBenchmark_equalRevenue_cons

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ofReal_integral_sum_payment_le_equalRevenue_add_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofReal_integral_sum_payment_le_equalRevenue_add_sum_one

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.integral_payment_lt_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.integral_payment_lt_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.integral_payment_lt_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.integral_payment_lt_ae

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.isLUB_integral_payment_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.isLUB_integral_payment_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.IsEqualRevenueLaw.isLUB_integral_payment_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsEqualRevenueLaw.isLUB_integral_payment_ae

end MathlibExtTest.GameTheory.MechanismDesign.EqualRevenueTriangularAuction
