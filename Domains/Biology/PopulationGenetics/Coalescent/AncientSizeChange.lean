/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.VariableSFS
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Pairwise coalescence times across an ancient change in size

Two histories have a common background size and differ only on one half-open time window.
The observations are the exact coalescence times of pairs at independent loci, not whole trees.
A test is a measurable event on the vector of times. The unconditional experiment retains all
pairs; the ascertained experiment conditions the same vector on its number of surviving pairs.

Source: J. Kim, E. Mossel, M. Z. Rácz and N. Ross, *Can one hear the shape of a population
history?*, Theoretical Population Biology 100 (2015), 26–38, doi:10.1016/j.tpb.2014.12.002;
arXiv:1402.2424v2, Theorems 1.1 and 2.4 and §3.3.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate)
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker

namespace Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange

noncomputable section

/-- Background history, start and length of the window, and its two size multipliers.
Time is measured in generations before the present. Only nonnegative times are used. -/
structure Window where
  size : ℝ → ℝ
  start : ℝ
  width : ℝ
  a : ℝ
  b : ℝ
  size_pos : ∀ t, 0 ≤ t → 0 < size t
  start_nonneg : 0 ≤ start
  width_pos : 0 < width
  a_pos : 0 < a
  b_pos : 0 < b

/-- Replace the size on `[T,T+S)` by `c N(0)`, leaving the entire rest of the history alone. -/
def Window.history (w : Window) (c t : ℝ) : ℝ :=
  if t ∈ Ico w.start (w.start + w.width) then c * w.size 0 else w.size t

/-- The finite pairwise coalescence-time law: the inverse size is locally integrable on
nonnegative time, and `P(τ > t) = exp(-∫₀ᵗ 1/N)` for every `t ≥ 0`. With a probability
measure on `ℝ`, the equation at zero excludes mass on nonpositive times, and the tail at
infinity necessarily tends to zero. -/
structure IsPairTimeLaw (N : ℝ → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] : Prop where
  integrable_inv : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => (N s)⁻¹) volume 0 t
  survival : ∀ t, 0 ≤ t → P.real (Ioi t) = Real.exp (-cumRate N t)

/-- The probability of reaching the start depends on the common pre-window history, not on
which constant size is used from the start onwards. -/
theorem survival_at_start (w : Window) {c : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : IsPairTimeLaw (w.history c) P) :
    P.real (Ioi w.start) = Real.exp (-cumRate w.size w.start) := by
  rw [hP.survival _ w.start_nonneg]
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le w.start_nonneg
  intro s hs
  simp [Window.history, not_le.mpr hs.2]

/-- Within the window the conditional survival curve is exponential with rate `1/(c N(0))`.
The right endpoint is included in the formula: a single endpoint does not affect the integral. -/
theorem survival_in_window (w : Window) {c t : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : IsPairTimeLaw (w.history c) P) (ht : w.start ≤ t) (hend : t ≤ w.start + w.width) :
    P.real (Ioi t) = P.real (Ioi w.start) * Real.exp (-(t - w.start) / (c * w.size 0)) := by
  let f := fun s => (w.history c s)⁻¹
  have hconst : (Ioo w.start t).EqOn f (fun _ => (c * w.size 0)⁻¹) := by
    intro s hs
    simp [f, Window.history, hs.1.le, hs.2.trans_le hend]
  have hint : IntervalIntegrable f volume w.start t :=
    (intervalIntegrable_const (c := (c * w.size 0)⁻¹)).congr_uIoo (by
      rw [uIoo_of_le ht]
      exact hconst.symm)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hP.integrable_inv _ w.start_nonneg) hint
  have heq : cumRate (w.history c) t = cumRate (w.history c) w.start +
      (t - w.start) / (c * w.size 0) := by
    unfold cumRate
    rw [← hadd, intervalIntegral.integral_congr_Ioo_of_le ht hconst,
      intervalIntegral.integral_const]
    rfl
  rw [hP.survival _ (w.start_nonneg.trans ht), hP.survival _ w.start_nonneg, heq,
    neg_add, Real.exp_add, neg_div]

/-- Law of the vector of exact coalescence times at `L` independent loci. -/
abbrev sampleLaw (P : Measure ℝ) (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi (fun _ => P)

/-- Ascertainment event for conditioning on a count, not on the identities of the survivors. -/
def countEvent (L : ℕ) (T : ℝ) (ell : ℕ) : Set (Fin L → ℝ) :=
  {x | ∑ i, (if T < x i then 1 else 0 : ℕ) = ell}

/-- Observing just the survivor count is a measurable ascertainment rule. -/
theorem measurableSet_countEvent (L : ℕ) (T : ℝ) (ell : ℕ) :
    MeasurableSet (countEvent L T ell) := by
  apply MeasurableSet.preimage (measurableSet_singleton ell)
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
    measurable_const measurable_const

private def flag (T x : ℝ) : Bool := if T < x then true else false

private theorem measurable_flag (T : ℝ) : Measurable (flag T) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem map_flag_eq {T : ℝ} {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : P (Ioi T) = Q (Ioi T)) : P.map (flag T) = Q.map (flag T) := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_flag _) hs, Measure.map_apply (measurable_flag _) hs]
  have pre : flag T ⁻¹' s = (if true ∈ s then Ioi T else ∅) ∪
      (if false ∈ s then (Ioi T)ᶜ else ∅) := by
    ext x
    by_cases hx : T < x <;> by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [flag, hx, ht, hf]; grind
  have hc : P (Iic T) = Q (Iic T) := by
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, h]
  rw [pre]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, h, hc]

/-- Conditioning on the number of survivors does not change the prior odds: the count event
has the same probability under the two hypotheses because their pre-window histories agree. -/
theorem countEvent_mass_eq (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) (L ell : ℕ) :
    sampleLaw P L (countEvent L w.start ell) = sampleLaw Q L (countEvent L w.start ell) := by
  have hpq : P (Ioi w.start) = Q (Ioi w.start) :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((survival_at_start w hP).trans (survival_at_start w hQ).symm)
  have h := map_flag_eq hpq
  let F (x : Fin L → ℝ) (i : Fin L) := flag w.start (x i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (measurable_flag _).comp (measurable_pi_apply i)
  have hm (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      (sampleLaw μ L).map F = Measure.pi (fun _ : Fin L => μ.map (flag w.start)) :=
    Measure.pi_map_pi (fun _ => (measurable_flag w.start).aemeasurable)
  have he : (sampleLaw P L).map F = (sampleLaw Q L).map F := by rw [hm, hm, h]
  let A : Set (Fin L → Bool) := {x | ∑ i, (if x i then 1 else 0 : ℕ) = ell}
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  have pre : F ⁻¹' A = countEvent L w.start ell := by
    ext x
    simp [A, F, flag, countEvent]
  simpa only [Measure.map_apply hF hA, pre] using congrArg (fun μ : Measure _ => μ A) he

/-- The equal-prior error when `A` is the region in which the test decides for the second law. -/
def testError {X : Type*} [MeasurableSpace X] (P Q : Measure X) (A : Set X) : ℝ :=
  (P.real A + Q.real Aᶜ) / 2

/-- The optimal error is `(1 - TV)/2`: it bounds every measurable test and is attained. -/
theorem optimal_testError {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsLeast {e | ∃ A, MeasurableSet A ∧ testError P Q A = e}
      ((1 - totalVariationDist P Q) / 2) := by
  constructor
  · obtain ⟨A, hA, he⟩ := exists_add_compl_eq_one_sub_totalVariationDist (μ := P) (ν := Q)
    exact ⟨A, hA, by rw [testError, he]⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact div_le_div_of_nonneg_right (one_sub_totalVariationDist_le_add_compl hA) (by norm_num)

private lemma common_Iic (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) {t : ℝ} (ht : t ≤ w.start) : P (Iic t) = Q (Iic t) := by
  have same {s : ℝ} (hs : 0 ≤ s) (hT : s ≤ w.start) : P.real (Iic s) = Q.real (Iic s) := by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      probReal_compl_eq_one_sub measurableSet_Ioi, hP.survival _ hs, hQ.survival _ hs]
    congr 3
    apply intervalIntegral.integral_congr_Ioo_of_le hs
    intro x hx
    simp [Window.history, not_le.mpr (hx.2.trans_le hT)]
  by_cases ht0 : 0 ≤ t
  · exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (same ht0 ht)
  · have zero (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
        (hμ : IsPairTimeLaw (w.history c) μ) : μ (Iic t) = 0 := by
      apply measure_mono_null (Iic_subset_Iic.mpr (le_of_not_ge ht0))
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, hμ.survival _ le_rfl]
      simp [cumRate]
    rw [zero P hP, zero Q hQ]

/-- With no surviving pair the two sample laws coincide, even if the test uses all the early
coalescence times. The restriction is a subprobability measure, not a conditional law. -/
theorem restrict_no_survivor_eq (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) (L : ℕ) :
    (sampleLaw P L).restrict (univ.pi (fun _ => Iic w.start)) =
      (sampleLaw Q L).restrict (univ.pi (fun _ => Iic w.start)) := by
  have hs : P.restrict (Iic w.start) = Q.restrict (Iic w.start) := by
    apply Measure.ext_of_Iic
    intro x
    simp only [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
    exact common_Iic w hP hQ (min_le_right _ _)
  rw [sampleLaw, sampleLaw, Measure.restrict_pi_pi, Measure.restrict_pi_pi, hs]

/-- Any detectable advantage `δ` requires at least `δ exp(∫₀ᵀ 1/N)` independent pairs.
Only samples with a survivor can distinguish the histories. This necessary condition does
not track the additional difficulty of distinguishing similar sizes or a short window. -/
theorem exponential_loci_lower_bound (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) {L : ℕ} {A : Set (Fin L → ℝ)} (hA : MeasurableSet A)
    {δ : ℝ} (hpower : (1 + δ) / 2 ≤ 1 - testError (sampleLaw P L) (sampleLaw Q L) A) :
    δ * Real.exp (cumRate w.size w.start) ≤ L := by
  let U : Set (Fin L → ℝ) := univ.pi (fun _ => Iic w.start)
  let μ := sampleLaw P L
  let ν := sampleLaw Q L
  have hrest : μ.restrict U = ν.restrict U := restrict_no_survivor_eq w hP hQ L
  have hle : (ν.restrict U).real A ≤ μ.real A := by
    rw [← hrest, measureReal_restrict_apply hA]
    exact measureReal_mono inter_subset_left
  have hsum : ν.real U ≤ μ.real A + ν.real Aᶜ := calc
    ν.real U = (ν.restrict U).real A + (ν.restrict U).real Aᶜ := by
      rw [← measureReal_restrict_apply_univ, ← measureReal_union disjoint_compl_right hA.compl,
        union_compl_self]
    _ ≤ _ := add_le_add hle (by rw [measureReal_restrict_apply hA.compl];
                                  exact measureReal_mono inter_subset_left)
  have hδ : δ ≤ ν.real Uᶜ := by
    rw [probReal_compl_eq_one_sub (MeasurableSet.univ_pi (fun _ : Fin L => measurableSet_Iic))]
    change (1 + δ) / 2 ≤ 1 - (μ.real A + ν.real Aᶜ) / 2 at hpower
    linarith
  have hu : Uᶜ = ⋃ i : Fin L, (Function.eval i) ⁻¹' Ioi w.start := by
    ext x
    simp [U, Pi.le_def, Function.eval]
  have hcoord (i : Fin L) : ν.real ((Function.eval i) ⁻¹' Ioi w.start) =
      Real.exp (-cumRate w.size w.start) := by
    have he : ν.map (Function.eval i) = Q := by simp [ν, sampleLaw, Measure.pi_map_eval]
    rw [← survival_at_start w hQ, ← he]
    exact (congrArg ENNReal.toReal <|
      Measure.map_apply (measurable_pi_apply i) measurableSet_Ioi).symm
  rw [hu] at hδ
  have hh := hδ.trans (measureReal_iUnion_fintype_le (μ := ν) (fun i : Fin L =>
    (Function.eval i) ⁻¹' Ioi w.start))
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  simpa [Real.exp_neg, mul_assoc] using
    mul_le_mul_of_nonneg_right hh (Real.exp_pos (cumRate w.size w.start)).le

/-- On a constant background the coalescent depth is `T/N₀`. In particular the exponential
sample-size lower bound in generations is `δ exp(T/N₀) ≤ L`, for success at least `(1+δ)/2`. -/
theorem constant_background_loci_lower_bound (w : Window) {n : ℝ} (hN : w.size = fun _ => n)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsPairTimeLaw (w.history w.a) P) (hQ : IsPairTimeLaw (w.history w.b) Q)
    {L : ℕ} {A : Set (Fin L → ℝ)} (hA : MeasurableSet A) {δ : ℝ}
    (hpower : (1 + δ) / 2 ≤ 1 - testError (sampleLaw P L) (sampleLaw Q L) A) :
    δ * Real.exp (w.start / n) ≤ L := by
  simpa [cumRate, hN, div_eq_mul_inv] using exponential_loci_lower_bound w hP hQ hA hpower

/-- The finite-window factor of (1.1), without the common pre-window survival probability. -/
def Window.windowFactor (w : Window) : ℝ :=
  (1 - Real.exp (-(w.width / (2 * w.size 0) * ((w.a + w.b) / (w.a * w.b))))) *
    ((√w.a - √w.b) ^ 2 / (w.a + w.b))

/-- Removing the exponential from the finite-window factor gives the minimum in (1.2). -/
theorem Window.windowFactor_le_min (w : Window) :
    w.windowFactor ≤ min (w.width / (2 * w.size 0)) (w.a * w.b / (w.a + w.b)) *
      ((√w.a - √w.b) ^ 2 / (w.a * w.b)) := by
  have ha := w.a_pos
  have hb := w.b_pos
  have hn := w.size_pos 0 le_rfl
  have hab := add_pos ha hb
  have hp := mul_pos ha hb
  let x := w.width / (2 * w.size 0) * ((w.a + w.b) / (w.a * w.b))
  have hx : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h1 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
  have hr : 0 ≤ (√w.a - √w.b) ^ 2 / (w.a + w.b) := by positivity
  rw [Window.windowFactor, min_mul_of_nonneg _ _ (by positivity)]
  refine le_min ((mul_le_mul_of_nonneg_right hx hr).trans_eq ?_)
    ((mul_le_mul_of_nonneg_right h1 hr).trans_eq ?_)
  · dsimp [x]
    field_simp
  · field_simp

/-- A test with success at least `(1+δ)/2` requires `L` of order `exp(depth)` if its squared
advantage is bounded by (1.1). The division-free form also covers equal window sizes. -/
theorem required_loci_of_sq_bound (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {L : ℕ} {A : Set (Fin L → ℝ)} (hA : MeasurableSet A)
    {δ : ℝ} (hδ : 0 ≤ δ) (hpower : (1 + δ) / 2 ≤ 1 - testError (sampleLaw P L) (sampleLaw Q L) A)
    (hbound : totalVariationDist (sampleLaw P L) (sampleLaw Q L) ^ 2 ≤
      2 * L * Real.exp (-cumRate w.size w.start) * w.windowFactor) :
    δ ^ 2 * Real.exp (cumRate w.size w.start) ≤ 2 * L * w.windowFactor := by
  have h := (optimal_testError (sampleLaw P L) (sampleLaw Q L)).2 ⟨A, hA, rfl⟩
  have hd : δ ≤ totalVariationDist (sampleLaw P L) (sampleLaw Q L) := by linarith
  have hsq := (pow_le_pow_left₀ hδ hd 2).trans hbound
  have hh := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (cumRate w.size w.start)).le
  simpa [Real.exp_neg, mul_assoc, mul_left_comm, mul_comm] using hh

end

end Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
