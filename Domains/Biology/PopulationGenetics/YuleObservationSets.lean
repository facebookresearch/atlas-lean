/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleAvoidance
public import Domains.Biology.PopulationGenetics.YuleHistogram
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Independence.InfinitePi

/-!
# The intensity of observable families

For a set of observation times, integrate the probability of observability over the founding
time. Families founded in the set are automatically observed. For other founders the avoidance
probability is the logarithmic derivative of the sum of the current exponential time and the
remaining exponentially weighted length of the observation set.
-/

open MeasureTheory ProbabilityTheory PoissonProcess Real Set
open scoped NNReal ENNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

/-- The time-history pairs of families observable in `U`: the founding time plus some initial
sum of holding times belongs to `U`. The empty sum includes the founding birth.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3 (definition of observability). -/
@[expose] public def hits (U : Set ℝ) : Set (ℝ × (ℕ → ℝ)) :=
  {p | ∃ j : ℕ, p.1 + ∑ i ∈ Finset.range j, p.2 i ∈ U}

private lemma measurableSet_hits {U : Set ℝ} (hU : MeasurableSet U) : MeasurableSet (hits U) := by
  unfold hits
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j ↦ hU.preimage (measurable_fst.add
    (Finset.measurable_sum (Finset.range j) fun i _ ↦ (measurable_pi_apply i).comp measurable_snd))

private lemma hit_union (U V : Set ℝ) : hits (U ∪ V) = hits U ∪ hits V := by
  ext y
  simp [hits, exists_or]

private lemma integral_hits (t : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (hUt : U ⊆ Iic (t : ℝ)) :
    (∫ u in (0:ℝ)..t, familyHoldingLaw.real (Prod.mk u ⁻¹' hits U)) =
      log (1 + ∫ x in (0:ℝ)..t, U.indicator exp x) := by
  classical
  let f := U.indicator exp
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b := by
    exact ⟨continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hU,
      continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hU⟩
  let F (u : ℝ) := exp u + ∫ x in u..t, f x
  have hpos {u : ℝ} (hu : u ≤ t) : exp u ≤ F u := le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hu (fun x _ ↦ indicator_nonneg (fun y _ ↦ (exp_pos y).le) x))
  have hFbound (u : ℝ) (hu : u ∈ uIcc 0 (t : ℝ)) : F u ∈ Icc 1 (exp t) := by
    rw [uIcc_of_le t.coe_nonneg] at hu
    refine ⟨(one_le_exp hu.1).trans (hpos hu.2), ?_⟩
    have hle : (∫ x in u..(t : ℝ), f x) ≤ ∫ x in u..(t : ℝ), exp x :=
      intervalIntegral.integral_mono_on hu.2 (hfi u t) (continuous_exp.intervalIntegrable _ _)
        fun x _ ↦ by by_cases h : x ∈ U <;> simp [f, h, (exp_pos _).le]
    rw [integral_exp] at hle
    dsimp [F]; linarith
  let q (x : ℝ) := familyHoldingLaw.real (Prod.mk x ⁻¹' hits U)
  have hm (x : ℝ) : MeasurableSet (Prod.mk x ⁻¹' hits U) :=
    (measurableSet_hits hU).preimage (measurable_const.prodMk measurable_id)
  have hqm : Measurable q := ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left (measurableSet_hits hU))
  have hqi : IntervalIntegrable q volume 0 (t : ℝ) :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hqm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        have hu : 0 ≤ q u := measureReal_nonneg
        change ‖q u‖ ≤ 1
        rw [Real.norm_of_nonneg hu]
        exact measureReal_le_one)
  let W (i : ℕ) (w : ℕ → ℝ) := w i
  have hpr (i : ℕ) : IsProbabilityMeasure (expMeasure ((i:ℝ)+1)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hW (i : ℕ) : HasLaw (W i) (expMeasure ((i:ℝ)+1)) familyHoldingLaw :=
    (measurePreserving_eval_infinitePi (fun j : ℕ ↦ expMeasure ((j:ℝ)+1)) i).hasLaw
  have hInd : iIndepFun W familyHoldingLaw := iIndepFun_infinitePi (X := fun _ ↦ id)
    (P := fun j : ℕ ↦ expMeasure ((j:ℝ)+1)) (fun _ ↦ measurable_id)
  have hder (u : ℝ) (hu : u ≤ t) : (exp u - f u) / F u = 1 - q u := by
    by_cases hx : u ∈ U
    · have hall : Prod.mk u ⁻¹' hits U = univ := eq_univ_of_forall fun _ ↦
        ⟨0, by simpa using hx⟩
      simp [q, f, hx, hall]
    · have hset : (Prod.mk u ⁻¹' hits U)ᶜ = {ω | ∀ j, u + arrivalTime W (j+1) ω ≤ t →
            u + arrivalTime W (j+1) ω ∉ U} := by
        ext ω
        change (¬ ∃ j, u + (∑ i ∈ Finset.range j, ω i) ∈ U) ↔ _
        constructor
        · intro hn j _ hj; exact hn ⟨j+1,hj⟩
        · intro hn ⟨j,hj⟩
          cases j with
          | zero => simp [hx] at hj
          | succ i => exact hn i (hUt hj) hj
      have hp := prob_no_descendant_birth hW hInd u t hu hU
      rw [← hset, measureReal_compl (hm u), probReal_univ] at hp
      simpa [f, hx, F, q] using hp.symm
  have hF : AbsolutelyContinuousOnInterval F 0 (t : ℝ) := by
    have htail := ((hfi 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := (t : ℝ))
      (by simp)).fun_neg
    have hE : AbsolutelyContinuousOnInterval exp 0 (t : ℝ) :=
      contDiff_exp.contDiffOn.absolutelyContinuousOnInterval
    simpa only [F, intervalIntegral.integral_symm (t : ℝ)] using hE.fun_add htail
  have hl : ContDiffOn ℝ 1 log (Icc 1 (exp t)) :=
    fun _ hx ↦ (contDiffAt_log.mpr (by linarith [hx.1])).contDiffWithinAt
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hlog := hK.comp_absolutelyContinuousOnInterval (fun u hu ↦ hFbound u hu) hF
  have hd : ∀ᵐ u : ℝ, u ∈ uIcc 0 (t : ℝ) → HasDerivAt (log ∘ F) (1 - q u) u := by
    filter_upwards [(hfi 0 t).ae_hasDerivAt_integral] with u hD hu
    have htD := (hD hu t (by simp)).fun_neg
    have ha : HasDerivAt F (exp u-f u) u := by
      simpa only [F, intervalIntegral.integral_symm (t : ℝ), sub_eq_add_neg] using
        (hasDerivAt_exp u).fun_add htD
    have hne : F u ≠ 0 := by linarith [(hFbound u hu).1]
    have hdu := (hasDerivAt_log hne).comp u ha
    rw [← hder u ((uIcc_of_le t.coe_nonneg ▸ hu).2)]
    convert hdu using 1
    ring
  have he : (∫ u in (0:ℝ)..t, 1 - q u) = log (F t) - log (F 0) := by
    change _ = (log ∘ F) t - (log ∘ F) 0
    rw [← hlog.integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (hd.mono fun u hdu hu ↦
      (hdu (uIoc_subset_uIcc hu)).deriv.symm)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hqi, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero] at he
  simpa only [F, intervalIntegral.integral_same, add_zero, log_exp, exp_zero] using
    (show (∫ u in (0:ℝ)..t, q u) = log (F 0) by
      have ht' : log (F t) = t := by simp [F]
      linarith only [he, ht'])

/-- If a mark can only occur for immigrants arriving no later than `t` on nonnegative holding
histories, its prefix count almost surely equals the cardinality over all immigrant indices.

Sources: derived here from the Poisson immigration construction of da Silva, Jamshidpey and
Tavaré, arXiv:2210.07307v2, §2. -/
public theorem IsYuleImmigration.ae_familyMarkCount_eq_ncard {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) (t : ℝ≥0) (A : Set (ℝ × (ℕ → ℝ)))
    (hA : ∀ x w, (∀ i, 0 ≤ w i) → (x, w) ∈ A → x ≤ t) :
    familyMarkCount T E t A =ᵐ[P] fun ω ↦
      {k | (arrivalTime T (k+1) ω, fun j ↦ E k j ω) ∈ A}.ncard := by
  classical
  have hn : ∀ᵐ ω ∂P, ∀ k j, 0 ≤ E k j ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
    have hp := ae_interarrival_pos (r := (j : ℝ≥0)+1) (by positivity)
      (T := fun _ : ℕ ↦ E k j) (P := P) (fun _ ↦ by simpa using h.hasLaw_holding k j)
    filter_upwards [hp] with ω hh using (hh 0).le
  filter_upwards [hn, (h.isPoissonProcess_count hθ).ae_monotone,
    ae_interarrival_pos hθ h.hasLaw_interarrival] with ω hω hm hp
  let N := count T t ω
  let p (k : ℕ) := (arrivalTime T (k+1) ω, fun j ↦ E k j ω) ∈ A
  have hlt (k : ℕ) (hk : p k) : k < N := by
    have hle := hA _ _ (hω k) hk
    have hx : 0 ≤ arrivalTime T (k+1) ω := Finset.sum_nonneg fun j _ ↦ (hp j).le
    have hh := (isLeast_count_arrivalTime hp (k+1)).1
    exact (show k+1 ≤ count T ⟨_,hx⟩ ω from hh).trans (hm (show (⟨_,hx⟩ : ℝ≥0) ≤ t from hle))
  have he : {k | p k} = ((Finset.range N).filter p : Finset ℕ) := by
    ext k; simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨hlt k hk,hk⟩, And.right⟩
  change _ = {k | p k}.ncard
  rw [he, ncard_coe_finset, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : p k <;> simp_all [p, indicator]

private lemma exp_weight_window {t : ℝ≥0} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    (∫ x in (0:ℝ)..t, (Ioo a b).indicator exp x) = exp b - exp a := by
  have hs : Ioo a b ⊆ Ioc 0 (t : ℝ) := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hs, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_exp]

private lemma hits_supported {t : ℝ≥0} {U : Set ℝ} (hU : U ⊆ Iic (t : ℝ)) (x : ℝ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : (x, w) ∈ hits U) : x ≤ t := by
  obtain ⟨j,hj⟩ := h
  have hv := hU hj
  have hn := Finset.sum_nonneg (s := Finset.range j) (fun i _ ↦ hw i)
  exact (le_add_of_nonneg_right hn).trans hv

/-- For `0 ≤ a < b` and immigration rate `θ > 0`, the number of families observable in `(a,b)`
has the Poisson law with mean `θ log (exp b - exp a + 1)`, counting the founding immigrant as
a birth.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3, Corollary 1. -/
public theorem IsYuleImmigration.hasLaw_observableCount_window {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    HasLaw (observableCount T E a b) (poissonMeasure
      ((θ:ℝ) * log (exp b-exp a+1)).toNNReal) P := by
  let t : ℝ≥0 := ⟨b, ha.trans hab.le⟩
  let U := Ioo a b
  have hUb : U ⊆ Iic (t : ℝ) := fun _ hx ↦ hx.2.le
  let A (_ : Unit) := hits U
  have hl := h.hasLaw_familyMarkCount hθ t A (fun _ ↦ measurableSet_hits measurableSet_Ioo)
    (fun i j hne ↦ (hne (Subsingleton.elim i j)).elim)
  have hrate := integral_hits t measurableSet_Ioo hUb
  rw [exp_weight_window ha hab.le (by rfl : b ≤ (t : ℝ)), add_comm] at hrate
  have hcoord := (measurePreserving_eval (fun i ↦ poissonMeasure (((θ:ℝ) * ∫ x in (0:ℝ)..t,
    familyHoldingLaw.real (Prod.mk x ⁻¹' A i)).toNNReal)) ()).hasLaw.comp hl
  change HasLaw (familyMarkCount T E t (hits U)) _ P at hcoord
  change HasLaw _ (poissonMeasure (((θ:ℝ) * ∫ x in (0:ℝ)..t,
    familyHoldingLaw.real (Prod.mk x ⁻¹' hits U)).toNNReal)) _ at hcoord
  rw [hrate] at hcoord
  exact hcoord.congr (h.ae_familyMarkCount_eq_ncard hθ t (hits U) (hits_supported hUb)).symm

/-- Lebesgue measure on immigration times in `(0,t]` times the law of one Yule holding history;
its masses are the mark intensities per unit immigration rate.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3, marking in Lemmas 1–2. -/
private noncomputable abbrev historyMeasure (t : ℝ≥0) :=
  (volume.restrict (Ioc 0 (t : ℝ))).prod familyHoldingLaw

private lemma integral_as_mass {A : Set (ℝ × (ℕ → ℝ))} (hm : MeasurableSet A) (t : ℝ≥0) :
    (∫ x in (0:ℝ)..t, familyHoldingLaw.real (Prod.mk x ⁻¹' A)) = (historyMeasure t).real A := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hm)).aestronglyMeasurable]
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), historyMeasure,
    Measure.prod_apply hm]

private lemma cov_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hx : X =ᵐ[P] X') (hy : Y =ᵐ[P] Y') : cov[X,Y;P] = cov[X',Y';P] := by
  unfold ProbabilityTheory.covariance
  rw [integral_congr_ae hx, integral_congr_ae hy]
  apply integral_congr_ae
  filter_upwards [hx,hy] with ω h₁ h₂ using by rw [h₁,h₂]

private lemma cov_shared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Fin 3 → Ω → ℕ) (r : Fin 3 → ℝ≥0) (hZ : ∀ i, HasLaw (Z i) (poissonMeasure (r i)) P)
    (hi : iIndepFun Z P) :
    cov[fun ω ↦ (Z 0 ω:ℝ) + Z 1 ω, fun ω ↦ (Z 0 ω:ℝ) + Z 2 ω;P] = r 0 := by
  let Y (i : Fin 3) (ω : Ω) : ℝ := Z i ω
  have hm (i : Fin 3) : MemLp (Y i) 2 P := (hZ i).memLp_comp
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_natCast_sq_poissonMeasure _))
  have hcov (i j : Fin 3) (hij : i ≠ j) : cov[Y i,Y j;P] = 0 :=
    ((hi.indepFun hij).comp (measurable_from_nat (f := fun n ↦ (n:ℝ)))
      (measurable_from_nat (f := fun n ↦ (n:ℝ)))).covariance_eq_zero (hm i) (hm j)
  have hvar : Var[Y 0;P] = r 0 := by
    have hh := variance_map (X := fun n : ℕ ↦ (n:ℝ)) (measurable_from_nat.aemeasurable)
      (hZ 0).aemeasurable
    rw [(hZ 0).map_eq] at hh
    exact hh.symm.trans (variance_natCast_poissonMeasure _)
  change cov[Y 0 + Y 1, Y 0 + Y 2;P] = _
  rw [covariance_add_left (hm 0) (hm 1) ((hm 0).add (hm 2)),
    covariance_add_right (hm 0) (hm 0) (hm 2), covariance_add_right (hm 1) (hm 0) (hm 2),
    hcov 0 2 (by decide), hcov 1 0 (by decide), hcov 1 2 (by decide), covariance_self
      (hm 0).aemeasurable, hvar]
  ring

private lemma mark_inter_add_sdiff {Ω : Type*} (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ)
    (t : ℝ≥0) (A B : Set (ℝ × (ℕ → ℝ))) (ω : Ω) :
    familyMarkCount T E t (A ∩ B) ω + familyMarkCount T E t (A \ B) ω =
      familyMarkCount T E t A ω := by
  classical
  unfold familyMarkCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let p := (arrivalTime T (k+1) ω, fun j ↦ E k j ω)
  change (A ∩ B).indicator 1 p + (A \ B).indicator 1 p = A.indicator 1 p
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [ha,hb]

/-- For `0 ≤ a < b ≤ c < d`, put `x = exp b - exp a` and `y = exp d - exp c`. The counts of
families observed in both windows, only `(a,b)`, and only `(c,d)` are independent Poisson
variables, with respective rates `θ log ((1+x)(1+y)/(1+x+y))`, `θ log ((1+x+y)/(1+y))`,
and `θ log ((1+x+y)/(1+x))`. The covariance of the two total counts is the first rate and is
strictly positive for positive immigration rate `θ`, including when `b = c`.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3, Theorem 1 and Corollary 2. -/
public theorem IsYuleImmigration.two_windows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P)
    (hθ : 0 < θ) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    let K : Ω → ℕ := fun ω ↦ {k | IsObservable T E k a b ω ∧ IsObservable T E k c d ω}.ncard
    let L : Ω → ℕ := fun ω ↦ {k | IsObservable T E k a b ω ∧ ¬IsObservable T E k c d ω}.ncard
    let R : Ω → ℕ := fun ω ↦ {k | ¬IsObservable T E k a b ω ∧ IsObservable T E k c d ω}.ncard
    let x := exp b - exp a
    let y := exp d - exp c
    iIndepFun ![K,L,R] P ∧
      HasLaw K (poissonMeasure ((θ:ℝ)*log ((x+1)*(y+1)/(y+x+1))).toNNReal) P ∧
      HasLaw L (poissonMeasure ((θ:ℝ)*log ((y+x+1)/(y+1))).toNNReal) P ∧
      HasLaw R (poissonMeasure ((θ:ℝ)*log ((y+x+1)/(x+1))).toNNReal) P ∧
      cov[fun ω ↦ (observableCount T E a b ω:ℝ), fun ω ↦ (observableCount T E c d ω:ℝ);P] =
        θ*log ((x+1)*(y+1)/(y+x+1)) ∧
      0 < cov[fun ω ↦ (observableCount T E a b ω:ℝ), fun ω ↦ (observableCount T E c d ω:ℝ);P] := by
  classical
  dsimp only
  have := h.isProbabilityMeasure hθ
  let t : ℝ≥0 := ⟨d, by linarith⟩
  let U := Ioo a b
  let V := Ioo c d
  let A := hits U
  let B := hits V
  let C : Fin 3 → Set (ℝ × (ℕ → ℝ)) := ![A ∩ B, A \ B, B \ A]
  have hA : MeasurableSet A := measurableSet_hits measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_hits measurableSet_Ioo
  have hm (i : Fin 3) : MeasurableSet (C i) := by
    fin_cases i <;> first | exact hA.inter hB | exact hA.diff hB | exact hB.diff hA
  have hd : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [C, Set.disjoint_left]
  have hr (i : Fin 3) := integral_as_mass (hm i) t
  let μ := historyMeasure t
  let r (i : Fin 3) := ((θ:ℝ) * μ.real (C i)).toNNReal
  let Z (i : Fin 3) := familyMarkCount T E t (C i)
  have hh := h.hasLaw_familyMarkCount hθ t C hm hd
  simp_rw [hr] at hh
  have hlaw (i : Fin 3) : HasLaw (Z i) (poissonMeasure (r i)) P :=
    (measurePreserving_eval (fun i ↦ poissonMeasure (r i)) i).hasLaw.comp hh
  have hind : iIndepFun Z P := (iIndepFun_iff_hasLaw_pi_pi hlaw).mpr hh
  have hu : U ⊆ Iic (t:ℝ) := fun _ hx ↦ hx.2.le.trans (hbc.trans hcd.le)
  have hv : V ⊆ Iic (t:ℝ) := fun _ hx ↦ hx.2.le
  have hdis : Disjoint U V := Set.disjoint_left.mpr fun _ hx hy ↦
    hx.2.not_ge (hbc.trans hy.1.le)
  let x := exp b - exp a
  let y := exp d - exp c
  have hx : 0 < x := sub_pos.mpr (exp_lt_exp.mpr hab)
  have hy : 0 < y := sub_pos.mpr (exp_lt_exp.mpr hcd)
  have wu := exp_weight_window ha hab.le (hbc.trans hcd.le : b ≤ (t:ℝ))
  have wv := exp_weight_window (t := t) (a := c) (b := d) (ha.trans (hab.le.trans hbc)) hcd.le
    (show d ≤ (t : ℝ) by rfl)
  have wuv : (∫ u in (0:ℝ)..t, (U ∪ V).indicator exp u) = x+y := by
    rw [Set.indicator_union_of_disjoint hdis]
    change (∫ u in (0:ℝ)..t, U.indicator exp u + V.indicator exp u) = x+y
    have hi (W : Set ℝ) (mW : MeasurableSet W) :
        IntervalIntegrable (W.indicator exp) volume 0 (t : ℝ) :=
      ⟨continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator mW,
        continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator mW⟩
    rw [intervalIntegral.integral_add (hi U measurableSet_Ioo) (hi V measurableSet_Ioo), wu, wv]
  have mA : μ.real A = log (x+1) := by
    rw [← integral_as_mass hA t, integral_hits t measurableSet_Ioo hu, wu, add_comm]
  have mB : μ.real B = log (y+1) := by
    rw [← integral_as_mass hB t, integral_hits t measurableSet_Ioo hv, wv, add_comm]
  have mU : μ.real (A ∪ B) = log (y+x+1) := by
    change μ.real (hits U ∪ hits V) = _
    rw [← hit_union,
      ← integral_as_mass (measurableSet_hits (measurableSet_Ioo.union measurableSet_Ioo)) t,
      integral_hits t (measurableSet_Ioo.union measurableSet_Ioo) (union_subset hu hv), wuv]
    congr 1; ring
  have mi := measureReal_union_add_inter (μ := μ) (s := A) hB
  have ml := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have mr := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
  rw [inter_comm B A] at mr
  let k := log ((x+1)*(y+1)/(y+x+1))
  have hk : μ.real (C 0) = k := by
    dsimp only [k]
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    change μ.real (A ∩ B) = _; linarith only [mi,mA,mB,mU]
  have hL : μ.real (C 1) = log ((y+x+1)/(y+1)) := by
    rw [log_div (by positivity) (by positivity)]; change μ.real (A \ B) = _
    linarith only [ml,mi,mA,mB,mU]
  have hR : μ.real (C 2) = log ((y+x+1)/(x+1)) := by
    rw [log_div (by positivity) (by positivity)]; change μ.real (B \ A) = _
    linarith only [mr,mi,mA,mB,mU]
  have hrc (i : Fin 3) : (r i:ℝ) = θ * μ.real (C i) := Real.coe_toNNReal _ (by positivity)
  have hke := h.ae_familyMarkCount_eq_ncard hθ t (C 0)
    (fun x w hw hh ↦ hits_supported hu x w hw hh.1)
  have hle := h.ae_familyMarkCount_eq_ncard hθ t (C 1)
    (fun x w hw hh ↦ hits_supported hu x w hw hh.1)
  have hre := h.ae_familyMarkCount_eq_ncard hθ t (C 2)
    (fun x w hw hh ↦ hits_supported hv x w hw hh.1)
  let X : Fin 3 → Ω → ℕ :=
    ![fun ω ↦ {j | IsObservable T E j a b ω ∧ IsObservable T E j c d ω}.ncard,
    fun ω ↦ {j | IsObservable T E j a b ω ∧ ¬IsObservable T E j c d ω}.ncard,
    fun ω ↦ {j | ¬IsObservable T E j a b ω ∧ IsObservable T E j c d ω}.ncard]
  have heq (i : Fin 3) : Z i =ᵐ[P] X i := by
    fin_cases i
    · exact hke
    · exact hle
    · refine hre.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
      change {j | IsObservable T E j c d ω ∧ ¬IsObservable T E j a b ω}.ncard =
        {j | ¬IsObservable T E j a b ω ∧ IsObservable T E j c d ω}.ncard
      exact congrArg Set.ncard (Set.ext fun _ ↦ and_comm)
  have hcl (i : Fin 3) := (hlaw i).congr (heq i).symm
  have hsA := h.ae_familyMarkCount_eq_ncard hθ t A (hits_supported hu)
  have hsB := h.ae_familyMarkCount_eq_ncard hθ t B (hits_supported hv)
  have hsum1 : (fun ω ↦ (observableCount T E a b ω:ℝ)) =ᵐ[P] fun ω ↦ (Z 0 ω:ℝ) + Z 1 ω := by
    filter_upwards [hsA] with ω hω
    change _ = (familyMarkCount T E t (A ∩ B) ω:ℝ) + familyMarkCount T E t (A \ B) ω
    rw [← Nat.cast_add, mark_inter_add_sdiff]; exact_mod_cast hω.symm
  have hsum2 : (fun ω ↦ (observableCount T E c d ω:ℝ)) =ᵐ[P] fun ω ↦ (Z 0 ω:ℝ) + Z 2 ω := by
    filter_upwards [hsB] with ω hω
    change _ = (familyMarkCount T E t (A ∩ B) ω:ℝ) + familyMarkCount T E t (B \ A) ω
    rw [← Nat.cast_add, inter_comm A B, mark_inter_add_sdiff]; exact_mod_cast hω.symm
  have hco := (cov_ae hsum1 hsum2).trans (cov_shared Z r hlaw hind)
  rw [hrc, hk] at hco
  refine ⟨hind.congr heq, ?_, ?_, ?_, hco, ?_⟩
  · simpa [r, hk, k, x, y, X] using hcl 0
  · simpa [r, hL, x, y, X] using hcl 1
  · simpa [r, hR, x, y, X] using hcl 2
  · rw [hco]
    apply mul_pos (NNReal.coe_pos.mpr hθ)
    exact log_pos ((one_lt_div (by positivity : 0 < y+x+1)).mpr (by nlinarith [mul_pos hx hy]))

end Domains.Biology.PopulationGenetics.YuleImmigration
