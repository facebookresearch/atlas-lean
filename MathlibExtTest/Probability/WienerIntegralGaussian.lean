/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WienerIntegralGaussian
import MathlibExt.Probability.BrownianQuadraticVariation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Wiener integrals for a stopped coordinate process

One integrand is constant and one is an indicator of the second half of the observation
interval. Their integrals are correlated rather than independent. The driver is constant
after the observation time, so it does not have Brownian increments on the whole half-line.
-/

namespace MathlibExtTest.Probability.WienerIntegralGaussian

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open MathlibExt.Probability.WienerIntegralGaussianWanted
open scoped NNReal ENNReal ProbabilityTheory

private abbrev Paths := ℝ≥0 → ℝ
private def coordinate (t : ℝ≥0) (ω : Paths) := ω t
private noncomputable def stopped (t : ℝ≥0) (ω : Paths) := ω (min t 2)
private def history :=
  Filtration.natural coordinate (fun t ↦ (measurable_pi_apply t).stronglyMeasurable)
private noncomputable def late : ℝ → ℝ := (Ioc 1 2).indicator (fun _ ↦ 1)
private noncomputable def tests : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, late]
private noncomputable def value (P : Measure Paths) (f : ℝ → ℝ) :=
  itoIntegral P history stopped (fun u _ ↦ f u) 2

private lemma through {P : Measure Paths} (pre : IsPreBrownianReal coordinate P) :
    IsPreBrownianRealOn stopped P 2 ∧ (∀ t ≤ 2, Measurable[history t] (stopped t)) ∧
    ∀ s t : ℝ≥0, s ≤ t → t ≤ 2 → Indep
      (MeasurableSpace.comap (fun ω ↦ stopped t ω - stopped s ω) inferInstance) (history s) P := by
  have eq (u : ℝ≥0) (hu : u ≤ 2) : stopped u = coordinate u := by
    funext ω; simp [stopped, coordinate, hu]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [stopped, coordinate] using pre.eval_zero_ae_eq_zero
  · intro s t h ht
    have e : nndist (t : ℝ) (s : ℝ) = t - s := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
        NNReal.coe_sub h]
    rw [eq t ht, eq s (h.trans ht), ← e]
    exact pre.hasLaw_sub t s
  · intro t ht; rw [eq t ht]
    exact ((Filtration.stronglyAdapted_natural (u := coordinate)
      (fun t ↦ (measurable_pi_apply t).stronglyMeasurable)) t).measurable
  · intro s t h ht
    simpa only [stopped, coordinate, min_eq_left ht, min_eq_left (h.trans ht), history]
      using
      pre.indep_natural (fun t ↦ measurable_pi_apply t) s t h

private lemma late_meas : Measurable late := measurable_const.indicator measurableSet_Ioc
private lemma test_meas (i : Fin 2) : Measurable (tests i) := by
  fin_cases i
  · exact measurable_const
  · exact late_meas
private lemma test_mem (i : Fin 2) : MemLp (tests i) 2 (volume.restrict (Ioc (0 : ℝ) 2)) := by
  apply MemLp.of_bound (test_meas i).aestronglyMeasurable 1 (Eventually.of_forall _)
  intro u; fin_cases i
  · norm_num [tests]
  · by_cases hu : u ∈ Ioc (1 : ℝ) 2 <;> simp [tests, late, hu]
private lemma late_int : (∫ t in Ioc (0 : ℝ) 2, late t) = 1 := by
  rw [late, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc (by norm_num) le_rfl),
    setIntegral_const, Real.volume_real_Ioc]; norm_num
private lemma late_sq (x : ℝ) : late x ^ 2 = late x := by
  by_cases hx : x ∈ Ioc (1 : ℝ) 2 <;> simp [late, hx]

-- Both marginal laws (variances 2 and 1) and the nonzero off-diagonal covariance 1.
example : ∃ P : Measure Paths, ¬IsPreBrownianReal stopped P ∧
    HasGaussianLaw (fun ω i ↦ value P (tests i) ω) P ∧
    HasLaw (value P (tests 0)) (gaussianReal 0 2) P ∧
    HasLaw (value P (tests 1)) (gaussianReal 0 1) P ∧
    cov[value P (tests 0), value P (tests 1); P] = 1 := by
  obtain ⟨P, pre⟩ := exists_isPreBrownianReal_eval
  have hpre : IsPreBrownianReal coordinate P := pre
  obtain ⟨hB, hF, hi⟩ := through hpre
  have h := wiener_integral_gaussian.1 2 stopped tests hB hF hi test_meas test_mem
  refine ⟨P, ?_, h.2.1, ?_, ?_, ?_⟩
  · intro h'; have e := h'.integral_sub_sq (r := 2) (v := 3) (by norm_num)
    norm_num [stopped] at e
  · have e : (∫ u in Ioc (0 : ℝ) 2, tests 0 u ^ 2) = 2 := by
      norm_num [tests, setIntegral_const, Real.volume_real_Ioc]
    have l := h.2.2.2.2 0; simpa only [NNReal.coe_ofNat, e, Real.toNNReal_ofNat, value] using l
  · have e : (∫ u in Ioc (0 : ℝ) 2, tests 1 u ^ 2) = 1 := by
      change (∫ u in Ioc (0 : ℝ) 2, late u ^ 2) = 1; simpa only [late_sq] using late_int
    have l := h.2.2.2.2 1; simpa only [NNReal.coe_ofNat, e, Real.toNNReal_one, value] using l
  · have c := h.2.2.2.1 0 1
    change cov[value P (tests 0), value P (tests 1); P] = ∫ u in Ioc (0 : ℝ) 2, 1 * late u at c
    simpa only [one_mul, late_int] using c

-- Changing a measurable integrand at the interior time 1 does not change its integral.
example {P : Measure Paths} (pre : IsPreBrownianReal coordinate P) :
    let spike := ({1} : Set ℝ).indicator (fun _ ↦ (17 : ℝ))
    value P (fun _ ↦ 0) =ᵐ[P] value P spike := by
  intro spike; obtain ⟨hB, hF, hi⟩ := through pre
  apply (wiener_integral_gaussian.2.2 stopped _ spike hB hF hi measurable_const
    (measurable_const.indicator (measurableSet_singleton 1)) (memLp_const 0) _).2
  have avoid : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae (s := Ioc (0 : ℝ) 2) avoid] with x hx
  exact (indicator_of_notMem (s := ({1} : Set ℝ)) hx _).symm


-- Countably many independent stopped paths, observed with the common product filtration.
private abbrev Family := ℕ → Paths
private def jointPast : Filtration ℝ≥0 (inferInstance : MeasurableSpace Family) where
  seq t := @MeasurableSpace.pi ℕ (fun _ ↦ Paths) (fun _ ↦ history t)
  mono' := fun _ _ h ↦ iSup_mono (fun _ ↦ MeasurableSpace.comap_mono (history.mono h))
  le' := fun t ↦ iSup_mono (fun _ ↦ MeasurableSpace.comap_mono (history.le t))

private lemma rectangle {P : Measure Paths} [IsProbabilityMeasure P]
    (j : ℕ) (s : Finset ℕ) (hj : j ∉ s) (B : ℕ → Set Paths)
    (hB : ∀ k ∈ s, MeasurableSet (B k)) (A : Set Paths) (ha : MeasurableSet A) :
    Measure.infinitePi (fun _ : ℕ ↦ P) (((fun ω : Family ↦ ω j) ⁻¹' A) ∩ (s : Set ℕ).pi B) =
      P A * ∏ k ∈ s, P (B k) := by
  classical
  let C := Function.update B j A
  have eq : ((fun ω : Family ↦ ω j) ⁻¹' A) ∩ (s : Set ℕ).pi B =
      ((insert j s : Finset ℕ) : Set ℕ).pi C := by
    ext ω; simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_insert]
    constructor
    · rintro ⟨aj, other⟩ k (rfl | hk)
      · simpa [C] using aj
      · simpa [C, Function.update_of_ne (ne_of_mem_of_not_mem hk hj)] using other k hk
    · intro h; refine ⟨by simpa [C] using h j (Or.inl rfl), fun k hk ↦ ?_⟩
      simpa [C, Function.update_of_ne (ne_of_mem_of_not_mem hk hj)] using h k (Or.inr hk)
  rw [eq, Measure.infinitePi_pi, Finset.prod_insert hj]; simp only [C, Function.update_self]
  · congr 1; apply Finset.prod_congr rfl
    intro k hk; rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hj)]
  · intro k hk; rcases Finset.mem_insert.mp hk with rfl | h
    · simpa [C] using ha
    · simpa [C, Function.update_of_ne (ne_of_mem_of_not_mem h hj)] using hB k h

private lemma joint_indep {P : Measure Paths} [IsProbabilityMeasure P] {s : ℝ≥0}
    {D : Paths → ℝ} (hm : Measurable D)
    (hi : Indep (MeasurableSpace.comap D inferInstance) (history s) P) (j : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : Family ↦ D (ω j)) inferInstance) (jointPast s)
      (Measure.infinitePi (fun _ : ℕ ↦ P)) := by
  classical
  let e := fun (ω : Family) ↦ ω j
  let C := squareCylinders (fun _ : ℕ ↦ {a : Set Paths | MeasurableSet[history s] a})
  apply IndepSets.indep (p1 := {a | MeasurableSet[MeasurableSpace.comap (D ∘ e) inferInstance] a})
    (p2 := C)
    (hm.comp (measurable_pi_apply j)).comap_le (jointPast.le s)
    (@isPiSystem_measurableSet _ (MeasurableSpace.comap (D ∘ e) inferInstance))
    (isPiSystem_squareCylinders (fun _ ↦ @isPiSystem_measurableSet _ (history s))
      (fun _ ↦ @MeasurableSet.univ _ (history s)))
    (@MeasurableSpace.generateFrom_measurableSet _
      (MeasurableSpace.comap (D ∘ e) inferInstance)).symm
    (@generateFrom_squareCylinders ℕ (fun _ ↦ Paths) (fun _ ↦ history s)).symm
  rw [IndepSets_iff]
  rintro _ _ ⟨U, hU, rfl⟩ ⟨K, B, hB, rfl⟩
  let A := D ⁻¹' U
  have mA : MeasurableSet A := hm hU
  let R := K.erase j
  have hj : j ∉ R := by simp [R]
  let E := if j ∈ K then B j else univ
  have mE : MeasurableSet[history s] E := by
    dsimp [E]; split_ifs <;> first | exact hB j trivial | exact MeasurableSet.univ
  have mE' := history.le s E mE
  have mB (k) (_hk : k ∈ R) : MeasurableSet (B k) := history.le s _ (hB k trivial)
  have eq : (K : Set ℕ).pi B = (e ⁻¹' E) ∩ (R : Set ℕ).pi B := by
    ext ω; simp only [Set.mem_pi, Finset.mem_coe, mem_inter_iff, mem_preimage, R, Finset.mem_erase]
    constructor
    · intro all
      exact ⟨by dsimp [e, E]; split_ifs with mem; exacts [all j mem, trivial],
        fun k h ↦ all k h.2⟩
    · rintro ⟨ej, r⟩ k hk; by_cases eq : k=j
      · subst k; simpa [E, hk, e] using ej
      · exact r k ⟨eq, hk⟩
  change Measure.infinitePi _ ((e ⁻¹' A) ∩ (K : Set ℕ).pi B) =
    Measure.infinitePi _ (e ⁻¹' A) * Measure.infinitePi _ ((K : Set ℕ).pi B)
  rw [eq, ← inter_assoc, ← preimage_inter, rectangle j R hj B mB _ (mA.inter mE'),
    rectangle j R hj B mB E mE']
  have single := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j).measure_preimage
    mA.nullMeasurableSet
  rw [show Measure.infinitePi _ (e ⁻¹' A) = P A from single,
    (Indep_iff _ _ _).mp hi A E (hU.preimage (comap_measurable ..)) mE, mul_assoc]

-- The even coordinates use the full interval (variance 2); the odd coordinates use only its
-- second half (variance 1). Independence survives although the laws are not all identical.
example : ∃ P : Measure Family, let W := fun (j : ℕ) (t : ℝ≥0) (ω : Family) ↦ stopped t (ω j)
    let g := fun j : ℕ ↦ if Even j then tests 0 else tests 1
    let Z := fun j ↦ itoIntegral P jointPast (W j) (fun u _ ↦ g j u) 2
    iIndepFun Z P ∧ HasLaw (Z 0) (gaussianReal 0 2) P ∧ HasLaw (Z 1) (gaussianReal 0 1) P := by
  classical
  obtain ⟨P, pre⟩ := exists_isPreBrownianReal_eval
  have hP : IsPreBrownianReal coordinate P := pre
  let := pre.isGaussianProcess.isProbabilityMeasure
  let Q := Measure.infinitePi (fun _ : ℕ ↦ P)
  refine ⟨Q, ?_⟩; intro W g Z
  obtain ⟨hB, hF, hi⟩ := through hP
  have push j := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j
  have localB j : IsPreBrownianRealOn (W j) Q 2 := by
    refine ⟨(push j).quasiMeasurePreserving.ae hB.1, fun s t hs ht ↦ ?_⟩
    exact (hB.2 s t hs ht).comp (push j).hasLaw
  have adapted (j : ℕ) (t : ℝ≥0) (ht : t ≤ 2) : Measurable[jointPast t] (W j t) :=
    (hF t ht).comp (@measurable_pi_apply ℕ (fun _ ↦ Paths) (fun _ ↦ history t) j)
  have ind (j : ℕ) (s t : ℝ≥0) (hs : s ≤ t) (ht : t ≤ 2) := joint_indep
    (P := P) (D := fun ω ↦ stopped t ω - stopped s ω) (by dsimp [stopped]; fun_prop)
      (hi s t hs ht) j
  have driver : iIndepFun (fun j ω t ↦ W j (min t 2) ω) Q :=
    iIndepFun_infinitePi (fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply _)
  have gm j : Measurable (g j) := by dsimp [g]; split_ifs <;> exact test_meas _
  have gL j : MemLp (g j) 2 (volume.restrict (Ioc (0 : ℝ) 2)) := by
    dsimp [g]; split_ifs <;> exact test_mem _
  have H := wiener_integral_gaussian.2.1 W g localB adapted ind driver gm gL
  refine ⟨H.2.1, ?_, ?_⟩
  · have e : (∫ u in Ioc (0 : ℝ) 2, g 0 u ^ 2) = 2 := by
      norm_num [g, tests, setIntegral_const, Real.volume_real_Ioc]
    simpa only [NNReal.coe_ofNat, e, Real.toNNReal_ofNat, Z] using H.2.2 0
  · have e : (∫ u in Ioc (0 : ℝ) 2, g 1 u ^ 2) = 1 := by
      simp only [g, Nat.not_even_one, ite_false]; change (∫ u in Ioc (0 : ℝ) 2, late u ^ 2) = 1
      simpa only [late_sq] using late_int
    simpa only [NNReal.coe_ofNat, e, Real.toNNReal_one, Z] using H.2.2 1

end MathlibExtTest.Probability.WienerIntegralGaussian
