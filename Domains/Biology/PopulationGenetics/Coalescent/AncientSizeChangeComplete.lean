/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
import MathlibExt.Probability.HellingerDistance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Detecting a population-size change confined to an ancient window

J. Kim, E. Mossel, M. Z. Rácz and N. Ross, *Can one hear the shape of a population history?*,
Theoretical Population Biology 100 (2015), 26–38, doi:10.1016/j.tpb.2014.12.002.
Numbering below refers to arXiv:1402.2424v2.

In §3.3 the advantage is the ordinary (set-supremum) total variation of the observation laws.
Thus `optimal_testError` converts these bounds into error bounds for every measurable classifier
under equal prior odds, with equality at an optimal test. The hypotheses concern *exact* times
for a pair at each independent locus. The two alternatives agree before and after the window.
The reference scale is the background size at zero, also when the window starts at zero.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.HellingerDistance
open MathlibExt.InformationTheory.MeasurePinsker
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate)
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange

namespace WantedExt.Biology.PopulationGenetics.Coalescent.AncientSizeChangeWanted

section Helpers

/-- Tonelli's theorem for a finite product of coordinatewise `ℝ≥0∞`-valued functions on
`Fin n → ℝ`. -/
private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {ρ : Fin n → Measure ℝ}
    [∀ i, SigmaFinite (ρ i)] {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi ρ) =
      ∏ i, ∫⁻ x, f i x ∂(ρ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove ρ 0).symm
    have h1 : ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, f i (x i) ∂(Measure.pi ρ) =
        ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ j : Fin n, f j.succ (x.2 j)
          ∂((ρ 0).prod (Measure.pi (fun j => ρ j.succ))) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      congr 1; ext ⟨y, z⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    have hg : Measurable (fun z : Fin n → ℝ => ∏ j, f j.succ (z j)) :=
      Finset.measurable_prod Finset.univ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [h1, lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih (fun j => hf j.succ), Fin.prod_univ_succ]

/-- The product of measures with densities is the product measure with the product density. -/
private lemma pi_withDensity {n : ℕ} {ρ : Fin n → Measure ℝ} [∀ i, SigmaFinite (ρ i)]
    {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((ρ i).withDensity (f i))] :
    Measure.pi (fun i => (ρ i).withDensity (f i)) =
      (Measure.pi ρ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i => (ρ i).withDensity (f i)) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change ∫⁻ x, ∏ i, f i (x i) ∂((Measure.pi ρ).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, lintegral_fin_nat_prod_eq_prod hf]
  congr 1; ext i
  rw [withDensity_apply _ (hs i)]

/-- For probability measures given by finite measurable densities against a `σ`-finite measure
`ρ`, the squared Hellinger distance equals `1 - ∫ √(f · g) dρ`. -/
private lemma hellingerDist_sq_withDensity_eq {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [SigmaFinite ρ] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ᵐ x ∂ρ, f x ≠ ∞) (hg_top : ∀ᵐ x ∂ρ, g x ≠ ∞)
    [IsProbabilityMeasure (ρ.withDensity f)] [IsProbabilityMeasure (ρ.withDensity g)] :
    hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2 =
      1 - ∫ x, √((f x).toReal * (g x).toReal) ∂ρ := by
  have h1 := hellingerDist_withDensity hf hg hf_top hg_top
  rw [h1, Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))]
  have hlint_f : ∫⁻ x, f x ∂ρ = 1 := by
    have := measure_univ (μ := ρ.withDensity f)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hlint_g : ∫⁻ x, g x ∂ρ = 1 := by
    have := measure_univ (μ := ρ.withDensity g)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hint_f : Integrable (fun x => (f x).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable
      (by rw [hlint_f]; exact ENNReal.one_ne_top)
  have hint_g : Integrable (fun x => (g x).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable
      (by rw [hlint_g]; exact ENNReal.one_ne_top)
  have hif : ∫ x, (f x).toReal ∂ρ = 1 := by
    rw [integral_toReal hf.aemeasurable
        (by filter_upwards [hf_top] with x hx using lt_top_iff_ne_top.2 hx),
      hlint_f, ENNReal.toReal_one]
  have hig : ∫ x, (g x).toReal ∂ρ = 1 := by
    rw [integral_toReal hg.aemeasurable
        (by filter_upwards [hg_top] with x hx using lt_top_iff_ne_top.2 hx),
      hlint_g, ENNReal.toReal_one]
  have hint_sum : Integrable (fun x => (f x).toReal + (g x).toReal) ρ := hint_f.add hint_g
  have hint_fg : Integrable (fun x => √((f x).toReal * (g x).toReal)) ρ := by
    refine (hint_sum.div_const 2).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have ha : 0 ≤ (f x).toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ (g x).toReal := ENNReal.toReal_nonneg
    rw [Real.sqrt_mul ha]
    nlinarith [sq_nonneg (√(f x).toReal - √(g x).toReal), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hpt : (fun x => (√(f x).toReal - √(g x).toReal) ^ 2) =
      fun x => ((f x).toReal + (g x).toReal) - 2 * √((f x).toReal * (g x).toReal) := by
    ext x
    have ha : 0 ≤ (f x).toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ (g x).toReal := ENNReal.toReal_nonneg
    rw [Real.sqrt_mul ha]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hpt, integral_sub hint_sum (hint_fg.const_mul 2), integral_add hint_f hint_g,
    integral_const_mul, hif, hig]
  ring

/-- Product inequality: `1 - ∏ i, (1 - u i) ≤ ∑ i, u i` when `0 ≤ u i ≤ 1`. -/
private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∏ i ∈ s, (1 - u i) ≤ ∑ i ∈ s, u i := by
  classical
  have hprod_le : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ u i) → (∀ i ∈ t, u i ≤ 1) →
      ∏ i ∈ t, (1 - u i) ≤ 1 := by
    intro t ht0 ht1
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ u a := ht0 a (Finset.mem_insert_self a t)
      have ha1 : u a ≤ 1 := ht1 a (Finset.mem_insert_self a t)
      have hpos : 0 ≤ ∏ i ∈ t, (1 - u i) :=
        Finset.prod_nonneg fun i hi => by linarith [ht1 i (Finset.mem_insert_of_mem hi)]
      have hle := iht (fun i hi => ht0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ht1 i (Finset.mem_insert_of_mem hi))
      nlinarith
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have hp := hprod_le s (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hu1 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hu1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Squared TV bound for a product of probability measures with coordinatewise densities. -/
private lemma tv_pi_sq_le_two_sum {L : ℕ} {ρ : Fin L → Measure ℝ} [∀ i, SigmaFinite (ρ i)]
    {f g : Fin L → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hf_top : ∀ i, ∀ᵐ x ∂(ρ i), f i x ≠ ∞) (hg_top : ∀ i, ∀ᵐ x ∂(ρ i), g i x ≠ ∞)
    [∀ i, IsProbabilityMeasure ((ρ i).withDensity (f i))]
    [∀ i, IsProbabilityMeasure ((ρ i).withDensity (g i))] :
    totalVariationDist (Measure.pi fun i => (ρ i).withDensity (f i))
        (Measure.pi fun i => (ρ i).withDensity (g i)) ^ 2 ≤
      2 * ∑ i : Fin L, (1 - ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i)) := by
  set μ := Measure.pi fun i => (ρ i).withDensity (f i)
  set ν := Measure.pi fun i => (ρ i).withDensity (g i)
  have htv : totalVariationDist μ ν ^ 2 ≤ 2 * hellingerDist μ ν ^ 2 := by
    have h := totalVariationDist_div_sqrt_two_le_hellingerDist μ ν
    have h0 : 0 ≤ totalVariationDist μ ν / √2 :=
      div_nonneg totalVariationDist_nonneg (Real.sqrt_nonneg 2)
    have hsq := pow_le_pow_left₀ h0 h 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith
  have hF_meas : Measurable (fun x : Fin L → ℝ => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have hG_meas : Measurable (fun x : Fin L → ℝ => ∏ i, g i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  have hF_top : ∀ᵐ x ∂(Measure.pi ρ), (∏ i, f i (x i)) ≠ ∞ := by
    have hev : ∀ i : Fin L, ∀ᵐ x ∂(Measure.pi ρ), f i (x i) ≠ ∞ := fun i =>
      (Measure.quasiMeasurePreserving_eval ρ i).ae (hf_top i)
    filter_upwards [ae_all_iff.2 hev] with x hx
    exact ENNReal.prod_ne_top fun i _ => hx i
  have hG_top : ∀ᵐ x ∂(Measure.pi ρ), (∏ i, g i (x i)) ≠ ∞ := by
    have hev : ∀ i : Fin L, ∀ᵐ x ∂(Measure.pi ρ), g i (x i) ≠ ∞ := fun i =>
      (Measure.quasiMeasurePreserving_eval ρ i).ae (hg_top i)
    filter_upwards [ae_all_iff.2 hev] with x hx
    exact ENNReal.prod_ne_top fun i _ => hx i
  have hμ_eq : μ = (Measure.pi ρ).withDensity (fun x => ∏ i, f i (x i)) := pi_withDensity hf
  have hν_eq : ν = (Measure.pi ρ).withDensity (fun x => ∏ i, g i (x i)) := pi_withDensity hg
  have : IsProbabilityMeasure ((Measure.pi ρ).withDensity (fun x => ∏ i, f i (x i))) := by
    rw [← hμ_eq]; infer_instance
  have : IsProbabilityMeasure ((Measure.pi ρ).withDensity (fun x => ∏ i, g i (x i))) := by
    rw [← hν_eq]; infer_instance
  have hH : hellingerDist μ ν ^ 2 =
      1 - ∏ i : Fin L, ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i) := by
    rw [hμ_eq, hν_eq, hellingerDist_sq_withDensity_eq hF_meas hG_meas hF_top hG_top]
    congr 1
    rw [← integral_fin_nat_prod_eq_prod]
    refine integral_congr_ae ?_
    filter_upwards [hF_top, hG_top] with x hxF hxG
    have hprod : (∏ i, f i (x i)).toReal * (∏ i, g i (x i)).toReal =
        ∏ i, ((f i (x i)).toReal * (g i (x i)).toReal) := by
      rw [ENNReal.toReal_prod, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    rw [hprod]
    exact Real.sqrt_prod Finset.univ
      (fun i _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hu0 : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      0 ≤ 1 - ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i) := by
    intro i _
    rw [← hellingerDist_sq_withDensity_eq (hf i) (hg i) (hf_top i) (hg_top i)]
    exact sq_nonneg _
  have hu1 : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      1 - ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i) ≤ 1 := by
    intro i _
    have hnn : 0 ≤ ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i) :=
      integral_nonneg fun x => Real.sqrt_nonneg _
    linarith
  have hprod_eq : ∏ i : Fin L, ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i) =
      ∏ i : Fin L, (1 - (1 - ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i))) := by
    congr 1; ext i; ring
  have hbound : hellingerDist μ ν ^ 2 ≤
      ∑ i : Fin L, (1 - ∫ x, √((f i x).toReal * (g i x).toReal) ∂(ρ i)) := by
    rw [hH, hprod_eq]
    exact one_sub_prod_le_sum Finset.univ hu0 hu1
  linarith

/-- On `(-∞, w.start]`, the two pair-time laws agree identically. -/
private lemma restrict_Iic_start_eq (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) :
    P.restrict (Iic w.start) = Q.restrict (Iic w.start) := by
  have h1 := restrict_no_survivor_eq w hP hQ 1
  have hev := congrArg (Measure.map (Function.eval (0 : Fin 1))) h1
  have hmap (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      ((sampleLaw μ 1).restrict (univ.pi fun _ : Fin 1 => Iic w.start)).map
        (Function.eval (0 : Fin 1)) = μ.restrict (Iic w.start) := by
    rw [sampleLaw, Measure.restrict_pi_pi, Measure.pi_map_eval]
    simp [Finset.prod_eq_one]
  simpa only [hmap P, hmap Q] using hev

/-- Inside the window `(w.start, w.start + w.width]`, the pair-time law has an explicit
exponential Lebesgue density. -/
private lemma restrict_Ioc_window_eq_withDensity (w : Window) {c : ℝ} (hc : 0 < c)
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : IsPairTimeLaw (w.history c) P) :
    P.restrict (Ioc w.start (w.start + w.width)) =
      (volume.restrict (Ioc w.start (w.start + w.width))).withDensity (fun t =>
        ENNReal.ofReal (Real.exp (-cumRate w.size w.start) * (c * w.size 0)⁻¹ *
          Real.exp (-(t - w.start) / (c * w.size 0)))) := by
  set T := w.start
  set S := w.width
  set N0 := w.size 0
  set p := Real.exp (-cumRate w.size T)
  set r := (c * N0)⁻¹
  have hN0 : 0 < N0 := w.size_pos 0 le_rfl
  have hr : 0 < r := inv_pos.2 (mul_pos hc hN0)
  have hp : 0 < p := Real.exp_pos _
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.restrict_apply measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases hx : x ≤ T
  · have hemp : Iic x ∩ Ioc T (T + S) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 _; linarith
    rw [hemp, measure_empty, setLIntegral_empty]
  · push Not at hx
    set u := min x (T + S)
    have hTu : T ≤ u := le_min hx.le (by linarith [w.width_pos])
    have huS : u ≤ T + S := min_le_right _ _
    have hinter : Iic x ∩ Ioc T (T + S) = Ioc T u := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, u, le_min_iff]; tauto
    rw [hinter]
    have hLHS_real : P.real (Ioc T u) = p * (1 - Real.exp (-(u - T) / (c * N0))) := by
      have hd : Disjoint (Ioc T u) (Ioi u) :=
        Set.disjoint_left.2 fun t h1 h2 => not_lt.mpr h1.2 h2
      have hadd : P.real (Ioc T u) + P.real (Ioi u) = P.real (Ioi T) := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← measure_union hd measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hTu]
      have h1 : P.real (Ioi u) = P.real (Ioi T) * Real.exp (-(u - T) / (c * N0)) :=
        survival_in_window w hP hTu huS
      have h2 : P.real (Ioi T) = p := survival_at_start w hP
      rw [h2] at h1
      rw [h1, h2] at hadd
      linarith
    have hderiv : ∀ t ∈ uIcc T u,
        HasDerivAt (fun s => -p * Real.exp (-(s - T) / (c * N0)))
          (p * r * Real.exp (-(t - T) / (c * N0))) t := by
      intro t _
      have hlin : HasDerivAt (fun s => -(s - T) / (c * N0)) (-r) t := by
        have h1 : HasDerivAt (fun s => s - T) 1 t := (hasDerivAt_id t).sub_const T
        simpa [r, neg_div, div_eq_mul_inv] using (h1.neg.div_const (c * N0))
      have hexp := hlin.exp
      simpa [mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul (-p)
    have hcont : ContinuousOn (fun t => p * r * Real.exp (-(t - T) / (c * N0))) (uIcc T u) := by
      fun_prop
    have hint : ∫ t in T..u, p * r * Real.exp (-(t - T) / (c * N0)) =
        p * (1 - Real.exp (-(u - T) / (c * N0))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      simp [sub_self, Real.exp_zero]; ring
    have hnonneg : ∀ t, 0 ≤ p * r * Real.exp (-(t - T) / (c * N0)) := fun t => by positivity
    have hion : IntegrableOn (fun t => p * r * Real.exp (-(t - T) / (c * N0))) (Ioc T u) volume :=
      hcont.integrableOn_Icc.mono_set (by
        rw [min_eq_left hTu, max_eq_right hTu]; exact Ioc_subset_Icc_self)
    have hRHS_lint : ∫⁻ t in Ioc T u,
        ENNReal.ofReal (p * r * Real.exp (-(t - T) / (c * N0))) =
        ENNReal.ofReal (p * (1 - Real.exp (-(u - T) / (c * N0)))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hion (Filter.Eventually.of_forall hnonneg),
        ← intervalIntegral.integral_of_le hTu, hint]
    rw [hRHS_lint, ← hLHS_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- After the window `(w.start + w.width, ∞)`, `Q` is a constant scalar multiple of `P`. -/
private lemma restrict_Ioi_end_eq (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) :
    Q.restrict (Ioi (w.start + w.width)) =
      ENNReal.ofReal (Real.exp (w.width / (w.a * w.size 0) - w.width / (w.b * w.size 0))) •
        P.restrict (Ioi (w.start + w.width)) := by
  set T := w.start
  set S := w.width
  set N0 := w.size 0
  set K := Real.exp (S / (w.a * N0) - S / (w.b * N0))
  have hK : 0 < K := Real.exp_pos _
  have hTS : 0 ≤ T + S := by linarith [w.start_nonneg, w.width_pos]
  have htail : ∀ t, T + S ≤ t → Q.real (Ioi t) = K * P.real (Ioi t) := by
    intro t ht
    have hcum (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
        (hμ : IsPairTimeLaw (w.history c) μ) :
        cumRate (w.history c) t =
          cumRate (w.history c) (T + S) + ∫ s in (T + S)..t, (w.size s)⁻¹ := by
      have hhint : IntervalIntegrable (fun s => (w.history c s)⁻¹) volume (T + S) t :=
        (hμ.integrable_inv t (hTS.trans ht)).mono_set (uIcc_subset_uIcc_right (by
          rw [Set.uIcc_of_le (hTS.trans ht)]; exact ⟨hTS, ht⟩))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hμ.integrable_inv (T + S) hTS) hhint
      unfold cumRate
      rw [← hadd]
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro s hs
      have hns : ¬ s < w.start + w.width := not_lt.mpr hs.1.le
      simp [Window.history, hns]
    have hP_end : P.real (Ioi (T + S)) =
        Real.exp (-cumRate w.size T) * Real.exp (-S / (w.a * N0)) := by
      have h1 := survival_in_window w hP (by linarith [w.width_pos] : w.start ≤ w.start + w.width)
        le_rfl
      rw [survival_at_start w hP, add_sub_cancel_left] at h1
      exact h1
    have hQ_end : Q.real (Ioi (T + S)) =
        Real.exp (-cumRate w.size T) * Real.exp (-S / (w.b * N0)) := by
      have h1 := survival_in_window w hQ (by linarith [w.width_pos] : w.start ≤ w.start + w.width)
        le_rfl
      rw [survival_at_start w hQ, add_sub_cancel_left] at h1
      exact h1
    rw [hQ.survival t (hTS.trans ht), hP.survival t (hTS.trans ht),
      hcum w.b Q hQ, hcum w.a P hP, neg_add, neg_add, Real.exp_add, Real.exp_add,
      ← hQ.survival (T + S) hTS, ← hP.survival (T + S) hTS, hQ_end, hP_end]
    dsimp [K]
    rw [sub_eq_add_neg, Real.exp_add, ← neg_div]
    have hcancel : Real.exp (S / (w.a * N0)) * Real.exp (-S / (w.a * N0)) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    calc Real.exp (-cumRate w.size T) * Real.exp (-S / (w.b * N0)) *
          Real.exp (-∫ s in T + S..t, (w.size s)⁻¹)
        = (Real.exp (S / (w.a * N0)) * Real.exp (-S / (w.a * N0))) *
          (Real.exp (-cumRate w.size T) * Real.exp (-S / (w.b * N0)) *
          Real.exp (-∫ s in T + S..t, (w.size s)⁻¹)) := by rw [hcancel, one_mul]
      _ = _ := by ring
  refine Measure.ext_of_Iic _ _ fun x => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  by_cases hx : x ≤ T + S
  · have hemp : Iic x ∩ Ioi (T + S) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [hemp, measure_empty, measure_empty, mul_zero]
  · push Not at hx
    have hinter : Iic x ∩ Ioi (T + S) = Ioc (T + S) x := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]; tauto
    rw [hinter]
    have hQ_eq : Q.real (Ioc (T + S) x) = K * P.real (Ioc (T + S) x) := by
      have hd : Disjoint (Ioc (T + S) x) (Ioi x) :=
        Set.disjoint_left.2 fun t h1 h2 => not_lt.mpr h1.2 h2
      have hPadd : P.real (Ioc (T + S) x) + P.real (Ioi x) = P.real (Ioi (T + S)) := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← measure_union hd measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hx.le]
      have hQadd : Q.real (Ioc (T + S) x) + Q.real (Ioi x) = Q.real (Ioi (T + S)) := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ← measure_union hd measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hx.le]
      have h1 := htail (T + S) le_rfl
      have h2 := htail x hx.le
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _),
      ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_mul hK.le]
    exact congrArg ENNReal.ofReal hQ_eq

/-- Explicit integral of the exponential Bhattacharyya kernel over the window `[T, T + S]`. -/
private lemma integral_window_bhattacharyya (w : Window) :
    ∫ t in Ioc w.start (w.start + w.width),
      Real.exp (-cumRate w.size w.start) *
        √((w.a * w.size 0)⁻¹ * (w.b * w.size 0)⁻¹) *
        Real.exp (-((w.a * w.size 0)⁻¹ + (w.b * w.size 0)⁻¹) / 2 * (t - w.start)) =
      Real.exp (-cumRate w.size w.start) *
        (1 - Real.exp (-(w.width / (2 * w.size 0) * ((w.a + w.b) / (w.a * w.b))))) *
        (2 * √(w.a * w.b) / (w.a + w.b)) := by
  set T := w.start
  set S := w.width
  set N0 := w.size 0
  set p := Real.exp (-cumRate w.size T)
  set la := (w.a * N0)⁻¹
  set lb := (w.b * N0)⁻¹
  set m := (la + lb) / 2
  have ha := w.a_pos
  have hb := w.b_pos
  have hN0 := w.size_pos 0 le_rfl
  have hm : 0 < m := by positivity
  rw [← intervalIntegral.integral_of_le (by linarith [w.width_pos] : T ≤ T + S)]
  have hderiv : ∀ t ∈ uIcc T (T + S),
      HasDerivAt (fun s => -(p * √(la * lb) / m) * Real.exp (-m * (s - T)))
        (p * √(la * lb) * Real.exp (-m * (t - T))) t := by
    intro t _
    have hlin : HasDerivAt (fun s => -m * (s - T)) (-m) t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul (-m)
    have hexp := hlin.exp.const_mul (-(p * √(la * lb) / m))
    convert hexp using 1
    field_simp [hm.ne']
  have hcont : ContinuousOn (fun t => p * √(la * lb) * Real.exp (-m * (t - T)))
      (uIcc T (T + S)) := by
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hrew : (fun t => p * √(la * lb) * Real.exp (-(la + lb) / 2 * (t - T))) =
      (fun t => p * √(la * lb) * Real.exp (-m * (t - T))) := by
    ext t; congr 2; dsimp [m]; ring
  rw [hrew, hint]
  simp only [add_sub_cancel_left, sub_self, mul_zero, Real.exp_zero, mul_one]
  have hmS : -m * S = -(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b))) := by
    dsimp [m, la, lb]; field_simp; ring
  have hratio : √(la * lb) / m = 2 * √(w.a * w.b) / (w.a + w.b) := by
    have hsq : √(la * lb) = (√(w.a * w.b) * N0)⁻¹ := by
      dsimp [la, lb]
      rw [show (w.a * N0)⁻¹ * (w.b * N0)⁻¹ = ((w.a * w.b) * N0 ^ 2)⁻¹ by ring,
        Real.sqrt_inv, Real.sqrt_mul (mul_pos ha hb).le, Real.sqrt_sq hN0.le]
    rw [hsq]
    dsimp [m, la, lb]
    have hab : 0 < w.a + w.b := add_pos ha hb
    have hsqab : √(w.a * w.b) ^ 2 = w.a * w.b := Real.sq_sqrt (mul_pos ha hb).le
    have hsqpos : 0 < √(w.a * w.b) := Real.sqrt_pos.2 (mul_pos ha hb)
    have hmul : (√(w.a * w.b) * N0)⁻¹ * (w.a + w.b) =
        2 * √(w.a * w.b) * (((w.a * N0)⁻¹ + (w.b * N0)⁻¹) / 2) := by
      field_simp [ha.ne', hb.ne', hN0.ne', hsqpos.ne']
      rw [hsqab]; ring
    exact (div_eq_div_iff hm.ne' hab.ne').2 hmul
  rw [hmS]
  calc -(p * √(la * lb) / m) * Real.exp (-(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b)))) -
        -(p * √(la * lb) / m)
      = p * (1 - Real.exp (-(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b))))) *
        (√(la * lb) / m) := by ring
    _ = p * (1 - Real.exp (-(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b))))) *
        (2 * √(w.a * w.b) / (w.a + w.b)) := by rw [hratio]

/-- Helper: single-locus dominating measure and densities for `P` and `Q`, giving exact
Bhattacharyya affinity `1 - exp(-cumRate w.size w.start) * w.windowFactor`. -/
private lemma exists_common_densities (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) :
    ∃ (ρ : Measure ℝ) (_ : IsFiniteMeasure ρ) (f g : ℝ → ℝ≥0∞),
      Measurable f ∧ Measurable g ∧
      (∀ t, f t ≠ ∞) ∧ (∀ t, g t ≠ ∞) ∧
      ρ.withDensity f = P ∧ ρ.withDensity g = Q ∧
      ∫ t, √((f t).toReal * (g t).toReal) ∂ρ =
        1 - Real.exp (-cumRate w.size w.start) * w.windowFactor := by
  set T := w.start
  set S := w.width
  set N0 := w.size 0
  set p := Real.exp (-cumRate w.size T)
  set la := (w.a * N0)⁻¹
  set lb := (w.b * N0)⁻¹
  set K := Real.exp (S / (w.a * N0) - S / (w.b * N0))
  have ha := w.a_pos
  have hb := w.b_pos
  have hN0 := w.size_pos 0 le_rfl
  have hp : 0 < p := Real.exp_pos _
  have hK : 0 < K := Real.exp_pos _
  set A1 : Set ℝ := Iic T
  set A2 : Set ℝ := Ioc T (T + S)
  set A3 : Set ℝ := Ioi (T + S)
  set ρ1 : Measure ℝ := P.restrict A1
  set ρ2 : Measure ℝ := volume.restrict A2
  set ρ3 : Measure ℝ := P.restrict A3
  set ρ : Measure ℝ := ρ1 + ρ2 + ρ3
  have : IsFiniteMeasure ρ2 := ⟨by
    simp only [ρ2, Measure.restrict_apply_univ, Real.volume_Ioc, A2]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  let f : ℝ → ℝ≥0∞ := fun t =>
    if t ≤ T then 1
    else if t ≤ T + S then ENNReal.ofReal (p * la * Real.exp (-(t - T) / (w.a * N0)))
    else 1
  let g : ℝ → ℝ≥0∞ := fun t =>
    if t ≤ T then 1
    else if t ≤ T + S then ENNReal.ofReal (p * lb * Real.exp (-(t - T) / (w.b * N0)))
    else ENNReal.ofReal K
  have hf_meas : Measurable f := by
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    fun_prop
  have hg_meas : Measurable g := by
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    fun_prop
  have hf_top : ∀ t, f t ≠ ∞ := fun t => by
    dsimp [f]; split_ifs <;> simp
  have hg_top : ∀ t, g t ≠ ∞ := fun t => by
    dsimp [g]; split_ifs <;> simp
  have hpart : ∀ μ : Measure ℝ, μ.restrict A1 + μ.restrict A2 + μ.restrict A3 = μ := by
    intro μ
    have hd12 : Disjoint A1 A2 := by
      rw [Set.disjoint_left]; intro t h1 h2; exact not_lt.mpr h1 h2.1
    have hu12 : A1 ∪ A2 = Iic (T + S) := Iic_union_Ioc_eq_Iic (by linarith [w.width_pos])
    have hd123 : Disjoint (Iic (T + S)) A3 := by
      rw [Set.disjoint_left]; intro t h1 h2; exact not_lt.mpr h1 h2
    rw [← Measure.restrict_union hd12 measurableSet_Ioc, hu12,
      ← Measure.restrict_union hd123 measurableSet_Ioi, Iic_union_Ioi, Measure.restrict_univ]
  have hwd_add : ∀ (μ1 μ2 : Measure ℝ) (h : ℝ → ℝ≥0∞),
      (μ1 + μ2).withDensity h = μ1.withDensity h + μ2.withDensity h := by
    intro μ1 μ2 h
    ext s hs
    simp [withDensity_apply _ hs, lintegral_add_measure]
  have hf1 : ρ1.withDensity f = P.restrict A1 := by
    have hae : f =ᵐ[ρ1] 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have ht' : t ≤ T := ht
      simp [f, ht']
    rw [withDensity_congr_ae hae, withDensity_one]
  have hf2 : ρ2.withDensity f = P.restrict A2 := by
    rw [restrict_Ioc_window_eq_withDensity w ha hP]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [f, not_le.mpr ht.1, ht.2, p, la, T, N0]
  have hf3 : ρ3.withDensity f = P.restrict A3 := by
    have hae : f =ᵐ[ρ3] 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : ¬ t ≤ T := by linarith [ht.out, w.width_pos]
      have h2 : ¬ t ≤ T + S := not_le.mpr ht
      simp [f, h1, h2]
    rw [withDensity_congr_ae hae, withDensity_one]
  have hρf : ρ.withDensity f = P := by
    rw [hwd_add, hwd_add, hf1, hf2, hf3, hpart P]
  have hg1 : ρ1.withDensity g = Q.restrict A1 := by
    have hae : g =ᵐ[ρ1] 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have ht' : t ≤ T := ht
      simp [g, ht']
    rw [withDensity_congr_ae hae, withDensity_one]
    exact restrict_Iic_start_eq w hP hQ
  have hg2 : ρ2.withDensity g = Q.restrict A2 := by
    rw [restrict_Ioc_window_eq_withDensity w hb hQ]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [g, not_le.mpr ht.1, ht.2, p, lb, T, N0]
  have hg3 : ρ3.withDensity g = Q.restrict A3 := by
    have hae : g =ᵐ[ρ3] fun _ => ENNReal.ofReal K := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : ¬ t ≤ T := by linarith [ht.out, w.width_pos]
      have h2 : ¬ t ≤ T + S := not_le.mpr ht
      simp [g, h1, h2]
    rw [withDensity_congr_ae hae, withDensity_const, restrict_Ioi_end_eq w hP hQ]
  have hρg : ρ.withDensity g = Q := by
    rw [hwd_add, hwd_add, hg1, hg2, hg3, hpart Q]
  -- Compute the Bhattacharyya integral over ρ = ρ1 + ρ2 + ρ3
  let φ : ℝ → ℝ := fun t => √((f t).toReal * (g t).toReal)
  have hφ_int : Integrable φ ρ := by
    have h1 : Integrable (fun t => (f t).toReal) ρ :=
      integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable (by
        have hlint : ∫⁻ t, f t ∂ρ = 1 := by
          rw [← Measure.restrict_univ (μ := ρ), ← withDensity_apply f MeasurableSet.univ,
            hρf, measure_univ]
        rw [hlint]; exact ENNReal.one_ne_top)
    have h2 : Integrable (fun t => (g t).toReal) ρ :=
      integrable_toReal_of_lintegral_ne_top hg_meas.aemeasurable (by
        have hlint : ∫⁻ t, g t ∂ρ = 1 := by
          rw [← Measure.restrict_univ (μ := ρ), ← withDensity_apply g MeasurableSet.univ,
            hρg, measure_univ]
        rw [hlint]; exact ENNReal.one_ne_top)
    have hsum : Integrable (fun t => (f t).toReal + (g t).toReal) ρ := h1.add h2
    refine (hsum.div_const 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have ha0 : 0 ≤ (f t).toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ (g t).toReal := ENNReal.toReal_nonneg
    rw [Real.sqrt_mul ha0]
    nlinarith [sq_nonneg (√(f t).toReal - √(g t).toReal), Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have hI1 : ∫ t, φ t ∂ρ1 = 1 - p := by
    have hae : φ =ᵐ[ρ1] fun _ => (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have ht' : t ≤ T := ht
      simp [φ, f, g, ht']
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ]
    dsimp [A1]
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, survival_at_start w hP]
  have hI2 : ∫ t, φ t ∂ρ2 =
      p * (1 - Real.exp (-(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b))))) *
        (2 * √(w.a * w.b) / (w.a + w.b)) := by
    have hae : φ =ᵐ[ρ2] fun t =>
        p * √(la * lb) * Real.exp (-(la + lb) / 2 * (t - T)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : ¬ t ≤ T := not_le.mpr ht.1
      have h2 : t ≤ T + S := ht.2
      simp only [φ, f, g, ite_eq_right_iff.2 (fun h => absurd h h1),
        ite_eq_left_iff.2 (fun h => absurd h2 h)]
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      have hmul : p * la * Real.exp (-(t - T) / (w.a * N0)) *
          (p * lb * Real.exp (-(t - T) / (w.b * N0))) =
          p ^ 2 * (la * lb) * (Real.exp (-(la + lb) / 2 * (t - T))) ^ 2 := by
        have hsqe : (Real.exp (-(la + lb) / 2 * (t - T))) ^ 2 =
            Real.exp (↑(2 : ℕ) * (-(la + lb) / 2 * (t - T))) := (Real.exp_nat_mul _ 2).symm
        have hexp : Real.exp (-(t - T) / (w.a * N0)) * Real.exp (-(t - T) / (w.b * N0)) =
            Real.exp (↑(2 : ℕ) * (-(la + lb) / 2 * (t - T))) := by
          rw [← Real.exp_add]; congr 1; dsimp [la, lb]; ring
        rw [hsqe, ← hexp]; ring
      rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hp.le, Real.sqrt_sq (Real.exp_pos _).le]
    rw [integral_congr_ae hae]
    exact integral_window_bhattacharyya w
  have hI3 : ∫ t, φ t ∂ρ3 =
      p * Real.exp (-(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b)))) := by
    have hae : φ =ᵐ[ρ3] fun _ => √K := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : ¬ t ≤ T := by linarith [ht.out, w.width_pos]
      have h2 : ¬ t ≤ T + S := not_le.mpr ht
      simp [φ, f, g, h1, h2, ENNReal.toReal_ofReal hK.le]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ]
    dsimp [A3]
    rw [survival_in_window w hP (by linarith [w.width_pos]) le_rfl,
      survival_at_start w hP, add_sub_cancel_left]
    have hsqrtK : √K = Real.exp ((S / (w.a * N0) - S / (w.b * N0)) / 2) := by
      dsimp [K]
      rw [← Real.exp_half]
    rw [hsqrtK]
    calc p * Real.exp (-S / (w.a * N0)) * Real.exp ((S / (w.a * N0) - S / (w.b * N0)) / 2)
        = p * (Real.exp (-S / (w.a * N0)) *
            Real.exp ((S / (w.a * N0) - S / (w.b * N0)) / 2)) := by ring
      _ = p * Real.exp (-S / (w.a * N0) + (S / (w.a * N0) - S / (w.b * N0)) / 2) := by
          rw [← Real.exp_add]
      _ = p * Real.exp (-(S / (2 * N0) * ((w.a + w.b) / (w.a * w.b)))) := by
          congr 2; field_simp [ha.ne', hb.ne', hN0.ne']; ring
  have hI : ∫ t, φ t ∂ρ = 1 - p * w.windowFactor := by
    have hφ12 : Integrable φ (ρ1 + ρ2) := hφ_int.mono_measure (Measure.le_add_right le_rfl)
    have hφ3 : Integrable φ ρ3 := hφ_int.mono_measure (Measure.le_add_left le_rfl)
    have hφ1 : Integrable φ ρ1 := hφ12.mono_measure (Measure.le_add_right le_rfl)
    have hφ2 : Integrable φ ρ2 := hφ12.mono_measure (Measure.le_add_left le_rfl)
    rw [integral_add_measure hφ12 hφ3, integral_add_measure hφ1 hφ2, hI1, hI2, hI3]
    unfold Window.windowFactor
    have hab : 0 < w.a + w.b := add_pos ha hb
    have hsq : (√w.a - √w.b) ^ 2 / (w.a + w.b) = 1 - 2 * √(w.a * w.b) / (w.a + w.b) := by
      rw [Real.sqrt_mul ha.le]
      have h1 : √w.a ^ 2 = w.a := Real.sq_sqrt ha.le
      have h2 : √w.b ^ 2 = w.b := Real.sq_sqrt hb.le
      field_simp [hab.ne']
      nlinarith [h1, h2]
    rw [hsq]
    ring
  exact ⟨ρ, inferInstance, f, g, hf_meas, hg_meas, hf_top, hg_top, hρf, hρg, hI⟩

/-- Single-locus conditional densities on `Ioi w.start`, giving Bhattacharyya affinity
`1 - w.windowFactor`. -/
private lemma exists_surv_densities (w : Window) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) :
    ∃ (ρ : Measure ℝ) (_ : IsFiniteMeasure ρ) (f g : ℝ → ℝ≥0∞),
      Measurable f ∧ Measurable g ∧
      (∀ t, f t ≠ ∞) ∧ (∀ t, g t ≠ ∞) ∧
      ρ.withDensity f = cond P (Ioi w.start) ∧
      ρ.withDensity g = cond Q (Ioi w.start) ∧
      ∫ t, √((f t).toReal * (g t).toReal) ∂ρ = 1 - w.windowFactor := by
  obtain ⟨ρ0, hfin0, f0, g0, hf0, hg0, hf0_top, hg0_top, hρf0, hρg0, hI0⟩ :=
    exists_common_densities w hP hQ
  set T := w.start
  set p := Real.exp (-cumRate w.size T)
  have hp : 0 < p := Real.exp_pos _
  have hP_surv : P (Ioi T) = ENNReal.ofReal p := by
    dsimp [T, p]
    rw [← survival_at_start w hP, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hQ_surv : Q (Ioi T) = ENNReal.ofReal p := by
    dsimp [T, p]
    rw [← survival_at_start w hQ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  set ρ := ρ0.restrict (Ioi T)
  have : IsFiniteMeasure ρ := inferInstance
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal p⁻¹ * f0 t
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal p⁻¹ * g0 t
  have hf_meas : Measurable f := measurable_const.mul hf0
  have hg_meas : Measurable g := measurable_const.mul hg0
  have hf_top : ∀ t, f t ≠ ∞ := fun t => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf0_top t)
  have hg_top : ∀ t, g t ≠ ∞ := fun t => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg0_top t)
  have hcond_eq : ∀ (μ : Measure ℝ) (h : ℝ → ℝ≥0∞),
      ρ0.withDensity h = μ → μ (Ioi T) = ENNReal.ofReal p →
      ρ.withDensity (fun t => ENNReal.ofReal p⁻¹ * h t) = cond μ (Ioi T) := by
    intro μ h hρh hμp
    ext s hs
    rw [cond_apply measurableSet_Ioi, hμp,
      withDensity_apply _ hs, Measure.restrict_restrict hs,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hp]
    congr 1
    rw [← hρh, withDensity_apply _ (measurableSet_Ioi.inter hs), inter_comm]
  have hρf : ρ.withDensity f = cond P (Ioi T) := hcond_eq P f0 hρf0 hP_surv
  have hρg : ρ.withDensity g = cond Q (Ioi T) := hcond_eq Q g0 hρg0 hQ_surv
  -- Relate the Bhattacharyya integral on `Ioi T` to the full integral `hI0`
  let φ0 : ℝ → ℝ := fun t => √((f0 t).toReal * (g0 t).toReal)
  have hφ0_int : Integrable φ0 ρ0 := by
    have h1 : Integrable (fun t => (f0 t).toReal) ρ0 :=
      integrable_toReal_of_lintegral_ne_top hf0.aemeasurable (by
        have hlint : ∫⁻ t, f0 t ∂ρ0 = 1 := by
          rw [← Measure.restrict_univ (μ := ρ0), ← withDensity_apply f0 MeasurableSet.univ,
            hρf0, measure_univ]
        rw [hlint]; exact ENNReal.one_ne_top)
    have h2 : Integrable (fun t => (g0 t).toReal) ρ0 :=
      integrable_toReal_of_lintegral_ne_top hg0.aemeasurable (by
        have hlint : ∫⁻ t, g0 t ∂ρ0 = 1 := by
          rw [← Measure.restrict_univ (μ := ρ0), ← withDensity_apply g0 MeasurableSet.univ,
            hρg0, measure_univ]
        rw [hlint]; exact ENNReal.one_ne_top)
    have hsum : Integrable (fun t => (f0 t).toReal + (g0 t).toReal) ρ0 := h1.add h2
    refine (hsum.div_const 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have ha0 : 0 ≤ (f0 t).toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ (g0 t).toReal := ENNReal.toReal_nonneg
    rw [Real.sqrt_mul ha0]
    nlinarith [sq_nonneg (√(f0 t).toReal - √(g0 t).toReal), Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  have hIic : ∫ t in Iic T, φ0 t ∂ρ0 = 1 - p := by
    have hfg_ae : f0 =ᵐ[ρ0.restrict (Iic T)] g0 := by
      have h1 : (ρ0.restrict (Iic T)).withDensity f0 = (ρ0.restrict (Iic T)).withDensity g0 := by
        rw [← restrict_withDensity measurableSet_Iic, ← restrict_withDensity measurableSet_Iic,
          hρf0, hρg0, restrict_Iic_start_eq w hP hQ]
      exact (withDensity_eq_iff_of_sigmaFinite hf0.aemeasurable hg0.aemeasurable).1 h1
    have hcongr : φ0 =ᵐ[ρ0.restrict (Iic T)] fun t => (f0 t).toReal := by
      filter_upwards [hfg_ae] with t ht
      simp only [φ0, ht, Real.sqrt_mul_self ENNReal.toReal_nonneg]
    rw [integral_congr_ae hcongr,
      integral_toReal hf0.aemeasurable
        (Filter.Eventually.of_forall fun t => lt_top_iff_ne_top.2 (hf0_top t))]
    have hlint : ∫⁻ t in Iic T, f0 t ∂ρ0 = P (Iic T) := by
      rw [← hρf0, withDensity_apply _ measurableSet_Iic]
    rw [hlint, ← measureReal_def, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      survival_at_start w hP]
  have hIoi : ∫ t in Ioi T, φ0 t ∂ρ0 = p * (1 - w.windowFactor) := by
    have hsplit := integral_add_compl (s := Ioi T) measurableSet_Ioi hφ0_int
    rw [compl_Ioi, hIic, hI0] at hsplit
    linarith
  have hI : ∫ t, √((f t).toReal * (g t).toReal) ∂ρ = 1 - w.windowFactor := by
    have hpt : (fun t => √((f t).toReal * (g t).toReal)) = fun t => p⁻¹ * φ0 t := by
      ext t
      dsimp [f, g, φ0]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hp.le)]
      have hmul : p⁻¹ * (f0 t).toReal * (p⁻¹ * (g0 t).toReal) =
          (p⁻¹) ^ 2 * ((f0 t).toReal * (g0 t).toReal) := by ring
      rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hp.le)]
    rw [hpt, integral_const_mul, hIoi]
    field_simp [hp.ne']
  exact ⟨ρ, inferInstance, f, g, hf_meas, hg_meas, hf_top, hg_top, hρf, hρg, hI⟩

/-- Cell of vectors whose surviving coordinates are exactly `S`. -/
private def survCell (L : ℕ) (T : ℝ) (S : Finset (Fin L)) : Set (Fin L → ℝ) :=
  univ.pi fun i => if i ∈ S then Ioi T else Iic T

private lemma measurableSet_survCell (L : ℕ) (T : ℝ) (S : Finset (Fin L)) :
    MeasurableSet (survCell L T S) :=
  MeasurableSet.univ_pi fun i => by split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]

private lemma countEvent_eq_biUnion_survCell (L : ℕ) (T : ℝ) (ell : ℕ) :
    countEvent L T ell =
      ⋃ S ∈ Finset.powersetCard ell (Finset.univ : Finset (Fin L)), survCell L T S := by
  ext x
  simp only [countEvent, mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, survCell, mem_univ_pi]
  constructor
  · intro hx
    refine ⟨Finset.univ.filter (fun i => T < x i), ?_, ?_⟩
    · rw [Finset.card_filter]; exact hx
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : T < x i
      · simp [h]
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]; exact le_of_not_gt h
  · rintro ⟨S, hScard, hxS⟩
    have hfilt : Finset.univ.filter (fun i => T < x i) = S := by
      ext i
      have hi := hxS i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : i ∈ S
      · rw [ite_eq_left_iff.2 (fun h' => absurd h h')] at hi
        exact ⟨fun _ => h, fun _ => hi⟩
      · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)] at hi
        exact ⟨fun hlt => absurd hlt (not_lt.mpr hi), fun hm => absurd hm h⟩
    rw [← Finset.card_filter, hfilt]
    exact hScard

private lemma pairwiseDisjoint_survCell (L : ℕ) (T : ℝ) (ell : ℕ) :
    ((Finset.powersetCard ell (Finset.univ : Finset (Fin L)) :
        Set (Finset (Fin L)))).PairwiseDisjoint (survCell L T) := by
  intro S1 _ S2 _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x h1 h2
  apply hne
  ext i
  have hi1 := h1 i (mem_univ i)
  have hi2 := h2 i (mem_univ i)
  by_cases h : i ∈ S1 <;> by_cases h' : i ∈ S2
  · simp [h, h']
  · simp [h] at hi1; simp [h'] at hi2; linarith
  · simp [h] at hi1; simp [h'] at hi2; linarith
  · simp [h, h']

private lemma ennreal_prod_inv {ι : Type*} (s : Finset ι) {a : ι → ℝ≥0∞}
    (h0 : ∀ i ∈ s, a i ≠ 0) (ht : ∀ i ∈ s, a i ≠ ∞) :
    (∏ i ∈ s, a i)⁻¹ = ∏ i ∈ s, (a i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      ENNReal.mul_inv (Or.inl (h0 x (Finset.mem_insert_self x s)))
        (Or.inl (ht x (Finset.mem_insert_self x s))),
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ht i (Finset.mem_insert_of_mem hi))]

/-- Conditioning a product measure on a measurable rectangle yields the product of the
coordinatewise conditional measures. -/
private lemma cond_pi_univ_pi {L : ℕ} {μ : Fin L → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {s : Fin L → Set ℝ} (hs : ∀ i, MeasurableSet (s i))
    (hne : ∀ i, μ i (s i) ≠ 0) :
    cond (Measure.pi μ) (univ.pi s) = Measure.pi fun i => cond (μ i) (s i) := by
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [cond_apply (MeasurableSet.univ_pi hs), Measure.pi_pi,
    show univ.pi s ∩ univ.pi t = univ.pi (fun i => s i ∩ t i) by
      ext x; simp [forall_and],
    Measure.pi_pi,
    ennreal_prod_inv Finset.univ (fun i _ => hne i) (fun i _ => measure_ne_top _ _),
    ← Finset.prod_mul_distrib]
  congr 1; ext i
  rw [cond_apply (hs i)]

end Helpers

/-- **Ancient-window testing bound** (Kim–Mossel–Rácz–Ross, Theorem 1.1, (1.1)). For `L`
independent observations, the squared total variation is at most twice `L` times the chance
of reaching the window times the finite-window contrast: `TV² ≤ 2L exp(−D) F`, with
`D = ∫₀ᵀ 1/N(t) dt` and `F = (1 − exp(−S(a+b)/(2N₀ab))) (√a − √b)²/(a+b)`, `N₀ = N(0)`.
Every equal-prior classifier has error at least `(1 - TV)/2` and success at most `(1 + TV)/2`.
Equation (1.2) follows by `Window.windowFactor_le_min`. The pair times are finite almost surely:
if a history has finite total integrated inverse size, no probability law on `ℝ` has its stated
survival curve; such histories would require allowing a time of `+∞`. -/
theorem ancientWindow_tv_sq_le (w : Window) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) (L : ℕ) :
    totalVariationDist (sampleLaw P L) (sampleLaw Q L) ^ 2 ≤
      2 * L * Real.exp (-cumRate w.size w.start) * w.windowFactor := by
  obtain ⟨ρ, hfin, f, g, hf, hg, hf_top, hg_top, hρf, hρg, hI⟩ :=
    exists_common_densities w hP hQ
  have : IsProbabilityMeasure (ρ.withDensity f) := by rw [hρf]; infer_instance
  have : IsProbabilityMeasure (ρ.withDensity g) := by rw [hρg]; infer_instance
  have h := tv_pi_sq_le_two_sum (L := L) (ρ := fun _ => ρ) (f := fun _ => f) (g := fun _ => g)
    (fun _ => hf) (fun _ => hg) (fun _ => Filter.Eventually.of_forall hf_top)
    (fun _ => Filter.Eventually.of_forall hg_top)
  simp only [hρf, hρg, hI, sub_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  simpa [sampleLaw, mul_assoc, mul_left_comm, mul_comm] using h

/-- **Survivor-count testing bound** (Kim–Mossel–Rácz–Ross, Theorem 2.4). Condition both joint
laws of the entire sample on exactly `ell` pairs surviving to `w.start`, an event of positive
probability. Its probability is the same under either hypothesis (`countEvent_mass_eq`), so
the prior odds remain equal. Writing `Pℓ` and `Qℓ` for the two full sample laws conditioned on
this event, `TV(Pℓ,Qℓ)² ≤ 2ℓ (√b − √a)²/(a+b)`, with `ℓ` the realized count, not the total
number of loci. This uses probability laws of finite pair times on `ℝ`: a history with finite
total integrated inverse size has a positive limiting survival probability and admits no such
law. -/
theorem survivorCount_tv_sq_le (w : Window) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) (L ell : ℕ)
    (hobs : sampleLaw P L (countEvent L w.start ell) ≠ 0) :
    totalVariationDist (cond (sampleLaw P L) (countEvent L w.start ell))
        (cond (sampleLaw Q L) (countEvent L w.start ell)) ^ 2 ≤
      2 * ell * ((√w.b - √w.a) ^ 2 / (w.a + w.b)) := by
  set T := w.start
  set E := countEvent L T ell
  set μ := sampleLaw P L
  set ν := sampleLaw Q L
  set cells := Finset.powersetCard ell (Finset.univ : Finset (Fin L))
  set B : ℝ := 2 * ell * ((√w.b - √w.a) ^ 2 / (w.a + w.b))
  have hB0 : 0 ≤ B := by
    have := add_pos w.a_pos w.b_pos
    positivity
  have hE_eq : E = ⋃ S ∈ cells, survCell L T S := countEvent_eq_biUnion_survCell L T ell
  have hdisj : (cells : Set (Finset (Fin L))).PairwiseDisjoint (survCell L T) :=
    pairwiseDisjoint_survCell L T ell
  have hmeas_cell : ∀ S ∈ cells, MeasurableSet (survCell L T S) :=
    fun S _ => measurableSet_survCell L T S
  have hP_surv : P (Ioi T) = Q (Ioi T) :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((survival_at_start w hP).trans (survival_at_start w hQ).symm)
  have hP_Iic : P (Iic T) = Q (Iic T) := by
    have := congrArg (fun m : Measure ℝ => m univ) (restrict_Iic_start_eq w hP hQ)
    simpa [Measure.restrict_apply_univ] using this
  have hcell_mass : ∀ S ∈ cells,
      μ (survCell L T S) = P (Ioi T) ^ ell * P (Iic T) ^ (L - ell) ∧
      ν (survCell L T S) = P (Ioi T) ^ ell * P (Iic T) ^ (L - ell) := by
    intro S hS
    have hScard : S.card = ell := (Finset.mem_powersetCard.1 hS).2
    have hcompl_card : (Finset.univ \ S).card = L - ell := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    have hprod (M : Measure ℝ) [IsProbabilityMeasure M] :
        sampleLaw M L (survCell L T S) = M (Ioi T) ^ ell * M (Iic T) ^ (L - ell) := by
      rw [sampleLaw, survCell, Measure.pi_pi]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      have h1 : Finset.univ.filter (· ∈ S) = S := by ext i; simp
      have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext i; simp
      rw [h1, h2]
      have hp1 : ∏ i ∈ S, M (if i ∈ S then Ioi T else Iic T) = M (Ioi T) ^ ell := by
        rw [Finset.prod_congr rfl (fun i hi => by rw [ite_eq_left_iff.2 (fun h => absurd hi h)]),
          Finset.prod_const, hScard]
      have hp2 : ∏ i ∈ Finset.univ \ S, M (if i ∈ S then Ioi T else Iic T) =
          M (Iic T) ^ (L - ell) := by
        rw [Finset.prod_congr rfl (fun i hi => by
          have hni : i ∉ S := (Finset.mem_sdiff.1 hi).2
          rw [ite_eq_right_iff.2 (fun h => absurd h hni)]),
          Finset.prod_const, hcompl_card]
      rw [hp1, hp2]
    exact ⟨hprod P, by rw [hprod Q, hP_surv, hP_Iic]⟩
  set c0 := P (Ioi T) ^ ell * P (Iic T) ^ (L - ell)
  have hμE : μ E = (cells.card : ℝ≥0∞) * c0 := by
    rw [hE_eq, measure_biUnion_finset hdisj hmeas_cell]
    rw [Finset.sum_congr rfl (fun S hS => (hcell_mass S hS).1), Finset.sum_const, nsmul_eq_mul]
  have hνE : ν E = (cells.card : ℝ≥0∞) * c0 := by
    rw [← countEvent_mass_eq w hP hQ L ell]; exact hμE
  have hcells_ne : cells.card ≠ 0 := by
    intro h0; apply hobs; simp [hμE, h0]
  have hc0_ne : c0 ≠ 0 := by
    intro h0; apply hobs; simp [hμE, h0]
  have hc0_top : c0 ≠ ∞ := by
    have hle : c0 ≤ 1 :=
      mul_le_one' (pow_le_one' (prob_le_one (μ := P)) _)
        (pow_le_one' (prob_le_one (μ := P)) _)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  -- Bound the TV distance on every individual cell `S ∈ cells`
  obtain ⟨ρs, hfins, fs, gs, hfs, hgs, hfs_top, hgs_top, hρfs, hρgs, hIs⟩ :=
    exists_surv_densities w hP hQ
  have hcell_tv : ∀ S ∈ cells,
      totalVariationDist (cond μ (survCell L T S)) (cond ν (survCell L T S)) ≤ √B := by
    intro S hS
    have hScard : S.card = ell := (Finset.mem_powersetCard.1 hS).2
    have hcoord_ne : ∀ i : Fin L, P (if i ∈ S then Ioi T else Iic T) ≠ 0 := by
      intro i
      by_cases hi : i ∈ S
      · rw [ite_eq_left_iff.2 (fun h => absurd hi h)]
        intro h0
        have hpos : 0 < ell := by
          rw [← hScard]; exact Finset.card_pos.2 ⟨i, hi⟩
        apply hc0_ne
        simp [c0, h0, zero_pow hpos.ne']
      · rw [ite_eq_right_iff.2 (fun h => absurd h hi)]
        intro h0
        have hlt : ell < L := by
          calc ell = S.card := hScard.symm
            _ < (Finset.univ : Finset (Fin L)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
                  ⟨Finset.subset_univ S, fun h => hi (h ▸ Finset.mem_univ i)⟩)
            _ = L := by rw [Finset.card_univ, Fintype.card_fin]
        apply hc0_ne
        simp [c0, h0, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    have hcoord_neQ : ∀ i : Fin L, Q (if i ∈ S then Ioi T else Iic T) ≠ 0 := by
      intro i
      by_cases hi : i ∈ S
      · simpa [hi, hP_surv] using hcoord_ne i
      · simpa [hi, hP_Iic] using hcoord_ne i
    have hcondP : cond μ (survCell L T S) =
        Measure.pi fun i => cond P (if i ∈ S then Ioi T else Iic T) :=
      cond_pi_univ_pi
        (fun i => by split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]) hcoord_ne
    have hcondQ : cond ν (survCell L T S) =
        Measure.pi fun i => cond Q (if i ∈ S then Ioi T else Iic T) :=
      cond_pi_univ_pi
        (fun i => by split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Iic]) hcoord_neQ
    let ρi : Fin L → Measure ℝ := fun i => if i ∈ S then ρs else cond P (Iic T)
    let fi : Fin L → ℝ → ℝ≥0∞ := fun i => if i ∈ S then fs else 1
    let gi : Fin L → ℝ → ℝ≥0∞ := fun i => if i ∈ S then gs else 1
    have : ∀ i, IsFiniteMeasure (ρi i) := fun i => by
      dsimp [ρi]; split_ifs <;> infer_instance
    have hρfi : ∀ i, (ρi i).withDensity (fi i) = cond P (if i ∈ S then Ioi T else Iic T) := by
      intro i; dsimp [ρi, fi]
      split_ifs with hi
      · exact hρfs
      · exact withDensity_one
    have hρgi : ∀ i, (ρi i).withDensity (gi i) = cond Q (if i ∈ S then Ioi T else Iic T) := by
      intro i; dsimp [ρi, gi]
      split_ifs with hi
      · exact hρgs
      · rw [withDensity_one]
        ext s hs
        rw [cond_apply measurableSet_Iic, cond_apply measurableSet_Iic, hP_Iic]
        congr 1
        have := congrArg (fun m : Measure ℝ => m s) (restrict_Iic_start_eq w hP hQ)
        simpa [Measure.restrict_apply hs, inter_comm] using this
    have : ∀ i, IsProbabilityMeasure ((ρi i).withDensity (fi i)) := fun i => by
      rw [hρfi i]
      exact cond_isProbabilityMeasure (hcoord_ne i)
    have : ∀ i, IsProbabilityMeasure ((ρi i).withDensity (gi i)) := fun i => by
      rw [hρgi i]
      exact cond_isProbabilityMeasure (hcoord_neQ i)
    have htv_sq := tv_pi_sq_le_two_sum (L := L) (ρ := ρi) (f := fi) (g := gi)
      (fun i => by dsimp [fi]; split_ifs <;> [exact hfs; exact measurable_const])
      (fun i => by dsimp [gi]; split_ifs <;> [exact hgs; exact measurable_const])
      (fun i => Filter.Eventually.of_forall fun t => by
        dsimp [fi]; split_ifs <;> [exact hfs_top t; exact ENNReal.one_ne_top])
      (fun i => Filter.Eventually.of_forall fun t => by
        dsimp [gi]; split_ifs <;> [exact hgs_top t; exact ENNReal.one_ne_top])
    have hterm : ∀ i : Fin L,
        1 - ∫ x, √((fi i x).toReal * (gi i x).toReal) ∂(ρi i) =
          if i ∈ S then w.windowFactor else 0 := by
      intro i; dsimp [ρi, fi, gi]
      split_ifs with hi
      · rw [hIs]; ring
      · have : IsProbabilityMeasure (cond P (Iic T)) :=
          cond_isProbabilityMeasure (by simpa [hi] using hcoord_ne i)
        simp [measureReal_def]
    simp only [hρfi, hρgi, hterm, ← hcondP, ← hcondQ] at htv_sq
    have hsum : ∑ i : Fin L, (if i ∈ S then w.windowFactor else 0) = ell * w.windowFactor := by
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ S) = S by ext i; simp,
        Finset.sum_const, hScard, nsmul_eq_mul]
    rw [hsum] at htv_sq
    have hwf_le : w.windowFactor ≤ (√w.b - √w.a) ^ 2 / (w.a + w.b) := by
      unfold Window.windowFactor
      have h1 : 1 - Real.exp (-(w.width / (2 * w.size 0) * ((w.a + w.b) / (w.a * w.b)))) ≤ 1 := by
        linarith [Real.exp_pos (-(w.width / (2 * w.size 0) * ((w.a + w.b) / (w.a * w.b))))]
      have h2 : 0 ≤ (√w.a - √w.b) ^ 2 / (w.a + w.b) := by
        have := add_pos w.a_pos w.b_pos; positivity
      have hsq_eq : (√w.a - √w.b) ^ 2 = (√w.b - √w.a) ^ 2 := by ring
      rw [← hsq_eq]
      nlinarith
    have hleB : totalVariationDist (cond μ (survCell L T S))
        (cond ν (survCell L T S)) ^ 2 ≤ B := by
      calc totalVariationDist (cond μ (survCell L T S)) (cond ν (survCell L T S)) ^ 2
          ≤ 2 * (ell * w.windowFactor) := htv_sq
        _ ≤ 2 * (ell * ((√w.b - √w.a) ^ 2 / (w.a + w.b))) := by
            gcongr
        _ = B := by dsimp [B]; ring
    exact Real.le_sqrt_of_sq_le hleB
  -- Average over the equiprobable cells
  have htv_le : totalVariationDist (cond μ E) (cond ν E) ≤ √B := by
    refine ciSup_le fun A => ?_
    have hA : MeasurableSet A.1 := A.2
    have hcond_avg (M : Measure (Fin L → ℝ)) [IsProbabilityMeasure M]
        (hME : M E = (cells.card : ℝ≥0∞) * c0)
        (hMc : ∀ S ∈ cells, M (survCell L T S) = c0) :
        (cond M E).real A.1 =
          ((cells.card : ℝ)⁻¹) * ∑ S ∈ cells, (cond M (survCell L T S)).real A.1 := by
      rw [measureReal_def, cond_apply (measurableSet_countEvent L T ell), hME,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 hcells_ne))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_assoc]
      congr 1
      have hEA : E ∩ A.1 = ⋃ S ∈ cells, (survCell L T S ∩ A.1) := by
        rw [hE_eq, Set.iUnion₂_inter]
      have hdisjA : (cells : Set (Finset (Fin L))).PairwiseDisjoint
          (fun S => survCell L T S ∩ A.1) :=
        fun S hS T' hT' hne => (hdisj hS hT' hne).mono inter_subset_left inter_subset_left
      rw [hEA, measure_biUnion_finset hdisjA (fun S hS => (hmeas_cell S hS).inter hA),
        ENNReal.toReal_sum (fun S _ => measure_ne_top _ _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [measureReal_def, cond_apply (hmeas_cell S hS), hMc S hS, ENNReal.toReal_mul]
    change |(cond μ E).real A.1 - (cond ν E).real A.1| ≤ √B
    rw [hcond_avg μ hμE (fun S hS => (hcell_mass S hS).1),
      hcond_avg ν hνE (fun S hS => (hcell_mass S hS).2),
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    have hsum_le : |∑ S ∈ cells, ((cond μ (survCell L T S)).real A.1 -
        (cond ν (survCell L T S)).real A.1)| ≤ (cells.card : ℝ) * √B := by
      calc |∑ S ∈ cells, ((cond μ (survCell L T S)).real A.1 -
              (cond ν (survCell L T S)).real A.1)|
          ≤ ∑ S ∈ cells, |(cond μ (survCell L T S)).real A.1 -
              (cond ν (survCell L T S)).real A.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ cells, totalVariationDist (cond μ (survCell L T S))
              (cond ν (survCell L T S)) :=
            Finset.sum_le_sum fun S hS => by
              have : IsProbabilityMeasure (cond μ (survCell L T S)) :=
                cond_isProbabilityMeasure (by rw [(hcell_mass S hS).1]; exact hc0_ne)
              have : IsProbabilityMeasure (cond ν (survCell L T S)) :=
                cond_isProbabilityMeasure (by rw [(hcell_mass S hS).2]; exact hc0_ne)
              exact abs_sub_le_totalVariationDist hA
        _ ≤ ∑ _S ∈ cells, √B := Finset.sum_le_sum fun S hS => hcell_tv S hS
        _ = (cells.card : ℝ) * √B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < cells.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcells_ne)
    calc (cells.card : ℝ)⁻¹ * |∑ S ∈ cells, ((cond μ (survCell L T S)).real A.1 -
            (cond ν (survCell L T S)).real A.1)|
        ≤ (cells.card : ℝ)⁻¹ * ((cells.card : ℝ) * √B) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hcard_pos.le)
      _ = √B := by field_simp [hcard_pos.ne']
  have hsq := pow_le_pow_left₀ totalVariationDist_nonneg htv_le 2
  rwa [Real.sq_sqrt hB0] at hsq

end WantedExt.Biology.PopulationGenetics.Coalescent.AncientSizeChangeWanted
