/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PreisachVaccinationSIRComplete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests for `Domains.Biology.Epidemiology.PreisachVaccinationSIRComplete`

Focused nonzero positive tests for `tendsto_endemic_or_periodicOrbit` and
`tendsto_endemic_of_hasConvexLoops`, plus a negative boundary test showing that dropping
`1 < P.R0` falsifies both endemic equilibria and periodic orbits.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.PreisachVaccinationSIRComplete

open Set Filter MeasureTheory Metric
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR
open WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

/-- Admissible `Params` with `β = 4`, `γ = 1`, `μ = 1`, `vNat = 0` (`R₀ = 2 > 1`), constant
positive density `q ≡ c` and fixed upper bound `qMax = 1` (for `0 < c ≤ 1`). -/
def constParams (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) : Params where
  β := 4
  γ := 1
  μ := 1
  vNat := 0
  q := fun _ => c
  qMax := 1
  β_pos := by norm_num
  γ_pos := by norm_num
  μ_pos := by norm_num
  vNat_nonneg := le_rfl
  measurable_q := measurable_const
  q_pos := fun _ _ => hc0
  q_le := fun _ _ => hc1

private lemma constParams_R0 (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    1 < (constParams c hc0 hc1).R0 := by
  unfold Params.R0 Params.δ constParams
  norm_num

/-- For a constant positive density `q ≡ c`, the hysteresis loops are convex (`HasConvexLoops`). -/
private lemma hasConvexLoops_const {c : ℝ} (hc : 0 < c) :
    HasConvexLoops (fun _ : ℝ × ℝ => c) := by
  intro I₁ I₂ hI₁ hI₁₂ hI₂
  constructor
  · -- Ascending varying part: `x ↦ c * (x - I₁)^2 / 2` on `[I₁, I₂]`.
    have hval : ∀ x ∈ Icc I₁ I₂,
        (∫ _ in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < α.2 ∧ α.2 < x}, c) = c * (x - I₁) ^ 2 / 2 := by
      intro x hx
      let S : Set (ℝ × ℝ) := {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < α.2 ∧ α.2 < x}
      have hSm : MeasurableSet S := by
        have h1 : MeasurableSet {α : ℝ × ℝ | I₁ < α.1} :=
          measurableSet_lt measurable_const measurable_fst
        have h2 : MeasurableSet {α : ℝ × ℝ | α.1 < α.2} :=
          measurableSet_lt measurable_fst measurable_snd
        have h3 : MeasurableSet {α : ℝ × ℝ | α.2 < x} :=
          measurableSet_lt measurable_snd measurable_const
        exact h1.inter (h2.inter h3)
      have hvol : (volume S).toReal = (x - I₁) ^ 2 / 2 := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
        have hsec : ∀ u : ℝ, volume (Prod.mk u ⁻¹' S) =
            (Ioo I₁ x).indicator (fun u => ENNReal.ofReal (x - u)) u := by
          intro u
          by_cases hu : u ∈ Ioo I₁ x
          · rw [Set.indicator_of_mem hu]
            have heq : Prod.mk u ⁻¹' S = Ioo u x := by
              ext v; simp [S, mem_Ioo, hu.1]
            rw [heq, Real.volume_Ioo]
          · rw [Set.indicator_of_notMem hu]
            have heq : Prod.mk u ⁻¹' S = ∅ := by
              ext v; simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2, h3⟩
              exact hu ⟨h1, h2.trans h3⟩
            rw [heq, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
        · rw [ENNReal.toReal_ofReal]
          · have hid_int : IntervalIntegrable (fun u : ℝ => u) volume I₁ x :=
              continuous_id.intervalIntegrable I₁ x
            rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hx.1,
              intervalIntegral.integral_sub intervalIntegrable_const hid_int,
              intervalIntegral.integral_const, integral_id, smul_eq_mul]
            ring
          · exact setIntegral_nonneg measurableSet_Ioo fun u hu => sub_nonneg.mpr hu.2.le
        · exact (continuousOn_const.sub continuousOn_id).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => sub_nonneg.mpr hu.2.le
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
    have hconv : ConvexOn ℝ (Icc I₁ I₂) (fun x => c * (x - I₁) ^ 2 / 2) := by
      refine ⟨convex_Icc I₁ I₂, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have hsq : 0 ≤ c / 2 * (a * b * (x - y) ^ 2) := by positivity
      have hrew : a * (c * (x - I₁) ^ 2 / 2) + b * (c * (y - I₁) ^ 2 / 2) -
          c * (a * x + b * y - I₁) ^ 2 / 2 = c / 2 * (a * b * (x - y) ^ 2) := by
        have h1 : a * x + b * y - I₁ = a * (x - I₁) + b * (y - I₁) := by
          have := congrArg (· * I₁) hab; linarith
        rw [h1]
        have h2 : a * (x - I₁) ^ 2 + b * (y - I₁) ^ 2 -
            (a * (x - I₁) + b * (y - I₁)) ^ 2 = a * b * (x - y) ^ 2 := by
          have ha2 : a - a ^ 2 = a * b := by
            have := congrArg (a * ·) hab; linarith
          have hb2 : b - b ^ 2 = a * b := by
            have := congrArg (b * ·) hab; linarith
          nlinarith [ha2, hb2]
        nlinarith [h2]
      linarith
    exact hconv.congr fun x hx => (hval x hx).symm
  · -- Descending varying part: `x ↦ c * ((I₂ - I₁) * (x - I₁) - (x - I₁)^2 / 2)` on `[I₁, I₂]`.
    have hval : ∀ x ∈ Icc I₁ I₂,
        (∫ _ in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < I₂}, c) =
          c * ((I₂ - I₁) * (x - I₁) - (x - I₁) ^ 2 / 2) := by
      intro x hx
      let S : Set (ℝ × ℝ) := {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < I₂}
      have hSm : MeasurableSet S := by
        have h1 : MeasurableSet {α : ℝ × ℝ | I₁ < α.1} :=
          measurableSet_lt measurable_const measurable_fst
        have h2 : MeasurableSet {α : ℝ × ℝ | α.1 < x} :=
          measurableSet_lt measurable_fst measurable_const
        have h3 : MeasurableSet {α : ℝ × ℝ | α.1 < α.2} :=
          measurableSet_lt measurable_fst measurable_snd
        have h4 : MeasurableSet {α : ℝ × ℝ | α.2 < I₂} :=
          measurableSet_lt measurable_snd measurable_const
        exact h1.inter (h2.inter (h3.inter h4))
      have hvol : (volume S).toReal = (I₂ - I₁) * (x - I₁) - (x - I₁) ^ 2 / 2 := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
        have hsec : ∀ u : ℝ, volume (Prod.mk u ⁻¹' S) =
            (Ioo I₁ x).indicator (fun u => ENNReal.ofReal (I₂ - u)) u := by
          intro u
          by_cases hu : u ∈ Ioo I₁ x
          · rw [Set.indicator_of_mem hu]
            have heq : Prod.mk u ⁻¹' S = Ioo u I₂ := by
              ext v; simp [S, mem_Ioo, hu.1, hu.2]
            rw [heq, Real.volume_Ioo]
          · rw [Set.indicator_of_notMem hu]
            have heq : Prod.mk u ⁻¹' S = ∅ := by
              ext v; simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2, -, -⟩
              exact hu ⟨h1, h2⟩
            rw [heq, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
        · rw [ENNReal.toReal_ofReal]
          · have hid_int : IntervalIntegrable (fun u : ℝ => u) volume I₁ x :=
              continuous_id.intervalIntegrable I₁ x
            rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hx.1,
              intervalIntegral.integral_sub intervalIntegrable_const hid_int,
              intervalIntegral.integral_const, integral_id, smul_eq_mul]
            ring
          · exact setIntegral_nonneg measurableSet_Ioo fun u hu => by linarith [hu.2, hx.2]
        · exact (continuousOn_const.sub continuousOn_id).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
            show 0 ≤ I₂ - u; linarith [hu.2, hx.2]
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
    have hconc : ConcaveOn ℝ (Icc I₁ I₂)
        (fun x => c * ((I₂ - I₁) * (x - I₁) - (x - I₁) ^ 2 / 2)) := by
      refine ⟨convex_Icc I₁ I₂, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have hsq : 0 ≤ c / 2 * (a * b * (x - y) ^ 2) := by positivity
      have h1 : a * x + b * y - I₁ = a * (x - I₁) + b * (y - I₁) := by
        have := congrArg (· * I₁) hab; linarith
      have h2 : a * (x - I₁) ^ 2 + b * (y - I₁) ^ 2 -
          (a * (x - I₁) + b * (y - I₁)) ^ 2 = a * b * (x - y) ^ 2 := by
        have ha2 : a - a ^ 2 = a * b := by
          have := congrArg (a * ·) hab; linarith
        have hb2 : b - b ^ 2 = a * b := by
          have := congrArg (b * ·) hab; linarith
        nlinarith [ha2, hb2]
      rw [h1]
      nlinarith [h2, hsq]
    exact hconc.congr fun x hx => (hval x hx).symm

/-- For a constant positive density `q ≡ c`, `loopWidth (fun _ => c) ≤ c`. -/
private lemma loopWidth_const_le {c : ℝ} (hc : 0 < c) :
    loopWidth (fun _ : ℝ × ℝ => c) ≤ c := by
  unfold loopWidth
  have : Nonempty {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1} :=
    ⟨⟨(0, 1), le_rfl, zero_lt_one, le_rfl⟩⟩
  refine ciSup_le fun p => ?_
  have hD : 0 < p.1.2 - p.1.1 := sub_pos.mpr p.2.2.1
  rw [div_le_iff₀ hD]
  have : Nonempty (Icc p.1.1 p.1.2) := ⟨⟨p.1.1, left_mem_Icc.mpr p.2.2.1.le⟩⟩
  refine ciSup_le fun y => ?_
  let R : Set (ℝ × ℝ) := Ioo p.1.1 y.1 ×ˢ Ioo y.1 p.1.2
  have hReq : {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (y : ℝ) ∧ (y : ℝ) < α.2 ∧ α.2 < p.1.2} = R := by
    ext ⟨u, v⟩; simp [R, mem_Ioo, and_assoc]
  rw [hReq, setIntegral_const, smul_eq_mul, measureReal_def]
  have hvol : (volume R).toReal = (y.1 - p.1.1) * (p.1.2 - y.1) := by
    simp only [R, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.1),
      ENNReal.toReal_ofReal (sub_nonneg.mpr y.2.2)]
  rw [hvol]
  have h1 : y.1 - p.1.1 ≤ 1 := by linarith [p.2.1, p.2.2.2, y.2.2]
  have h2 : p.1.2 - y.1 ≤ p.1.2 - p.1.1 := by linarith [y.2.1]
  have hprod : (y.1 - p.1.1) * (p.1.2 - y.1) ≤ 1 * (p.1.2 - p.1.1) :=
    mul_le_mul h1 h2 (sub_nonneg.mpr y.2.2) zero_le_one
  calc (y.1 - p.1.1) * (p.1.2 - y.1) * c ≤ (1 * (p.1.2 - p.1.1)) * c :=
        mul_le_mul_of_nonneg_right hprod hc.le
    _ = c * (p.1.2 - p.1.1) := by ring

/-- Positive test 1: `tendsto_endemic_or_periodicOrbit` applied to an explicit supercritical SIR
system (`R₀ = 2 > 1`) with an endemic equilibrium solution. -/
theorem test_tendsto_endemic_or_periodicOrbit_positive :
    let P := constParams 1 one_pos le_rfl
    ∃ ν I S, IsSolution P ν I S ∧
      ((∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
          Tendsto S atTop (𝓝 (P.δ / P.β))) ∨
        ∃ ν' I' S', IsSolution P ν' I' S' ∧ IsSimplePeriodic I' S' ∧
          Tendsto (fun t => infDist (I t, S t) ((fun τ => (I' τ, S' τ)) '' Ici 0))
            atTop (𝓝 0)) := by
  intro P
  have hR : 1 < P.R0 := constParams_R0 1 one_pos le_rfl
  obtain ⟨x, νe, heq⟩ := exists_isEndemicEquilibrium P hR
  have hsol : IsSolution P νe (fun _ => x) (fun _ => P.δ / P.β) :=
    isSolution_const heq
  exact ⟨νe, fun _ => x, fun _ => P.δ / P.β, hsol,
    tendsto_endemic_or_periodicOrbit hR hsol⟩

/-- Positive test 2: `tendsto_endemic_of_hasConvexLoops` applied to a concrete supercritical SIR
system with narrow convex hysteresis loops (`q ≡ c > 0`, `R₀ = 2 > 1`), certifying both absence of
non-constant periodic solutions and global convergence to an endemic equilibrium. -/
theorem test_tendsto_endemic_of_hasConvexLoops_positive :
    ∃ (P : Params), 1 < P.R0 ∧ HasConvexLoops P.q ∧
      (∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S → ∀ p > 0,
        (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) →
        ∀ t, 0 ≤ t → I t = I 0 ∧ S t = S 0) ∧
      ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
        ∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
          Tendsto S atTop (𝓝 (P.δ / P.β)) := by
  obtain ⟨L₀, hL₀_pos, hthm⟩ := tendsto_endemic_of_hasConvexLoops
  have hL : 0 < L₀ 4 1 1 0 1 := hL₀_pos 4 1 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
  set c := min (1 : ℝ) (L₀ 4 1 1 0 1 / 2)
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  let P := constParams c hc0 hc1
  have hR : 1 < P.R0 := constParams_R0 c hc0 hc1
  have hconv : HasConvexLoops P.q := hasConvexLoops_const hc0
  have hwidth : loopWidth P.q < L₀ P.β P.γ P.μ P.vNat P.qMax := by
    have h1 : loopWidth P.q ≤ c := loopWidth_const_le hc0
    have h2 : c ≤ L₀ 4 1 1 0 1 / 2 := min_le_right _ _
    change loopWidth P.q < L₀ 4 1 1 0 1
    linarith
  obtain ⟨hper, hconv_all⟩ := hthm P hR hconv hwidth
  exact ⟨P, hR, hconv, hper, hconv_all⟩

/-- Negative boundary test: when `R₀ ≤ 1` (`β = 1, γ = 1, μ = 1, vNat = 0`, so `R₀ = 1/2`),
neither an endemic equilibrium nor any simple periodic solution exists, showing that `1 < P.R0`
is essential in `tendsto_endemic_or_periodicOrbit`. -/
theorem test_boundary_R0_le_one_no_endemic_or_periodic :
    let P : Params :=
      { β := 1, γ := 1, μ := 1, vNat := 0, q := fun _ => 1, qMax := 1,
        β_pos := one_pos, γ_pos := one_pos, μ_pos := one_pos, vNat_nonneg := le_rfl,
        measurable_q := measurable_const, q_pos := fun _ _ => one_pos,
        q_le := fun _ _ => le_rfl }
    P.R0 ≤ 1 ∧
      ¬ (∃ x νe, IsEndemicEquilibrium P x νe) ∧
      ¬ (∃ ν' I' S', IsSolution P ν' I' S' ∧ IsSimplePeriodic I' S') := by
  intro P
  have hR : P.R0 ≤ 1 := by unfold Params.R0 Params.δ P; norm_num
  refine ⟨hR, ?_, ?_⟩
  · rintro ⟨x, νe, heq⟩
    have h1 : 0 < x := heq.2.1
    have h2 : P.vNat ≤ stateRate P νe := by
      unfold stateRate
      have hnn : 0 ≤ ∫ α in plane, P.q α * νe α :=
        setIntegral_nonneg measurableSet_plane fun α hα =>
          mul_nonneg (P.q_pos α hα).le (by rcases (heq.1.2 α hα).1 with h0 | h1 <;> linarith)
      linarith
    have h3 := heq.2.2
    have hP : P.β = 1 ∧ P.γ = 1 ∧ P.μ = 1 ∧ P.vNat = 0 := ⟨rfl, rfl, rfl, rfl⟩
    have hδ : P.δ = 2 := by unfold Params.δ; linarith
    rw [hδ, hP.1, hP.2.2.1] at h3
    linarith [hP.2.2.2]
  · rintro ⟨ν', I', S', hsol', p, hp, hper', -⟩
    have hlim := (hsol'.tendsto_of_R0_le_one hR).1
    have hper_nat : ∀ n : ℕ, I' ((n : ℝ) * p) = I' 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have heq : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
        rw [heq, (hper' ((n : ℝ) * p) (by positivity)).1, ih]
    have hto : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
      Tendsto.atTop_mul_const hp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun _ : ℕ => I' 0) atTop (𝓝 0) :=
      (hlim.comp hto).congr fun n => hper_nat n
    have hI0 : I' 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    linarith [hsol'.mem_domain.1]

end DomainsTest.Biology.Epidemiology.PreisachVaccinationSIRComplete
