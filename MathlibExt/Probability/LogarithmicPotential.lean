/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The logarithmic potential of a measure on the complex plane

The logarithmic potential `Uμ(z) = -∫ log |z - w| dμ(w)` of a measure `μ` on `ℂ`, as an extended
integral. It keeps the namespace of the wanted statements about it, so that they and other
statements can use it from a proved library.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012), Chapter 2, §2.8; C. Bordenave and D. Chafaï, *Around the
circular law*, Probab. Surv. 9 (2012), 1–89, §4.1.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.LIntegral


/-!
# Local integrability of the logarithmic potential

`WantedExt.Probability.LogarithmicPotential.logarithmicPotential` defines the extended logarithmic
potential. A finite logarithmic moment controls its positive logarithmic part, and integrability
of the logarithmic singularity gives almost-everywhere finiteness and local integrability.

## Main results

- `WantedExt.Probability.LogarithmicPotential.logarithmicPotential_locallyIntegrable` establishes
  pointwise finiteness of the positive part, exclusion of negative infinity, almost-everywhere
  finiteness, and local integrability for probability measures with finite logarithmic moment.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012), Chapter 2, §2.8, Lemma 2.8.1,
https://doi.org/10.1090/gsm/132; C. Bordenave and D. Chafaï, *Around the circular law*,
Probab. Surv. 9 (2012), 1–89, §4.1, https://doi.org/10.1214/11-PS183.
-/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability.LogarithmicPotential

/-- The logarithmic potential `Uμ(z) = -∫ log |z - w| dμ(w)`, as an extended integral.
For `ℓ(w) = log |z - w|`, this is `∫ ℓ⁻ - ∫ ℓ⁺`, with `log 0 = -∞`.
This is defined for every measure `μ`: when both `∫ ℓ⁻` and `∫ ℓ⁺` are infinite,
the value is `-∞` (`⊥`) by the `EReal` subtraction convention `⊤ - ⊤ = ⊥`
(`EReal.sub_top`). See `logarithmicPotential_locallyIntegrable` for probability measures
with finite logarithmic moment. -/
public noncomputable def logarithmicPotential (μ : Measure ℂ) (z : ℂ) : EReal :=
  let ℓ : ℂ → EReal := fun w => ENNReal.log (ENNReal.ofReal ‖z - w‖)
  ((∫⁻ w, (-ℓ w).toENNReal ∂μ) : EReal) - ((∫⁻ w, (ℓ w).toENNReal ∂μ) : EReal)

private noncomputable def posPart (z w : ℂ) : ℝ≥0∞ :=
  (ENNReal.log (ENNReal.ofReal ‖z - w‖)).toENNReal

private noncomputable def negPart (z w : ℂ) : ℝ≥0∞ :=
  (-ENNReal.log (ENNReal.ofReal ‖z - w‖)).toENNReal

private lemma posPart_le (z w : ℂ) :
    posPart z w ≤ ENNReal.ofReal (Real.log (1 + ‖z‖)) +
      ENNReal.ofReal (Real.log (1 + ‖w‖)) := by
  have hz : 0 < 1 + ‖z‖ := by positivity
  have hw : 0 < 1 + ‖w‖ := by positivity
  have hzw : ‖z - w‖ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by
    have hn := norm_sub_le z w
    have hp := mul_nonneg (norm_nonneg z) (norm_nonneg w)
    nlinarith [norm_nonneg z, norm_nonneg w]
  calc
    posPart z w ≤ (ENNReal.log (ENNReal.ofReal ((1 + ‖z‖) * (1 + ‖w‖)))).toENNReal :=
      EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hzw))
    _ = ENNReal.ofReal (Real.log (1 + ‖z‖)) +
        ENNReal.ofReal (Real.log (1 + ‖w‖)) := by
      rw [ENNReal.log_ofReal_of_pos (mul_pos hz hw), EReal.real_coe_toENNReal,
        Real.log_mul hz.ne' hw.ne', ENNReal.ofReal_add]
      · exact Real.log_nonneg (by linarith [norm_nonneg z])
      · exact Real.log_nonneg (by linarith [norm_nonneg w])

private lemma posIntegral_le (μ : Measure ℂ) [IsProbabilityMeasure μ] (z : ℂ) :
    (∫⁻ w, posPart z w ∂μ) ≤ ENNReal.ofReal (Real.log (1 + ‖z‖)) +
      ∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ := by
  calc
    (∫⁻ w, posPart z w ∂μ) ≤ ∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖z‖)) +
        ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ := lintegral_mono (posPart_le z)
    _ = _ := by rw [lintegral_add_left measurable_const]; simp

private lemma posPart_lintegral_lt_top (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) (z : ℂ) :
    (∫⁻ w, posPart z w ∂μ) < ⊤ := by
  exact lt_of_le_of_lt (posIntegral_le μ z)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hlog⟩)

private lemma logarithmicPotential_eq (μ : Measure ℂ) (z : ℂ) :
    logarithmicPotential μ z =
      ((∫⁻ w, negPart z w ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ w, posPart z w ∂μ : ℝ≥0∞) : EReal) := by
  unfold logarithmicPotential negPart posPart
  rfl

private lemma potential_ne_bot (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) (z : ℂ) :
    logarithmicPotential μ z ≠ ⊥ := by
  rw [logarithmicPotential_eq]
  have hB := (posPart_lintegral_lt_top μ hlog z).ne
  rw [← EReal.coe_ennreal_toReal hB]
  by_cases hA : (∫⁻ w, negPart z w ∂μ) = ⊤
  · simp [hA]
  · rw [← EReal.coe_ennreal_toReal hA]
    simp [← EReal.coe_sub]

private lemma measurable_uncurry_negPart :
    Measurable (Function.uncurry fun z w => negPart z w) := by
  unfold negPart Function.uncurry
  exact ((ENNReal.log_monotone.measurable.comp
    (measurable_fst.sub measurable_snd).norm.ennreal_ofReal).neg).ereal_toENNReal

private lemma measurable_uncurry_posPart :
    Measurable (Function.uncurry fun z w => posPart z w) := by
  unfold posPart Function.uncurry
  exact (ENNReal.log_monotone.measurable.comp
    (measurable_fst.sub measurable_snd).norm.ennreal_ofReal).ereal_toENNReal

private lemma negPart_eq_ofReal (z w : ℂ) (h : z ≠ w) :
    negPart z w = ENNReal.ofReal (-Real.log ‖z - w‖) := by
  unfold negPart
  rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)), ← EReal.coe_neg]
  rfl

private lemma negPart_eq_zero_of_one_le (u : ℂ) (hu : 1 ≤ ‖u‖) :
    negPart u 0 = 0 := by
  unfold negPart
  apply EReal.toENNReal_of_nonpos
  apply EReal.neg_le_zero.mpr
  apply ENNReal.zero_le_log_iff.mpr
  simpa using ENNReal.ofReal_le_ofReal hu

private lemma lintegral_negLogAbs_lt_top :
    (∫⁻ x in Set.Icc (-1) 1, ENNReal.ofReal (-Real.log |x|) ∂(volume : Measure ℝ)) < ⊤ := by
  have h : IntegrableOn (fun x : ℝ => -Real.log |x|) (Set.Icc (-1) 1) := by
    simp_rw [Real.log_abs]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)).mp intervalIntegral.intervalIntegrable_log').neg
  exact lt_of_le_of_lt (lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (le_abs_self (-Real.log |x|)))
      ((hasFiniteIntegral_iff_norm _).mp h.hasFiniteIntegral)

private lemma lintegral_fst_lt_top :
    (∫⁻ p in Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1, ENNReal.ofReal (-Real.log |p.1|)
      ∂(volume : Measure (ℝ × ℝ))) < ⊤ := by
  change (∫⁻ p in Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1,
    ENNReal.ofReal (-Real.log |p.1|) ∂(volume : Measure ℝ).prod volume) < ⊤
  rw [← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_lt_top lintegral_negLogAbs_lt_top (by simp)

private lemma image_closedBall_subset_square :
    Complex.measurableEquivRealProd '' Metric.closedBall (0 : ℂ) 1 ⊆
      Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by
  rintro _ ⟨u, hu, rfl⟩
  have hn : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hr := (Complex.abs_re_le_norm u).trans hn
  have hi := (Complex.abs_im_le_norm u).trans hn
  simpa only [Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Icc,
    ← abs_le] using And.intro hr hi

private lemma lintegral_re_lt_top :
    (∫⁻ u in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal (-Real.log |u.re|)
      ∂(volume : Measure ℂ)) < ⊤ := by
  have he := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ENNReal.ofReal (-Real.log |p.1|)) (Metric.closedBall (0 : ℂ) 1)
  change (∫⁻ u in Metric.closedBall (0 : ℂ) 1,
    ENNReal.ofReal (-Real.log |(Complex.measurableEquivRealProd u).1|)) < ⊤
  rw [he]
  exact lt_of_le_of_lt (lintegral_mono_set image_closedBall_subset_square) lintegral_fst_lt_top

private lemma ae_re_ne_zero : ∀ᵐ u ∂(volume : Measure ℂ), u.re ≠ 0 := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae h)

private lemma negPart_disk_lt_top :
    (∫⁻ u in Metric.closedBall (0 : ℂ) 1, negPart u 0 ∂(volume : Measure ℂ)) < ⊤ := by
  apply lt_of_le_of_lt _ lintegral_re_lt_top
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae ae_re_ne_zero] with u hu
  have hu0 : u ≠ 0 := by intro h; exact hu (h ▸ rfl)
  rw [negPart_eq_ofReal u 0 hu0, sub_zero]
  apply ENNReal.ofReal_le_ofReal
  exact neg_le_neg (Real.log_le_log (abs_pos.mpr hu) (Complex.abs_re_le_norm u))

private lemma negPart_integral_lt_top :
    (∫⁻ u, negPart u 0 ∂(volume : Measure ℂ)) < ⊤ := by
  rw [← setLIntegral_eq_of_support_subset (s := Metric.closedBall (0 : ℂ) 1)]
  · exact negPart_disk_lt_top
  · intro u hu
    by_contra h
    apply hu
    exact negPart_eq_zero_of_one_le u (by
      exact (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using h)).le)

private lemma measurable_negIntegral (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measurable fun z : ℂ => ∫⁻ w, negPart z w ∂μ :=
  measurable_uncurry_negPart.lintegral_prod_right

private lemma measurable_posIntegral (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measurable fun z : ℂ => ∫⁻ w, posPart z w ∂μ :=
  measurable_uncurry_posPart.lintegral_prod_right

private lemma lintegral_negPart_ball_lt_top (μ : Measure ℂ) [IsProbabilityMeasure μ] (R : ℝ) :
    (∫⁻ z in Metric.closedBall (0 : ℂ) R, (∫⁻ w, negPart z w ∂μ)
      ∂(volume : Measure ℂ)) < ⊤ := by
  rw [lintegral_lintegral_swap measurable_uncurry_negPart.aemeasurable]
  calc
    (∫⁻ w, ∫⁻ z in Metric.closedBall (0 : ℂ) R, negPart z w ∂volume ∂μ) ≤
        ∫⁻ w, ∫⁻ z, negPart z w ∂volume ∂μ :=
      lintegral_mono fun w => by
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (μ := (volume : Measure ℂ)) (f := fun z => negPart z w)
            (Set.subset_univ (Metric.closedBall (0 : ℂ) R)))
    _ = ∫⁻ w, ∫⁻ u, negPart u 0 ∂volume ∂μ := by
      apply lintegral_congr
      intro w
      simpa only [negPart, sub_zero] using
        lintegral_sub_right_eq_self (μ := (volume : Measure ℂ))
          (fun u : ℂ => (-ENNReal.log (ENNReal.ofReal ‖u‖)).toENNReal) w
    _ = ∫⁻ u, negPart u 0 ∂volume := by simp
    _ < ⊤ := negPart_integral_lt_top

private lemma lintegral_posPart_ball_lt_top (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) (R : ℝ) :
    (∫⁻ z in Metric.closedBall (0 : ℂ) R, (∫⁻ w, posPart z w ∂μ)
      ∂(volume : Measure ℂ)) < ⊤ := by
  calc
    (∫⁻ z in Metric.closedBall (0 : ℂ) R, (∫⁻ w, posPart z w ∂μ) ∂volume) ≤
        ∫⁻ _ in Metric.closedBall (0 : ℂ) R,
          ENNReal.ofReal (Real.log (1 + |R|)) +
            (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) ∂volume := by
      apply setLIntegral_mono' measurableSet_closedBall
      intro z hz
      apply (posIntegral_le μ z).trans
      apply add_le_add _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      apply Real.log_le_log (by positivity)
      have hn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      linarith [le_abs_self R]
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hlog⟩)
        measure_closedBall_lt_top

private lemma negIntegral_ae_lt_top (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂(volume : Measure ℂ), (∫⁻ w, negPart z w ∂μ) < ⊤ := by
  have h : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.closedBall (0 : ℂ) n →
      (∫⁻ w, negPart z w ∂μ) < ⊤ := by
    intro n
    exact (ae_restrict_iff' measurableSet_closedBall).mp
      (ae_lt_top (measurable_negIntegral μ) (lintegral_negPart_ball_lt_top μ n).ne)
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact hz n (by simpa [Metric.mem_closedBall, dist_zero_right] using hn.le)

private lemma parts_locallyIntegrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    LocallyIntegrable (fun z => (∫⁻ w, negPart z w ∂μ).toReal) (volume : Measure ℂ) ∧
      LocallyIntegrable (fun z => (∫⁻ w, posPart z w ∂μ).toReal) (volume : Measure ℂ) := by
  constructor <;> apply locallyIntegrable_iff.mpr <;> intro K hK
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    have h : IntegrableOn (fun z => (∫⁻ w, negPart z w ∂μ).toReal)
        (Metric.closedBall (0 : ℂ) R) (volume : Measure ℂ) :=
      integrable_toReal_of_lintegral_ne_top (measurable_negIntegral μ).aemeasurable
        (lintegral_negPart_ball_lt_top μ R).ne
    exact h.mono_set hR
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    have h : IntegrableOn (fun z => (∫⁻ w, posPart z w ∂μ).toReal)
        (Metric.closedBall (0 : ℂ) R) (volume : Measure ℂ) :=
      integrable_toReal_of_lintegral_ne_top (measurable_posIntegral μ).aemeasurable
        (lintegral_posPart_ball_lt_top μ hlog R).ne
    exact h.mono_set hR

private lemma potential_ae_ne_top (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    ∀ᵐ z ∂(volume : Measure ℂ), logarithmicPotential μ z ≠ ⊤ := by
  filter_upwards [negIntegral_ae_lt_top μ] with z hz
  rw [logarithmicPotential_eq, ← EReal.coe_ennreal_toReal hz.ne,
    ← EReal.coe_ennreal_toReal (posPart_lintegral_lt_top μ hlog z).ne, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

private lemma potential_locallyIntegrable (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    LocallyIntegrable (fun z => (logarithmicPotential μ z).toReal) (volume : Measure ℂ) := by
  obtain ⟨hA, hB⟩ := parts_locallyIntegrable μ hlog
  apply (hA.sub hB).congr
  filter_upwards [negIntegral_ae_lt_top μ] with z hz
  rw [logarithmicPotential_eq, ← EReal.coe_ennreal_toReal hz.ne,
    ← EReal.coe_ennreal_toReal (posPart_lintegral_lt_top μ hlog z).ne, ← EReal.coe_sub,
    EReal.toReal_coe]
  rfl

/-- **Local integrability of the logarithmic potential.** A probability measure on the
complex plane with finite logarithmic moment `∫ log (1 + |w|) dμ(w) < ∞` has logarithmic potential
`Uμ(z) = -∫ log |z - w| dμ(w)` taking values in `(-∞, +∞]` and locally integrable
with respect to planar Lebesgue measure.

The moment condition is a finite nonnegative extended integral. The positive part of
`log |z - w|` has finite integral for every `z`, making the defining difference well-defined.
The potential is finite Lebesgue-almost everywhere; its real representative is locally
integrable. This finiteness clause retains the extended-valued meaning when using `EReal.toReal`.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012),
https://doi.org/10.1090/gsm/132; C. Bordenave and D. Chafaï, *Around the circular law*,
Probab. Surv. 9 (2012), 1–89, §4.1, pp. 18–19, (4.1) and the paragraph between (4.2) and (4.3),
https://doi.org/10.1214/11-PS183. -/
public theorem logarithmicPotential_locallyIntegrable (μ : Measure ℂ)
    [IsProbabilityMeasure μ]
    (hlog : (∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖w‖)) ∂μ) < ⊤) :
    (∀ z : ℂ, (∫⁻ w, (ENNReal.log (ENNReal.ofReal ‖z - w‖)).toENNReal ∂μ) < ⊤) ∧
    (∀ z : ℂ, logarithmicPotential μ z ≠ ⊥) ∧
    (∀ᵐ z ∂(volume : Measure ℂ), logarithmicPotential μ z ≠ ⊤) ∧
    LocallyIntegrable (fun z => (logarithmicPotential μ z).toReal) (volume : Measure ℂ) := by
  exact ⟨posPart_lintegral_lt_top μ hlog, potential_ne_bot μ hlog,
    potential_ae_ne_top μ hlog, potential_locallyIntegrable μ hlog⟩

end WantedExt.Probability.LogarithmicPotential
