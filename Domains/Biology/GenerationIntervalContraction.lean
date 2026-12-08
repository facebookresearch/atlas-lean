/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean generation interval contraction under competing infectious contacts

For a fixed ordered pair in the general stochastic SIR model, the mean observed
generation interval (the infectious-contact interval conditioned on actual
transmission) is at most the mean intrinsic infectious-contact interval
(conditioned only on finite contact). The escape probability from competing
contacts weights earlier contacts more heavily, since it is antitone in the
contact interval.

## Main results

* `mean_generationInterval_le_mean_contactInterval`: the observed mean is at most
  the intrinsic mean, with equality when the finite contact interval is almost
  surely constant or there is no competition (`S = 1` almost surely on finite
  contacts, i.e. `S (τ ω).toReal = 1` for `μ[|{ω | τ ω < ∞}]`-a.e. `ω`).

## References

* E. Kenah, M. Lipsitch and J. M. Robins, "Generation interval contraction and epidemic
  data analysis" (2007), Sections 2–3, Lemma 1,
  https://doi.org/10.48550/arXiv.0706.2024.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.GenerationIntervalContraction

/-- Integral over a restriction in terms of the conditional measure. -/
private theorem integral_restrict_eq_mul_integral_cond
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Set Ω) (f : Ω → ℝ) (hs : μ s ≠ 0) :
    ∫ ω, f ω ∂μ.restrict s = (μ s).toReal * ∫ ω, f ω ∂μ[|s] := by
  have hcond : μ[|s] = (μ s)⁻¹ • μ.restrict s := rfl
  have hpos : 0 < (μ s).toReal := ENNReal.toReal_pos hs (measure_ne_top μ s)
  rw [hcond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Integral over a conditional measure via the pushforward measure. -/
private theorem integral_cond_eq_toReal_inv_mul_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (t : Set Ω) (X : Ω → ℝ) (hX : AEMeasurable X (μ.restrict t))
    (hXid : AEStronglyMeasurable (fun x : ℝ => x) (Measure.map X (μ.restrict t))) :
    ∫ ω, X ω ∂μ[|t]
      = (μ t).toReal⁻¹ * ∫ x, x ∂Measure.map X (μ.restrict t) := by
  have hcond : μ[|t] = (μ t)⁻¹ • μ.restrict t := rfl
  rw [hcond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  congr 1
  exact (integral_map hX hXid).symm

/-- Integral of an a.e. constant function on a probability space. -/
private theorem integral_eq_of_ae_const
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (c : ℝ) (h : ∀ᵐ ω ∂P, f ω = c) : ∫ ω, f ω ∂P = c := by
  rw [integral_congr_ae h]
  simp [integral_const, Measure.real_def]

/-- Antitone weighting lowers the mean: if `X` is integrable, `X` and `Y` are
measurable, `0 ≤ Y ≤ 1` a.e., `∫ Y > 0`, and `(Y a - Y b) * (X a - X b) ≤ 0`
for a.e. pairs, then the `Y`-weighted mean of `X` is at most the unweighted
mean. The proof expands the nonpositive product-measure integral of
`(Y a - Y b) * (X a - X b)`. -/
private theorem weightedMean_le_of_antitone_pair
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hXint : Integrable X P)
    (hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hYle : ∀ᵐ ω ∂P, Y ω ≤ 1)
    (hYpos : 0 < ∫ ω, Y ω ∂P)
    (hpair : ∀ᵐ a ∂P, ∀ᵐ b ∂P, (Y a - Y b) * (X a - X b) ≤ 0) :
    (∫ ω, Y ω * X ω ∂P) / (∫ ω, Y ω ∂P) ≤ ∫ ω, X ω ∂P := by
  have hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ 1 := by
    filter_upwards [hYnn, hYle] with ω h0 h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hYint : Integrable Y P := Integrable.of_bound hY.aestronglyMeasurable 1 hYb
  have hYXint : Integrable (fun ω => Y ω * X ω) P :=
    hXint.bdd_mul hY.aestronglyMeasurable hYb
  have hHmeas : Measurable (fun z : Ω × Ω => (Y z.1 - Y z.2) * (X z.1 - X z.2)) :=
    ((hY.comp measurable_fst).sub (hY.comp measurable_snd)).mul
      ((hX.comp measurable_fst).sub (hX.comp measurable_snd))
  have hpset : MeasurableSet {z : Ω × Ω | (Y z.1 - Y z.2) * (X z.1 - X z.2) ≤ 0} :=
    hHmeas measurableSet_Iic
  have hHnonpos :
      (fun z : Ω × Ω => (Y z.1 - Y z.2) * (X z.1 - X z.2)) ≤ᵐ[P.prod P] 0 :=
    (Measure.ae_prod_iff_ae_ae hpset).mpr hpair
  have hI1 : Integrable (fun z : Ω × Ω => Y z.1 * X z.1) (P.prod P) :=
    hYXint.comp_fst P
  have hI4 : Integrable (fun z : Ω × Ω => Y z.2 * X z.2) (P.prod P) :=
    hYXint.comp_snd P
  have hI2 : Integrable (fun z : Ω × Ω => Y z.1 * X z.2) (P.prod P) :=
    hYint.mul_prod hXint
  have hI3 : Integrable (fun z : Ω × Ω => Y z.2 * X z.1) (P.prod P) :=
    (hXint.mul_prod hYint).congr (ae_of_all _ fun z => mul_comm _ _)
  have hP1 : P.real Set.univ = (1 : ℝ) := by simp [Measure.real_def]
  have v1 : ∫ z : Ω × Ω, Y z.1 * X z.1 ∂P.prod P = ∫ ω, Y ω * X ω ∂P := by
    rw [integral_fun_fst (fun ω => Y ω * X ω), hP1, one_smul]
  have v4 : ∫ z : Ω × Ω, Y z.2 * X z.2 ∂P.prod P = ∫ ω, Y ω * X ω ∂P := by
    rw [integral_fun_snd (fun ω => Y ω * X ω), hP1, one_smul]
  have v2 : ∫ z : Ω × Ω, Y z.1 * X z.2 ∂P.prod P
      = (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) :=
    integral_prod_mul Y X
  have v3 : ∫ z : Ω × Ω, Y z.2 * X z.1 ∂P.prod P
      = (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) := by
    have e : (∫ z : Ω × Ω, Y z.2 * X z.1 ∂P.prod P)
        = ∫ z : Ω × Ω, X z.1 * Y z.2 ∂P.prod P :=
      integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    rw [e]
    exact (integral_prod_mul X Y).trans (mul_comm _ _)
  have hle : ∫ z : Ω × Ω, (Y z.1 - Y z.2) * (X z.1 - X z.2) ∂P.prod P ≤ 0 :=
    integral_nonpos_of_ae hHnonpos
  have hsplit : ∫ z : Ω × Ω, (Y z.1 - Y z.2) * (X z.1 - X z.2) ∂P.prod P
      = (∫ ω, Y ω * X ω ∂P) - (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P)
        - (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) + (∫ ω, Y ω * X ω ∂P) := by
    have hcongr : (∫ z : Ω × Ω, (Y z.1 - Y z.2) * (X z.1 - X z.2) ∂P.prod P)
        = ∫ z : Ω × Ω, ((Y z.1 * X z.1 - Y z.1 * X z.2) - Y z.2 * X z.1
          + Y z.2 * X z.2) ∂P.prod P :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    have h12 : Integrable (fun z : Ω × Ω => Y z.1 * X z.1 - Y z.1 * X z.2) (P.prod P) :=
      hI1.sub hI2
    have h123 : Integrable
        (fun z : Ω × Ω => (Y z.1 * X z.1 - Y z.1 * X z.2) - Y z.2 * X z.1) (P.prod P) :=
      h12.sub hI3
    rw [hcongr, integral_add h123 hI4, integral_sub h12 hI3, integral_sub hI1 hI2,
      v1, v2, v3, v4]
  have key : ∫ ω, Y ω * X ω ∂P ≤ (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) := by
    rw [hsplit] at hle
    linarith
  rw [div_le_iff₀ hYpos, mul_comm (∫ ω, X ω ∂P) (∫ ω, Y ω ∂P)]
  exact key

/-- **Mean generation interval contraction under competing infectious contacts.**
For a fixed ordered pair in the general stochastic SIR model, `τ` is the positive
infectious-contact interval, with `∞` denoting no contact, and `transmission` is the event
that the first individual infects the second. On this event the generation interval `G`
equals `τ`. The function `S x` is the probability of escaping all competing contacts,
including importations, between the first individual's infection and time `x` later.

The source's escape-weighting mechanism is expressed by `hselection`: the unnormalized
contact-interval law on actual transmissions is the finite-contact law weighted by `S`.
This identity is required after marginalizing the random recovery period. Measurability,
positive conditioning probabilities and integrability make both conditional means finite.
Finite recovery almost surely alone does not imply integrability.

The observed mean is at most the intrinsic mean. Equality holds if the finite contact
interval is almost surely constant or there is no competition (`S = 1` almost surely on
finite contacts). Constancy only within recovery strata does not imply unconditional
equality, since transmission can change the distribution of recovery periods.

Global prevalence and rapid transmission within contact clusters supply global and local
competition, respectively. The source's discussion of fastest contraction and the effect
on estimates using a fixed generation or serial interval distribution is qualitative.
Generation laws can be used with
`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber`; no ordering of those
reproduction-number estimates follows from a mean comparison alone.

Source: E. Kenah, M. Lipsitch and J. M. Robins, "Generation interval contraction and epidemic
data analysis" (2007), Sections 2–3, Lemma 1,
https://doi.org/10.48550/arXiv.0706.2024. -/
public theorem mean_generationInterval_le_mean_contactInterval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ≥0∞) (G : Ω → ℝ) (transmission : Set Ω) (S : ℝ → ℝ)
    (hτ : Measurable τ) (hτpos : ∀ᵐ ω ∂μ, 0 < τ ω)
    (htransmission : MeasurableSet transmission)
    (hfinite : transmission ⊆ {ω | τ ω < ∞})
    (hcfinite : 0 < μ {ω | τ ω < ∞}) (hctransmission : 0 < μ transmission)
    (hG : ∀ᵐ ω ∂μ.restrict transmission, G ω = (τ ω).toReal)
    (hS : Measurable S) (hSrange : ∀ x, 0 ≤ S x ∧ S x ≤ 1)
    (hSanti : AntitoneOn S (Set.Ioi 0))
    (hselection :
      Measure.map (fun ω => (τ ω).toReal) (μ.restrict transmission) =
        (Measure.map (fun ω => (τ ω).toReal) (μ.restrict {ω | τ ω < ∞})).withDensity
          (fun x => ENNReal.ofReal (S x)))
    (hcontactMean : Integrable (fun ω => (τ ω).toReal) μ[|{ω | τ ω < ∞}])
    (hgenerationMean : Integrable G μ[|transmission]) :
    (∫ ω, G ω ∂μ[|transmission]) ≤ ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}] ∧
      ((∃ c : ℝ, ∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], (τ ω).toReal = c) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}]) ∧
      ((∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], S (τ ω).toReal = 1) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}]) := by
  set s : Set Ω := {ω | τ ω < ∞} with hs_def
  set ν : Measure ℝ :=
    Measure.map (fun ω => (τ ω).toReal) (μ.restrict s) with hν_def
  set νT : Measure ℝ :=
    Measure.map (fun ω => (τ ω).toReal) (μ.restrict transmission) with hνT_def
  have hs_meas : MeasurableSet s := by
    have h1 : MeasurableSet (τ ⁻¹' {∞}) := hτ (measurableSet_singleton ∞)
    have h2 : s = (τ ⁻¹' {∞})ᶜ := by
      ext ω
      simp [hs_def, lt_top_iff_ne_top]
    rw [h2]
    exact h1.compl
  have hμs_ne0 : μ s ≠ 0 := ne_of_gt hcfinite
  have hμs_netop : μ s ≠ ∞ := measure_ne_top μ s
  have hμt_ne0 : μ transmission ≠ 0 := ne_of_gt hctransmission
  have hμt_netop : μ transmission ≠ ∞ := measure_ne_top μ transmission
  have : IsProbabilityMeasure μ[|s] := cond_isProbabilityMeasure hμs_ne0
  have : IsProbabilityMeasure μ[|transmission] := cond_isProbabilityMeasure hμt_ne0
  have hνfin : IsFiniteMeasure ν := by rw [hν_def]; infer_instance
  have hX : Measurable (fun ω => (τ ω).toReal) := hτ.ennreal_toReal
  have hY : Measurable (fun ω => S ((τ ω).toReal)) := hS.comp hX
  have hcond_s : μ[|s] = (μ s)⁻¹ • μ.restrict s := rfl
  have hcond_t : μ[|transmission] = (μ transmission)⁻¹ • μ.restrict transmission := rfl
  have hc0s : (μ s)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hμs_netop
  have hμs_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hμs_ne0 hμs_netop
  have hμt_pos : 0 < (μ transmission).toReal :=
    ENNReal.toReal_pos hμt_ne0 hμt_netop
  have hXpos : ∀ᵐ ω ∂μ[|s], 0 < (τ ω).toReal := by
    have hr : ∀ᵐ ω ∂μ.restrict s, 0 < (τ ω).toReal := by
      filter_upwards [ae_restrict_of_ae hτpos, ae_restrict_mem hs_meas] with ω hpos hmem
      have hfin : τ ω < ∞ := hmem
      exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hfin)
    rw [hcond_s]
    exact Measure.ae_smul_measure hr _
  have hYnn : ∀ᵐ ω ∂μ[|s], 0 ≤ S ((τ ω).toReal) :=
    ae_of_all _ fun ω => (hSrange _).1
  have hYle : ∀ᵐ ω ∂μ[|s], S ((τ ω).toReal) ≤ 1 :=
    ae_of_all _ fun ω => (hSrange _).2
  have hpair : ∀ᵐ a ∂μ[|s], ∀ᵐ b ∂μ[|s],
      (S ((τ a).toReal) - S ((τ b).toReal)) * ((τ a).toReal - (τ b).toReal) ≤ 0 := by
    filter_upwards [hXpos] with a ha
    filter_upwards [hXpos] with b hb
    rcases le_total (τ a).toReal (τ b).toReal with h | h
    · have hle : S ((τ b).toReal) ≤ S ((τ a).toReal) :=
        hSanti (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) h
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr h)
    · have hle : S ((τ a).toReal) ≤ S ((τ b).toReal) :=
        hSanti (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr ha) h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr h)
  have hfmT : AEStronglyMeasurable (fun x : ℝ => x) νT :=
    measurable_id.aestronglyMeasurable
  have ha : ∫ ω, (τ ω).toReal ∂μ[|transmission]
      = (μ transmission).toReal⁻¹ * ∫ x, x ∂νT :=
    integral_cond_eq_toReal_inv_mul_map μ transmission _ hX.aemeasurable hfmT
  have hb : ∫ x, x ∂νT = ∫ x, S x * x ∂ν := by
    rw [hselection, integral_withDensity_eq_integral_toReal_smul hS.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (ENNReal.ofReal (S x)).toReal • x = S x * x
    rw [ENNReal.toReal_ofReal (hSrange x).1, smul_eq_mul]
  have hc : ∫ x, S x * x ∂ν
      = (μ s).toReal * ∫ ω, S ((τ ω).toReal) * (τ ω).toReal ∂μ[|s] := by
    have hfm : AEStronglyMeasurable (fun x : ℝ => S x * x) ν :=
      (hS.mul measurable_id).aestronglyMeasurable
    have e1 : ∫ x, S x * x ∂ν
        = ∫ ω, S ((τ ω).toReal) * (τ ω).toReal ∂μ.restrict s :=
      integral_map hX.aemeasurable hfm
    have e2 : ∫ ω, S ((τ ω).toReal) * (τ ω).toReal ∂μ.restrict s
        = (μ s).toReal * ∫ ω, S ((τ ω).toReal) * (τ ω).toReal ∂μ[|s] :=
      integral_restrict_eq_mul_integral_cond μ s _ hμs_ne0
    exact e1.trans e2
  have hd : (μ transmission).toReal
      = (μ s).toReal * ∫ ω, S ((τ ω).toReal) ∂μ[|s] := by
    have e1 : νT Set.univ = μ transmission := by
      rw [hνT_def, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    have e2 : νT Set.univ = ∫⁻ x, ENNReal.ofReal (S x) ∂ν := by
      rw [hselection, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hSb : ∀ᵐ x ∂ν, ‖S x‖ ≤ 1 := by
      filter_upwards with x
      have h0 := (hSrange x).1
      have h1 := (hSrange x).2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hSint : Integrable (fun x => S x) ν :=
      Integrable.of_bound hS.aestronglyMeasurable 1 hSb
    have hSnn : 0 ≤ᵐ[ν] (fun x => S x) := ae_of_all _ fun x => (hSrange x).1
    have hoR := ofReal_integral_eq_lintegral_ofReal hSint hSnn
    have hmass : μ transmission = ∫⁻ x, ENNReal.ofReal (S x) ∂ν := by
      rw [← e1, e2]
    have e3 : ∫ x, S x ∂ν
        = (μ s).toReal * ∫ ω, S ((τ ω).toReal) ∂μ[|s] := by
      have f1 : ∫ x, S x ∂ν = ∫ ω, S ((τ ω).toReal) ∂μ.restrict s :=
        integral_map hX.aemeasurable hS.aestronglyMeasurable
      have f2 : ∫ ω, S ((τ ω).toReal) ∂μ.restrict s
          = (μ s).toReal * ∫ ω, S ((τ ω).toReal) ∂μ[|s] :=
        integral_restrict_eq_mul_integral_cond μ s _ hμs_ne0
      exact f1.trans f2
    have hint_nn : 0 ≤ ∫ x, S x ∂ν := integral_nonneg_of_ae hSnn
    rw [hmass, ← hoR, ENNReal.toReal_ofReal hint_nn, e3]
  have hYpos : 0 < ∫ ω, S ((τ ω).toReal) ∂μ[|s] := by
    have hpos : 0 < (μ s).toReal * ∫ ω, S ((τ ω).toReal) ∂μ[|s] := by
      rw [← hd]; exact hμt_pos
    by_contra hcon
    have hcon' : ∫ ω, S ((τ ω).toReal) ∂μ[|s] ≤ 0 := not_lt.mp hcon
    have hle := mul_nonpos_of_nonneg_of_nonpos hμs_pos.le hcon'
    linarith
  have hcov : (∫ ω, S ((τ ω).toReal) * (τ ω).toReal ∂μ[|s])
      / (∫ ω, S ((τ ω).toReal) ∂μ[|s]) ≤ ∫ ω, (τ ω).toReal ∂μ[|s] :=
    weightedMean_le_of_antitone_pair μ[|s] _ _ hX hY hcontactMean
      hYnn hYle hYpos hpair
  have htrans_eq : ∫ ω, (τ ω).toReal ∂μ[|transmission]
      = (∫ ω, S ((τ ω).toReal) * (τ ω).toReal ∂μ[|s])
        / (∫ ω, S ((τ ω).toReal) ∂μ[|s]) := by
    have hμs_ne : (μ s).toReal ≠ 0 := ne_of_gt hμs_pos
    have hEY_ne : (∫ ω, S ((τ ω).toReal) ∂μ[|s]) ≠ 0 := ne_of_gt hYpos
    have hprod_ne : (μ s).toReal * (∫ ω, S ((τ ω).toReal) ∂μ[|s]) ≠ 0 :=
      mul_ne_zero hμs_ne hEY_ne
    rw [ha, hb, hc, hd]
    field_simp
  have hGae : ∀ᵐ ω ∂μ[|transmission], G ω = (τ ω).toReal := by
    rw [hcond_t]
    exact Measure.ae_smul_measure hG _
  have hGeq : ∫ ω, G ω ∂μ[|transmission]
      = ∫ ω, (τ ω).toReal ∂μ[|transmission] :=
    integral_congr_ae hGae
  refine ⟨?_, ?_, ?_⟩
  · rw [hGeq, htrans_eq]
    exact hcov
  · intro hconst
    obtain ⟨c, hcst⟩ := hconst
    have hPeq : ∫ ω, (τ ω).toReal ∂μ[|s] = c :=
      integral_eq_of_ae_const μ[|s] _ c hcst
    have hcst_r : ∀ᵐ ω ∂μ.restrict s, (τ ω).toReal = c := by
      rw [hcond_s] at hcst
      exact (Measure.ae_ennreal_smul_measure_iff hc0s).mp hcst
    have hcst_t : ∀ᵐ ω ∂μ.restrict transmission, (τ ω).toReal = c :=
      ae_restrict_of_ae_restrict_of_subset hfinite hcst_r
    have hcst_Q : ∀ᵐ ω ∂μ[|transmission], (τ ω).toReal = c := by
      rw [hcond_t]
      exact Measure.ae_smul_measure hcst_t _
    have hQeq : ∫ ω, (τ ω).toReal ∂μ[|transmission] = c :=
      integral_eq_of_ae_const μ[|transmission] _ c hcst_Q
    rw [hGeq, hQeq, hPeq]
  · intro hSeq1
    have h1r : ∀ᵐ ω ∂μ.restrict s, S ((τ ω).toReal) = 1 := by
      rw [hcond_s] at hSeq1
      exact (Measure.ae_ennreal_smul_measure_iff hc0s).mp hSeq1
    have hSeq1meas : MeasurableSet {x : ℝ | S x = 1} := hS (measurableSet_singleton 1)
    have h1ν : ∀ᵐ x ∂ν, S x = 1 :=
      (ae_map_iff hX.aemeasurable hSeq1meas).mpr h1r
    have h1o : (fun x => ENNReal.ofReal (S x)) =ᵐ[ν] 1 := by
      filter_upwards [h1ν] with x hx
      change ENNReal.ofReal (S x) = 1
      rw [hx, ENNReal.ofReal_one]
    have hνTeq : νT = ν := by
      rw [hselection, withDensity_congr_ae h1o, withDensity_one]
    have e1 : νT Set.univ = μ transmission := by
      rw [hνT_def, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    have e2 : ν Set.univ = μ s := by
      rw [hν_def, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
    have hμteq : μ transmission = μ s := by
      rw [← e1, hνTeq, e2]
    have hfmS : AEStronglyMeasurable (fun x : ℝ => x) ν :=
      measurable_id.aestronglyMeasurable
    have ha_s : ∫ ω, (τ ω).toReal ∂μ[|s]
        = (μ s).toReal⁻¹ * ∫ x, x ∂ν :=
      integral_cond_eq_toReal_inv_mul_map μ s _ hX.aemeasurable hfmS
    rw [hGeq, ha, ha_s, hνTeq, hμteq]

end Domains.Biology.GenerationIntervalContraction
