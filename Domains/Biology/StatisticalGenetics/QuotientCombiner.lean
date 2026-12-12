/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Quotient combiner of an independent p-value and e-value

The quotient combiner `Q(p, e) = min (p / e) 1` sends an independent valid p-value and
e-value to a valid p-value, and it is admissible among the validity-preserving combiners
that are nondecreasing in the p-value and nonincreasing in the e-value.

## Main results

* `quotientCombiner`: the quotient `min (p / e) 1` with extended nonnegative division.
* `quotientCombiner_valid_and_admissible`: validity of `Q(P, E)` for independent eligible
  pairs, and admissibility of `Q` in the source's monotone class.

## References

* N. Ignatiadis, R. Wang and A. Ramdas, "E-values as unnormalized weights in multiple
  testing", Biometrika (2023), https://doi.org/10.1093/biomet/asad057, manuscript Section 3.1,
  Theorem 3.1 and Remark 3.2; supplement Section S1.1(ii).
-/

@[expose] public section

namespace WantedExt.Biology.QuotientCombinerWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped ENNReal

/-- The quotient `min (p / e) 1`, with extended nonnegative division: `0 / 0 = 0`,
positive `p / 0 = ∞`, and `p / ∞ = 0`. Clipping precedes conversion to a real value. -/
noncomputable def quotientCombiner (p : unitInterval) (e : ℝ≥0∞) : unitInterval :=
  ⟨(min (ENNReal.ofReal (p : ℝ) / e) 1).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩

/-- Pointwise level-set description of the combiner: for `ε ∈ (0, 1)`, the real inequality
`(Q(p, e) : ℝ) ≤ ε` holds iff `ofReal p ≤ ofReal ε * e` in `ℝ≥0∞`. -/
private theorem quotientCombiner_le_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (p : unitInterval) (e : ℝ≥0∞) :
    (((quotientCombiner p e : unitInterval)) : ℝ) ≤ ε ↔
      ENNReal.ofReal (p : ℝ) ≤ ENNReal.ofReal ε * e := by
  have hmin : min (ENNReal.ofReal (p : ℝ) / e) 1 ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hε1' : ENNReal.ofReal ε < 1 := ENNReal.ofReal_lt_one.mpr hε1
  have hreal : (min (ENNReal.ofReal (p : ℝ) / e) 1).toReal ≤ ε ↔
      min (ENNReal.ofReal (p : ℝ) / e) 1 ≤ ENNReal.ofReal ε :=
    calc (min (ENNReal.ofReal (p : ℝ) / e) 1).toReal ≤ ε
          ↔ (min (ENNReal.ofReal (p : ℝ) / e) 1).toReal ≤ (ENNReal.ofReal ε).toReal := by
            rw [ENNReal.toReal_ofReal hε0.le]
      _ ↔ min (ENNReal.ofReal (p : ℝ) / e) 1 ≤ ENNReal.ofReal ε :=
        ENNReal.toReal_le_toReal hmin ENNReal.ofReal_ne_top
  have hmin' : min (ENNReal.ofReal (p : ℝ) / e) 1 ≤ ENNReal.ofReal ε ↔
      ENNReal.ofReal (p : ℝ) / e ≤ ENNReal.ofReal ε := by
    constructor
    · intro h
      rcases min_le_iff.mp h with h | h
      · exact h
      · exact absurd h (not_le_of_gt hε1')
    · intro h
      exact (min_le_left _ _).trans h
  have hdiv : ENNReal.ofReal (p : ℝ) / e ≤ ENNReal.ofReal ε ↔
      ENNReal.ofReal (p : ℝ) ≤ ENNReal.ofReal ε * e :=
    ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
      (Or.inr (ne_of_gt (ENNReal.ofReal_pos.mpr hε0)))
  exact hreal.trans (hmin'.trans hdiv)

/-- Measurability of the combiner level set in the product, via the division-free description:
for `ε ∈ (0, 1)` the set is `{(e, p) | ofReal p ≤ ofReal ε * e}`. -/
private theorem measurableSet_quotientCombiner_level {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    MeasurableSet {x : ℝ≥0∞ × unitInterval |
      ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε} := by
  have heq : {x : ℝ≥0∞ × unitInterval |
        ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε} =
      {x | ENNReal.ofReal ((x.2 : unitInterval) : ℝ) ≤ ENNReal.ofReal ε * x.1} := by
    ext x
    exact quotientCombiner_le_iff hε0 hε1 x.2 x.1
  rw [heq]
  apply measurableSet_le
  · apply Measurable.ennreal_ofReal
    exact unitInterval.measurableEmbedding_coe.measurable.comp measurable_snd
  · exact measurable_const.mul measurable_fst

/-- Inner estimate: the `P`-marginal of the combiner level set at `e` is at most `ε * e`.
For `c = ofReal ε * e ≠ ∞` this is validity of `P` at level `c.toReal` (or the bound `1 ≤ c`
when `c.toReal > 1`); for `c = ∞` it is trivial. -/
private theorem map_pvalue_level_le (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → unitInterval) (hPm : Measurable P)
    (hP : IsValidPValue μ (fun ω => ((P ω : unitInterval) : ℝ)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (e : ℝ≥0∞) :
    (μ.map P) {p : unitInterval | ((quotientCombiner p e : unitInterval) : ℝ) ≤ ε} ≤
      ENNReal.ofReal ε * e := by
  have heq : {p : unitInterval | ((quotientCombiner p e : unitInterval) : ℝ) ≤ ε} =
      {p | ENNReal.ofReal ((p : unitInterval) : ℝ) ≤ ENNReal.ofReal ε * e} := by
    ext p
    exact quotientCombiner_le_iff hε0 hε1 p e
  rw [heq]
  by_cases hc : ENNReal.ofReal ε * e = ∞
  · rw [hc]
    exact le_top
  · have hmeas : MeasurableSet {p : unitInterval |
        ENNReal.ofReal ((p : unitInterval) : ℝ) ≤ ENNReal.ofReal ε * e} :=
      measurableSet_le (Measurable.ennreal_ofReal unitInterval.measurableEmbedding_coe.measurable)
        measurable_const
    rw [Measure.map_apply hPm hmeas]
    have hset : P ⁻¹' {p : unitInterval |
          ENNReal.ofReal ((p : unitInterval) : ℝ) ≤ ENNReal.ofReal ε * e} =
        {ω | ((P ω : unitInterval) : ℝ) ≤ (ENNReal.ofReal ε * e).toReal} := by
      ext ω
      exact ENNReal.ofReal_le_iff_le_toReal hc
    rw [hset]
    by_cases h1 : (ENNReal.ofReal ε * e).toReal ≤ 1
    · calc μ {ω | ((P ω : unitInterval) : ℝ) ≤ (ENNReal.ofReal ε * e).toReal}
          ≤ ENNReal.ofReal (ENNReal.ofReal ε * e).toReal :=
            hP _ ⟨ENNReal.toReal_nonneg, h1⟩
        _ = ENNReal.ofReal ε * e := ENNReal.ofReal_toReal hc
    · calc μ {ω | ((P ω : unitInterval) : ℝ) ≤ (ENNReal.ofReal ε * e).toReal} ≤ 1 :=
            prob_le_one
        _ ≤ ENNReal.ofReal ε * e := by
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
              _ ≤ ENNReal.ofReal (ENNReal.ofReal ε * e).toReal :=
                  ENNReal.ofReal_le_ofReal (le_of_not_ge h1)
              _ = ENNReal.ofReal ε * e := ENNReal.ofReal_toReal hc

/-- Validity of the quotient combiner for an independent eligible pair: conditioning on `E`
via the product law, the inner `P`-probability is at most `ε * e`, and integrating against
the e-value law gives `ε * E[E] ≤ ε`. -/
private theorem quotientCombiner_valid (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
    (hPm : Measurable P) (hEm : Measurable E)
    (hP : IsValidPValue μ (fun ω => ((P ω : unitInterval) : ℝ)))
    (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ) :
    IsValidPValue μ (fun ω => ((quotientCombiner (P ω) (E ω) : unitInterval) : ℝ)) := by
  rw [isValidPValue_iff_forall_mem_Ioo]
  intro ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hsmeas : MeasurableSet {x : ℝ≥0∞ × unitInterval |
      ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε} :=
    measurableSet_quotientCombiner_level hε0 hε1
  have hmap : μ.map (fun ω => (E ω, P ω)) = (μ.map E).prod (μ.map P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hEm.aemeasurable hPm.aemeasurable).mp hPE.symm
  have hset : {ω | ((quotientCombiner (P ω) (E ω) : unitInterval) : ℝ) ≤ ε} =
      (fun ω => (E ω, P ω)) ⁻¹' {x : ℝ≥0∞ × unitInterval |
        ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε} := rfl
  have hsec : (fun e => (μ.map P) (Prod.mk e ⁻¹' {x : ℝ≥0∞ × unitInterval |
      ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε})) ≤
      fun e => ENNReal.ofReal ε * e := by
    intro e
    exact map_pvalue_level_le Ω μ P hPm hP hε0 hε1 e
  calc μ {ω | ((quotientCombiner (P ω) (E ω) : unitInterval) : ℝ) ≤ ε}
      = (μ.map (fun ω => (E ω, P ω))) {x : ℝ≥0∞ × unitInterval |
          ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε} := by
        rw [hset, ← Measure.map_apply (hEm.prodMk hPm) hsmeas]
    _ = ((μ.map E).prod (μ.map P)) {x : ℝ≥0∞ × unitInterval |
          ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε} := by rw [hmap]
    _ = ∫⁻ e, (μ.map P) (Prod.mk e ⁻¹' {x : ℝ≥0∞ × unitInterval |
          ((quotientCombiner x.2 x.1 : unitInterval) : ℝ) ≤ ε}) ∂(μ.map E) :=
        Measure.prod_apply hsmeas
    _ ≤ ∫⁻ e, ENNReal.ofReal ε * e ∂(μ.map E) := lintegral_mono hsec
    _ = ENNReal.ofReal ε * ∫⁻ e, e ∂(μ.map E) := lintegral_const_mul _ measurable_id
    _ = ENNReal.ofReal ε * ∫⁻ ω, E ω ∂μ := by
        have hlm : ∫⁻ e, e ∂(μ.map E) = ∫⁻ ω, E ω ∂μ := lintegral_map measurable_id hEm
        rw [hlm]
    _ ≤ ENNReal.ofReal ε * 1 := by gcongr
    _ = ENNReal.ofReal ε := mul_one _

/-- Mass of `true` under the Bernoulli law: `bernoulliMeasure` assigns `q` to `true`. -/
private theorem bernoulli_singleton_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliMeasure true false ⟨q, hq0, hq1⟩ {true} =
      ENNReal.ofReal q := by
  classical
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (show (true : Bool) ∈ ({true} : Set Bool) from by simp)
    (show (false : Bool) ∉ ({true} : Set Bool) from by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal hq0).symm

/-- Mass of `false` under the Bernoulli law: `bernoulliMeasure` assigns `1 - q` to `false`. -/
private theorem bernoulli_singleton_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliMeasure true false ⟨q, hq0, hq1⟩ {false} =
      ENNReal.ofReal (1 - q) := by
  classical
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
    (show (true : Bool) ∉ ({false} : Set Bool) from by simp)
    (show (false : Bool) ∈ ({false} : Set Bool) from by simp)]
  exact (ENNReal.ofReal_eq_coe_nnreal (x := 1 - q) (by linarith)).symm

/-- Two-point p-value: `p₀` on `true`, `1` on `false`. -/
private noncomputable def twoPointP (p₀ : ℝ) (hp00 : 0 ≤ p₀) (hp01 : p₀ ≤ 1) :
    Bool → unitInterval :=
  fun b => if b then ⟨p₀, hp00, hp01⟩ else ⟨1, zero_le_one, le_rfl⟩

/-- The two-point p-value is valid on the product with any probability `E`-law. -/
private theorem isValidPValue_twoPointP (p₀ : ℝ) (hp00 : 0 ≤ p₀) (hp01 : p₀ ≤ 1)
    (μ₂ : Measure Bool) [IsProbabilityMeasure μ₂] :
    IsValidPValue ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod μ₂)
      (fun ω => (((twoPointP p₀ hp00 hp01 ω.1 : unitInterval)) : ℝ)) := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  have hset : {ω : Bool × Bool | (((twoPointP p₀ hp00 hp01 ω.1 : unitInterval)) : ℝ) ≤ t} =
      {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ t} ×ˢ Set.univ := by
    ext ω
    simp
  rw [hset, Measure.prod_prod, measure_univ, mul_one]
  by_cases ht1' : t = 1
  · subst ht1'
    rw [ENNReal.ofReal_one]
    exact prob_le_one
  · by_cases htp : p₀ ≤ t
    · have hset2 : {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ t} =
          {true} := by
        ext b
        cases b
        · have hne : ¬ (1 : ℝ) ≤ t := by
            intro h
            apply ht1'
            linarith
          simpa [twoPointP] using hne
        · simpa [twoPointP] using htp
      rw [hset2, bernoulli_singleton_true p₀ hp00 hp01]
      exact ENNReal.ofReal_le_ofReal htp
    · have hset2 : {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ t} = ∅ := by
        ext b
        cases b
        · have hne : ¬ (1 : ℝ) ≤ t := by
            intro h
            apply ht1'
            linarith
          simpa [twoPointP] using hne
        · simpa [twoPointP] using htp
      rw [hset2, measure_empty]
      exact zero_le

/-- Integral of a two-point e-value on the product: the `P`-coordinate integrates out. -/
private theorem lintegral_twoPointE (p₀ qE : ℝ) (hp00 : 0 ≤ p₀) (hp01 : p₀ ≤ 1)
    (hqE0 : 0 ≤ qE) (hqE1 : qE ≤ 1) (Y : Bool → ℝ≥0∞) :
    ∫⁻ ω, Y ω.2 ∂((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
      (bernoulliMeasure true false ⟨qE, hqE0, hqE1⟩)) =
      ENNReal.ofReal qE * Y true + ENNReal.ofReal (1 - qE) * Y false := by
  have hinner : ∫⁻ j, Y j ∂bernoulliMeasure true false ⟨qE, hqE0, hqE1⟩ =
      ENNReal.ofReal qE * Y true + ENNReal.ofReal (1 - qE) * Y false := by
    rw [lintegral_fintype, Fintype.sum_bool, bernoulli_singleton_true qE hqE0 hqE1,
      bernoulli_singleton_false qE hqE0 hqE1]
    ring
  have hprod : ∫⁻ ω, Y ω.2 ∂((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
      (bernoulliMeasure true false ⟨qE, hqE0, hqE1⟩)) =
      ∫⁻ _x, (∫⁻ j, Y j ∂bernoulliMeasure true false ⟨qE, hqE0, hqE1⟩)
        ∂bernoulliMeasure true false ⟨p₀, hp00, hp01⟩ :=
    lintegral_prod _ ((measurable_of_countable _).aemeasurable)
  rw [hprod, hinner, lintegral_const, measure_univ, mul_one]

/-- Mass of the two-point p-value level set at its own level: `μ₁{P₁ ≤ p₀} = ofReal p₀`. -/
private theorem bernoulli_twoPointP_level (p₀ : ℝ) (hp00 : 0 ≤ p₀) (hp01 : p₀ ≤ 1) :
    bernoulliMeasure true false ⟨p₀, hp00, hp01⟩
        {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ p₀} =
      ENNReal.ofReal p₀ := by
  by_cases hp01eq : (p₀ : ℝ) = 1
  · have hset : {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ p₀} =
        Set.univ := by
      ext b
      cases b
      · have h1le : (1 : ℝ) ≤ p₀ := by rw [← hp01eq]
        simpa [twoPointP] using h1le
      · simp [twoPointP]
    rw [hset, measure_univ, hp01eq, ENNReal.ofReal_one]
  · have hset : {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ p₀} =
        {true} := by
      ext b
      cases b
      · have hne : ¬ (1 : ℝ) ≤ p₀ := by
          intro h
          apply hp01eq
          linarith
        simpa [twoPointP] using hne
      · simp [twoPointP]
    rw [hset, bernoulli_singleton_true p₀ hp00 hp01]

/-- Transport of a base witness along `ULift`: a two-point witness on `Bool × Bool` together
with a measurable set of `F`-level mass exceeding `t` lifts to the witness universe, where it
contradicts validity-preservation. -/
private theorem admissibility_of_base_witness
    (F : unitInterval → ℝ≥0∞ → unitInterval)
    (hFvalid : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
      (_hPm : Measurable P) (_hEm : Measurable E)
      (_hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
      (_hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (_hPE : IndepFun P E μ),
      IsValidPValue μ (fun ω => (F (P ω) (E ω) : ℝ)))
    (μB : Measure (Bool × Bool)) [IsProbabilityMeasure μB]
    (PB : Bool × Bool → unitInterval) (EB : Bool × Bool → ℝ≥0∞)
    (hPmB : Measurable PB) (hEmB : Measurable EB)
    (hPB : IsValidPValue μB (fun ω => (PB ω : ℝ)))
    (hEB : (∫⁻ ω, EB ω ∂μB) ≤ 1) (hPEB : IndepFun PB EB μB)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (A : Set (Bool × Bool)) (hAmeas : MeasurableSet A)
    (hAsub : A ⊆ {ω | ((F (PB ω) (EB ω) : unitInterval) : ℝ) ≤ t})
    (hAmu : ENNReal.ofReal t < μB A) :
    False := by
  have hdown : Measurable (ULift.down : ULift (Bool × Bool) → Bool × Bool) :=
    MeasurableEquiv.ulift.measurable
  have hup : Measurable (ULift.up : Bool × Bool → ULift (Bool × Bool)) :=
    MeasurableEquiv.ulift.symm.measurable
  have hprobW : IsProbabilityMeasure (μB.map ULift.up) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hup MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hPmW : Measurable (fun w : ULift (Bool × Bool) => PB w.down) := hPmB.comp hdown
  have hEmW : Measurable (fun w : ULift (Bool × Bool) => EB w.down) := hEmB.comp hdown
  have hpairW : Measurable (fun w : ULift (Bool × Bool) => (PB w.down, EB w.down)) :=
    hPmW.prodMk hEmW
  have hPW : IsValidPValue (μB.map ULift.up)
      (fun w : ULift (Bool × Bool) => ((PB w.down : unitInterval) : ℝ)) := by
    intro s hs
    have hmeasW : MeasurableSet {w : ULift (Bool × Bool) | ((PB w.down : unitInterval) : ℝ) ≤ s} :=
      measurableSet_le
        (unitInterval.measurableEmbedding_coe.measurable.comp (hPmB.comp hdown)) measurable_const
    have hset : ULift.up ⁻¹' {w : ULift (Bool × Bool) | ((PB w.down : unitInterval) : ℝ) ≤ s} =
        {ω : Bool × Bool | ((PB ω : unitInterval) : ℝ) ≤ s} := rfl
    rw [Measure.map_apply hup hmeasW, hset]
    exact hPB s hs
  have hEW : (∫⁻ w, EB w.down ∂(μB.map ULift.up)) ≤ 1 := by
    have hmap : ∫⁻ w, EB w.down ∂(μB.map ULift.up) = ∫⁻ ω, EB ω ∂μB :=
      lintegral_map (hEmB.comp hdown) hup
    rw [hmap]
    exact hEB
  have eP : (μB.map ULift.up).map (fun w : ULift (Bool × Bool) => PB w.down) = μB.map PB := by
    rw [Measure.map_map hPmW hup]
    rfl
  have eE : (μB.map ULift.up).map (fun w : ULift (Bool × Bool) => EB w.down) = μB.map EB := by
    rw [Measure.map_map hEmW hup]
    rfl
  have ePE : (μB.map ULift.up).map (fun w : ULift (Bool × Bool) => (PB w.down, EB w.down)) =
      μB.map (fun ω : Bool × Bool => (PB ω, EB ω)) := by
    rw [Measure.map_map hpairW hup]
    rfl
  have hPEW : IndepFun (fun w : ULift (Bool × Bool) => PB w.down)
      (fun w : ULift (Bool × Bool) => EB w.down) (μB.map ULift.up) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hPmW.aemeasurable hEmW.aemeasurable]
    have hbase := (indepFun_iff_map_prod_eq_prod_map_map hPmB.aemeasurable
      hEmB.aemeasurable).mp hPEB
    calc (μB.map ULift.up).map (fun w : ULift (Bool × Bool) => (PB w.down, EB w.down))
          = μB.map (fun ω : Bool × Bool => (PB ω, EB ω)) := ePE
      _ = (μB.map PB).prod (μB.map EB) := hbase
      _ = ((μB.map ULift.up).map (fun w : ULift (Bool × Bool) => PB w.down)).prod
            ((μB.map ULift.up).map (fun w : ULift (Bool × Bool) => EB w.down)) := by
          rw [eP, eE]
  have hvalidW := hFvalid (ULift (Bool × Bool)) (μB.map ULift.up)
    (fun w => PB w.down) (fun w => EB w.down) hPmW hEmW hPW hEW hPEW
  have hconseqW : (μB.map ULift.up)
      {w : ULift (Bool × Bool) | ((F (PB w.down) (EB w.down) : unitInterval) : ℝ) ≤ t} ≤
      ENNReal.ofReal t := hvalidW _ ⟨ht0, ht1⟩
  have hAWmeas : MeasurableSet (ULift.down ⁻¹' A) := hdown hAmeas
  have hAup : ULift.up ⁻¹' (ULift.down ⁻¹' A) = A := rfl
  have hAWsub : ULift.down ⁻¹' A ⊆
      {w : ULift (Bool × Bool) | ((F (PB w.down) (EB w.down) : unitInterval) : ℝ) ≤ t} :=
    fun w hw => hAsub hw
  have hleW : μB A ≤ (μB.map ULift.up)
      {w : ULift (Bool × Bool) | ((F (PB w.down) (EB w.down) : unitInterval) : ℝ) ≤ t} := by
    calc μB A = (μB.map ULift.up) (ULift.down ⁻¹' A) := by
          rw [Measure.map_apply hup hAWmeas, hAup]
      _ ≤ (μB.map ULift.up)
          {w : ULift (Bool × Bool) | ((F (PB w.down) (EB w.down) : unitInterval) : ℝ) ≤ t} :=
          measure_mono hAWsub
  exact absurd (le_trans hleW hconseqW) (not_le_of_gt hAmu)

/-- Admissibility of the quotient combiner in the source's monotone class: a validity-preserving
`F ≤ Q` cannot be strictly below `Q` anywhere. Given `F(p₀, e₀) < Q(p₀, e₀)`, a two-point
independent witness makes `F(P, E)` invalid: for `e₀ ≥ 1` with `E ∈ {e₀, 0}`, and for
`e₀ < 1` with `E ∈ {1/t, e₀}` at an intermediate level `f < t < q`. -/
private theorem quotientCombiner_admissible
    (F : unitInterval → ℝ≥0∞ → unitInterval)
    (hFp : ∀ e, Monotone (fun p => F p e))
    (_hFe : ∀ p, Antitone (F p))
    (hFvalid : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
      (_hPm : Measurable P) (_hEm : Measurable E)
      (_hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
      (_hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (_hPE : IndepFun P E μ),
      IsValidPValue μ (fun ω => (F (P ω) (E ω) : ℝ)))
    (hFle : ∀ p e, F p e ≤ quotientCombiner p e) :
    ¬ ∃ p e, F p e < quotientCombiner p e := by
  rintro ⟨p₀, e₀, hlt⟩
  have hltR : ((F p₀ e₀ : unitInterval) : ℝ) < ((quotientCombiner p₀ e₀ : unitInterval) : ℝ) :=
    hlt
  have hf0 : 0 ≤ ((F p₀ e₀ : unitInterval) : ℝ) := (F p₀ e₀).property.1
  have hp00 : 0 ≤ (p₀ : ℝ) := p₀.property.1
  have hp01 : (p₀ : ℝ) ≤ 1 := p₀.property.2
  have hqpos : 0 < ((quotientCombiner p₀ e₀ : unitInterval) : ℝ) := lt_of_le_of_lt hf0 hltR
  have hp0pos : 0 < (p₀ : ℝ) := by
    by_contra hcon
    have hp0eq : (p₀ : ℝ) = 0 := le_antisymm (le_of_not_gt hcon) hp00
    have hq0 : ((quotientCombiner p₀ e₀ : unitInterval) : ℝ) = 0 := by
      have hcalc : (min (ENNReal.ofReal (p₀ : ℝ) / e₀) 1).toReal = 0 := by
        rw [hp0eq, ENNReal.ofReal_zero, ENNReal.zero_div, min_eq_left zero_le_one,
          ENNReal.toReal_zero]
      exact hcalc
    rw [hq0] at hqpos
    exact lt_irrefl _ hqpos
  have he0top : e₀ ≠ ∞ := by
    rintro rfl
    have hq0 : ((quotientCombiner p₀ ∞ : unitInterval) : ℝ) = 0 := by
      have hcalc : (min (ENNReal.ofReal (p₀ : ℝ) / ∞) 1).toReal = 0 := by
        rw [ENNReal.div_top, min_eq_left zero_le_one, ENNReal.toReal_zero]
      exact hcalc
    rw [hq0] at hqpos
    exact lt_irrefl _ hqpos
  rcases lt_or_ge e₀ 1 with he01 | he01
  · -- Case `e₀ < 1`: witness `E ∈ {1/t, e₀}` at an intermediate level `f < t < q`.
    have he0r1 : e₀.toReal < 1 := by
      have h := he01
      rw [← ENNReal.ofReal_one] at h
      exact ENNReal.toReal_lt_of_lt_ofReal h
    have he0r0 : 0 ≤ e₀.toReal := ENNReal.toReal_nonneg
    have he0eq : e₀ = ENNReal.ofReal e₀.toReal := (ENNReal.ofReal_toReal he0top).symm
    set fq : ℝ := ((F p₀ e₀ : unitInterval) : ℝ) with hfqdef
    set qq : ℝ := ((quotientCombiner p₀ e₀ : unitInterval) : ℝ) with hqqdef
    have hfq : fq < qq := hltR
    have hq1 : qq ≤ 1 := (quotientCombiner p₀ e₀).property.2
    set tq : ℝ := (fq + qq) / 2 with htqdef
    have hftq : fq < tq := by rw [htqdef]; linarith [hfq]
    have htqq : tq < qq := by rw [htqdef]; linarith [hfq]
    have htq0 : 0 < tq := lt_of_le_of_lt hf0 hftq
    have htq1 : tq < 1 := lt_of_lt_of_le htqq hq1
    have htq1' : tq ≤ 1 := le_of_lt htq1
    set D : ℝ := 1 - tq * e₀.toReal with hDdef
    have hDpos : 0 < D := by
      rw [hDdef]
      have hmul : tq * e₀.toReal < 1 := by
        have h1 : tq * e₀.toReal < tq * 1 := mul_lt_mul_of_pos_left he0r1 htq0
        rw [mul_one] at h1
        exact lt_trans h1 htq1
      linarith
    set a : ℝ := tq * (1 - e₀.toReal) / D with hadef
    have ha0 : 0 ≤ a := by
      rw [hadef]
      apply div_nonneg _ hDpos.le
      apply mul_nonneg htq0.le
      linarith [he0r1]
    have ha1 : a ≤ 1 := by
      rw [hadef, div_le_one hDpos, hDdef]
      have hexp : tq * (1 - e₀.toReal) = tq - tq * e₀.toReal := by ring
      rw [hexp]
      linarith [htq1']
    set A : ℝ≥0∞ := ENNReal.ofReal (1 / tq) with hAdef
    have hA1 : 1 ≤ A := by
      have h11t : (1 : ℝ) ≤ 1 / tq := by
        rw [le_div_iff₀ htq0, one_mul]
        exact htq1'
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (1 / tq) := ENNReal.ofReal_le_ofReal h11t
        _ = A := hAdef.symm
    have hAne : A ≠ e₀ := by
      apply ne_of_gt
      calc e₀ < 1 := he01
        _ ≤ A := hA1
    have hA0 : A ≠ 0 := by
      rw [hAdef]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (one_div_pos.mpr htq0))
    have hAtop : A ≠ ∞ := by
      rw [hAdef]
      exact ENNReal.ofReal_ne_top
    set Y : Bool → ℝ≥0∞ := fun b => if b then A else e₀ with hYdef
    have hYfalse : Y false = e₀ := by simp [hYdef]
    have hYtrue : Y true = A := by simp [hYdef]
    have hE1 : ∫⁻ ω, Y ω.2 ∂((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨a, ha0, ha1⟩)) = 1 := by
      rw [lintegral_twoPointE p₀ a hp00 hp01 ha0 ha1 Y, hYfalse, hYtrue]
      rw [hAdef, he0eq, ← ENNReal.ofReal_mul ha0,
        ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 - a)]
      rw [← ENNReal.ofReal_add (mul_nonneg ha0 (le_of_lt (one_div_pos.mpr htq0)))
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) he0r0)]
      have hreal : a * (1 / tq) + (1 - a) * e₀.toReal = 1 := by
        rw [hadef, hDdef]
        have hDne : (1 : ℝ) - tq * e₀.toReal ≠ 0 := ne_of_gt hDpos
        have htqne : tq ≠ 0 := ne_of_gt htq0
        field_simp
        ring
      rw [hreal, ENNReal.ofReal_one]
    have hPm : Measurable (fun ω : Bool × Bool => twoPointP p₀ hp00 hp01 ω.1) :=
      measurable_of_countable _
    have hEm : Measurable (fun ω : Bool × Bool => Y ω.2) := measurable_of_countable _
    have hP : IsValidPValue ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨a, ha0, ha1⟩))
        (fun ω : Bool × Bool => ((twoPointP p₀ hp00 hp01 ω.1 : unitInterval) : ℝ)) :=
      isValidPValue_twoPointP p₀ hp00 hp01 (bernoulliMeasure true false ⟨a, ha0, ha1⟩)
    have hE : (∫⁻ ω, Y ω.2 ∂((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨a, ha0, ha1⟩))) ≤ 1 := le_of_eq hE1
    have hPE : IndepFun (fun ω : Bool × Bool => twoPointP p₀ hp00 hp01 ω.1)
        (fun ω : Bool × Bool => Y ω.2) ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨a, ha0, ha1⟩)) :=
      indepFun_prod (measurable_of_countable _) (measurable_of_countable _)
    have hsub1 : Set.univ ×ˢ {b : Bool | Y b = A} ⊆
        {ω : Bool × Bool | ((F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) : unitInterval) : ℝ) ≤ tq} := by
      intro ω hω
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, true_and] at hω ⊢
      have hQle : ((quotientCombiner (twoPointP p₀ hp00 hp01 ω.1) A : unitInterval) : ℝ) ≤ tq := by
        have hdiv : ENNReal.ofReal (((twoPointP p₀ hp00 hp01 ω.1 : unitInterval)) : ℝ) / A ≤
            ENNReal.ofReal tq := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl hA0) (Or.inl hAtop)]
          have hmul : ENNReal.ofReal tq * A = 1 := by
            rw [hAdef, ← ENNReal.ofReal_mul htq0.le, mul_one_div_cancel (ne_of_gt htq0),
              ENNReal.ofReal_one]
          rw [hmul]
          calc ENNReal.ofReal (((twoPointP p₀ hp00 hp01 ω.1 : unitInterval)) : ℝ) ≤
                ENNReal.ofReal 1 :=
              ENNReal.ofReal_le_ofReal (twoPointP p₀ hp00 hp01 ω.1).property.2
            _ = 1 := ENNReal.ofReal_one
        have hmin : min (ENNReal.ofReal (((twoPointP p₀ hp00 hp01 ω.1 : unitInterval)) : ℝ) / A) 1 ≤
            ENNReal.ofReal tq := (min_le_left _ _).trans hdiv
        exact ENNReal.toReal_le_of_le_ofReal htq0.le hmin
      have hFle' : F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) ≤
          quotientCombiner (twoPointP p₀ hp00 hp01 ω.1) A := by
        rw [← hω]
        exact hFle _ _
      rw [hω] at hFle' ⊢
      have hFleR : ((F (twoPointP p₀ hp00 hp01 ω.1) A : unitInterval) : ℝ) ≤
          ((quotientCombiner (twoPointP p₀ hp00 hp01 ω.1) A : unitInterval) : ℝ) := hFle'
      exact le_trans hFleR hQle
    have hsub2 : {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀} ⊆
          {ω : Bool × Bool |
            ((F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) : unitInterval) : ℝ) ≤ tq} := by
      intro ω hω
      simp only [Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨hPω, hEω⟩ := hω
      have hmono : F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) ≤ F p₀ (Y ω.2) := by
        apply hFp
        exact hPω
      rw [hEω] at hmono ⊢
      have hfle : ((F (twoPointP p₀ hp00 hp01 ω.1) e₀ : unitInterval) : ℝ) ≤ fq := hmono
      exact (lt_of_le_of_lt hfle hftq).le
    have hdisj : Disjoint (Set.univ ×ˢ {b : Bool | Y b = A})
        ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, true_and] at h1 h2
      obtain ⟨-, h2'⟩ := h2
      apply hAne
      rw [← h1, h2']
    have hEsetA : {b : Bool | Y b = A} = {true} := by
      ext b
      cases b
      · simpa [hYfalse] using hAne.symm
      · simp [hYtrue]
    have hEsete0 : {b : Bool | Y b = e₀} = {false} := by
      ext b
      cases b
      · simp [hYfalse]
      · simpa [hYtrue] using hAne
    have hmuS1 : ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨a, ha0, ha1⟩))
          (Set.univ ×ˢ {b : Bool | Y b = A}) =
        ENNReal.ofReal a := by
      rw [Measure.prod_prod, measure_univ, one_mul, hEsetA,
        bernoulli_singleton_true a ha0 ha1]
    have hmuS2 : ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨a, ha0, ha1⟩))
        ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀}) = ENNReal.ofReal p₀ * ENNReal.ofReal (1 - a) := by
      rw [Measure.prod_prod, bernoulli_twoPointP_level, hEsete0,
        bernoulli_singleton_false a ha0 ha1]
    have hPmeas : MeasurableSet
        {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} :=
      measurableSet_le
        (unitInterval.measurableEmbedding_coe.measurable.comp (measurable_of_countable _))
        measurable_const
    have hEmeasA : MeasurableSet {b : Bool | Y b = A} := by
      rw [show {b : Bool | Y b = A} = Y ⁻¹' {A} from rfl]
      exact MeasurableSet.preimage (measurableSet_singleton A) (measurable_of_countable _)
    have hEmease0 : MeasurableSet {b : Bool | Y b = e₀} := by
      rw [show {b : Bool | Y b = e₀} = Y ⁻¹' {e₀} from rfl]
      exact MeasurableSet.preimage (measurableSet_singleton e₀) (measurable_of_countable _)
    have hmeas1 : MeasurableSet ((Set.univ : Set Bool) ×ˢ {b : Bool | Y b = A}) :=
      MeasurableSet.prod MeasurableSet.univ hEmeasA
    have hmeas2 : MeasurableSet
        ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀}) :=
      MeasurableSet.prod hPmeas hEmease0
    have hmuS : ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨a, ha0, ha1⟩))
        ((Set.univ ×ˢ {b : Bool | Y b = A}) ∪
          ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
            {b : Bool | Y b = e₀})) =
        ENNReal.ofReal (a + p₀ * (1 - a)) := by
      rw [measure_union hdisj hmeas2, hmuS1, hmuS2, ← ENNReal.ofReal_mul hp00,
        ← ENNReal.ofReal_add ha0 (mul_nonneg hp00 (by linarith : (0 : ℝ) ≤ 1 - a))]
    have hpt : tq * e₀.toReal < p₀ := by
      by_cases he0r0' : e₀.toReal = 0
      · rw [he0r0', mul_zero]
        exact hp0pos
      · have hqle : qq ≤ (p₀ : ℝ) / e₀.toReal := by
          have he0ne0 : e₀ ≠ 0 := by
            intro h
            apply he0r0'
            rw [h]
            exact ENNReal.toReal_zero
          have hdivne : ENNReal.ofReal (p₀ : ℝ) / e₀ ≠ ∞ :=
            ENNReal.div_ne_top ENNReal.ofReal_ne_top he0ne0
          have hmono : (min (ENNReal.ofReal (p₀ : ℝ) / e₀) 1).toReal ≤
              (ENNReal.ofReal (p₀ : ℝ) / e₀).toReal :=
            ENNReal.toReal_mono hdivne (min_le_left _ _)
          rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hp00] at hmono
          exact hmono
        have hlt : tq < (p₀ : ℝ) / e₀.toReal := lt_of_lt_of_le htqq hqle
        have hpos : 0 < e₀.toReal := lt_of_le_of_ne he0r0 (Ne.symm he0r0')
        rw [lt_div_iff₀ hpos] at hlt
        exact hlt
    have hgt : tq < a + p₀ * (1 - a) := by
      have hnum : 0 < (1 - tq) * (p₀ - tq * e₀.toReal) :=
        mul_pos (by linarith [htq1]) (by linarith [hpt])
      have heq : a + p₀ * (1 - a) - tq = (1 - tq) * (p₀ - tq * e₀.toReal) / D := by
        rw [hadef, hDdef]
        have hDne : (1 : ℝ) - tq * e₀.toReal ≠ 0 := ne_of_gt hDpos
        field_simp
        ring
      have hpos : 0 < a + p₀ * (1 - a) - tq := by
        rw [heq]
        exact div_pos hnum hDpos
      linarith
    have hAsub : (Set.univ ×ˢ {b : Bool | Y b = A}) ∪
          ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
            {b : Bool | Y b = e₀}) ⊆
          {ω : Bool × Bool | ((F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) : unitInterval) : ℝ) ≤ tq} :=
      Set.union_subset hsub1 hsub2
    have hAmeas : MeasurableSet ((Set.univ ×ˢ {b : Bool | Y b = A}) ∪
          ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
            {b : Bool | Y b = e₀})) :=
      hmeas1.union hmeas2
    have hAmu : ENNReal.ofReal tq < ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨a, ha0, ha1⟩))
        ((Set.univ ×ˢ {b : Bool | Y b = A}) ∪
          ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
            {b : Bool | Y b = e₀})) := by
      rw [hmuS]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le htq0 hgt.le)).mpr hgt
    exact admissibility_of_base_witness F hFvalid
      ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨a, ha0, ha1⟩))
      (fun ω => twoPointP p₀ hp00 hp01 ω.1) (fun ω => Y ω.2)
      hPm hEm hP hE hPE tq htq0.le htq1' _ hAmeas hAsub hAmu
  · -- Case `1 ≤ e₀`: witness `P` two-point at `p₀` and `E = e₀` with probability `1 / e₀.toReal`.
    have he0r1 : 1 ≤ e₀.toReal := by
      have h := ENNReal.toReal_mono he0top he01
      simpa using h
    have he0rpos : 0 < e₀.toReal := lt_of_lt_of_le zero_lt_one he0r1
    have he0eq : e₀ = ENNReal.ofReal e₀.toReal := (ENNReal.ofReal_toReal he0top).symm
    have hdiv1 : ENNReal.ofReal (p₀ : ℝ) / e₀ ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one he01)))
        (Or.inl he0top)]
      rw [one_mul]
      calc ENNReal.ofReal (p₀ : ℝ) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hp01
        _ = 1 := ENNReal.ofReal_one
        _ ≤ e₀ := he01
    have hqA : ((quotientCombiner p₀ e₀ : unitInterval) : ℝ) = (p₀ : ℝ) / e₀.toReal := by
      have hcalc : (min (ENNReal.ofReal (p₀ : ℝ) / e₀) 1).toReal = (p₀ : ℝ) / e₀.toReal := by
        rw [min_eq_left hdiv1, ENNReal.toReal_div, ENNReal.toReal_ofReal hp00]
      exact hcalc
    have hfqA : ((F p₀ e₀ : unitInterval) : ℝ) < (p₀ : ℝ) / e₀.toReal := by
      rw [← hqA]
      exact hltR
    set qE : ℝ := 1 / e₀.toReal with hqEdef
    have hqE0 : 0 < qE := by rw [hqEdef]; exact one_div_pos.mpr he0rpos
    have hqE1 : qE ≤ 1 := by rw [hqEdef, div_le_one he0rpos]; exact he0r1
    set Y : Bool → ℝ≥0∞ := fun b => if b then e₀ else 0 with hYdef
    have hYfalse : Y false = 0 := by simp [hYdef]
    have hYtrue : Y true = e₀ := by simp [hYdef]
    have he0ne0 : e₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he01)
    have hPm : Measurable (fun ω : Bool × Bool => twoPointP p₀ hp00 hp01 ω.1) :=
      measurable_of_countable _
    have hEm : Measurable (fun ω : Bool × Bool => Y ω.2) := measurable_of_countable _
    have hP : IsValidPValue ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩))
        (fun ω : Bool × Bool => ((twoPointP p₀ hp00 hp01 ω.1 : unitInterval) : ℝ)) :=
      isValidPValue_twoPointP p₀ hp00 hp01 (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩)
    have hE : (∫⁻ ω, Y ω.2 ∂((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩))) ≤ 1 := by
      rw [lintegral_twoPointE p₀ qE hp00 hp01 hqE0.le hqE1 Y, hYfalse, hYtrue]
      have hnpos : (0 : ℝ) ≤ 1 / e₀.toReal := le_of_lt (one_div_pos.mpr he0rpos)
      rw [mul_zero, add_zero, he0eq, hqEdef, ← ENNReal.ofReal_mul hnpos]
      rw [one_div_mul_cancel (ne_of_gt he0rpos), ENNReal.ofReal_one]
    have hPE : IndepFun (fun ω : Bool × Bool => twoPointP p₀ hp00 hp01 ω.1)
        (fun ω : Bool × Bool => Y ω.2) ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩)) :=
      indepFun_prod (measurable_of_countable _) (measurable_of_countable _)
    have hsub : {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀} ⊆
          {ω : Bool × Bool | ((F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) : unitInterval) : ℝ) ≤
            ((F p₀ e₀ : unitInterval) : ℝ)} := by
      intro ω hω
      simp only [Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨hPω, hEω⟩ := hω
      have hmono : F (twoPointP p₀ hp00 hp01 ω.1) (Y ω.2) ≤ F p₀ (Y ω.2) := by
        apply hFp
        exact hPω
      rw [hEω] at hmono ⊢
      exact hmono
    have hEset : {b : Bool | Y b = e₀} = {true} := by
      ext b
      cases b
      · simpa [hYfalse] using he0ne0.symm
      · simp [hYtrue]
    have hmuA : ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩))
          ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
            {b : Bool | Y b = e₀}) = ENNReal.ofReal ((p₀ : ℝ) / e₀.toReal) := by
      rw [Measure.prod_prod, bernoulli_twoPointP_level, hEset,
        bernoulli_singleton_true qE hqE0.le hqE1]
      rw [hqEdef, ← ENNReal.ofReal_mul hp00]
      congr 1
      exact mul_one_div _ _
    have hlt' : ENNReal.ofReal ((F p₀ e₀ : unitInterval) : ℝ) <
        ENNReal.ofReal ((p₀ : ℝ) / e₀.toReal) :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos hp0pos he0rpos)).mpr hfqA
    have hPmeas : MeasurableSet
        {b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} :=
      measurableSet_le
        (unitInterval.measurableEmbedding_coe.measurable.comp (measurable_of_countable _))
        measurable_const
    have hEmeas : MeasurableSet {b : Bool | Y b = e₀} := by
      rw [show {b : Bool | Y b = e₀} = Y ⁻¹' {e₀} from rfl]
      exact MeasurableSet.preimage (measurableSet_singleton e₀) (measurable_of_countable _)
    have hAmeas : MeasurableSet
        ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀}) :=
      MeasurableSet.prod hPmeas hEmeas
    have hAmu : ENNReal.ofReal ((F p₀ e₀ : unitInterval) : ℝ) <
        ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
          (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩))
        ({b : Bool | (((twoPointP p₀ hp00 hp01 b : unitInterval)) : ℝ) ≤ (p₀ : ℝ)} ×ˢ
          {b : Bool | Y b = e₀}) := by
      rw [hmuA]
      exact hlt'
    exact admissibility_of_base_witness F hFvalid
      ((bernoulliMeasure true false ⟨p₀, hp00, hp01⟩).prod
        (bernoulliMeasure true false ⟨qE, hqE0.le, hqE1⟩))
      (fun ω => twoPointP p₀ hp00 hp01 ω.1) (fun ω => Y ω.2)
      hPm hEm hP hE hPE _ hf0 (F p₀ e₀).property.2 _ hAmeas hsub hAmu

set_option linter.unusedVariables false in
/-- The quotient combiner sends an independent valid p-value and e-value to a valid p-value
and is admissible among functions nondecreasing in the p-value and nonincreasing in the e-value
that preserve validity for every independent eligible pair. Random variables are measurable;
`unitInterval` supplies the p-value range, and the lower Lebesgue integral of the extended
nonnegative e-value is at most one. Zero and infinity remain in the domains.

Source: N. Ignatiadis, R. Wang and A. Ramdas, "E-values as unnormalized weights in multiple
testing", Biometrika (2023), https://doi.org/10.1093/biomet/asad057, manuscript Section 3.1,
Theorem 3.1 and Remark 3.2; supplement Section S1.1(ii). -/
public theorem quotientCombiner_valid_and_admissible :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
      (hPm : Measurable P) (hEm : Measurable E)
      (hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
      (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ),
      IsValidPValue μ (fun ω => (quotientCombiner (P ω) (E ω) : ℝ))) ∧
    (∀ (F : unitInterval → ℝ≥0∞ → unitInterval)
      (hFp : ∀ e, Monotone (fun p => F p e))
      (hFe : ∀ p, Antitone (F p))
      (hFvalid : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (P : Ω → unitInterval) (E : Ω → ℝ≥0∞)
        (hPm : Measurable P) (hEm : Measurable E)
        (hP : IsValidPValue μ (fun ω => (P ω : ℝ)))
        (hE : (∫⁻ ω, E ω ∂μ) ≤ 1) (hPE : IndepFun P E μ),
        IsValidPValue μ (fun ω => (F (P ω) (E ω) : ℝ)))
      (hFle : ∀ p e, F p e ≤ quotientCombiner p e),
      ¬ ∃ p e, F p e < quotientCombiner p e)
    := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ _ P E hPm hEm hP hE hPE
    exact quotientCombiner_valid Ω μ P E hPm hEm hP hE hPE
  · intro F hFp hFe hFvalid hFle
    exact quotientCombiner_admissible F hFp hFe hFvalid hFle

end WantedExt.Biology.QuotientCombinerWanted
