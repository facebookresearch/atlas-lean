/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.Uniform

/-!
# Kelly bet-hedging as the unique competitive equilibrium

WORK IN PROGRESS
-/

@[expose] public section

namespace Domains.Biology.Ecology.KellyBetHedging

open MeasureTheory ProbabilityTheory Filter Topology Matrix Convexity
open scoped ENNReal

/-! ### The model -/

section Model

open Finset

variable {k : ℕ}

/-- **Lineage size in the Kelly bet-hedging model.** -/
noncomputable def lineageSize (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ) (x : ℕ → Fin k)
    (n : ℕ) : ℝ :=
  ∏ t ∈ range n, (o *ᵥ f) (x t)

/-- **Growth rate in the Kelly bet-hedging model.** -/
noncomputable def growthRate (o : Matrix (Fin k) (Fin k) ℝ) (p f : Fin k → ℝ) : ℝ :=
  ∏ i, (o *ᵥ f) i ^ p i

/-- The lineage size is `∏ i, ō_i(f) ^ H_i`, where `H_i` counts the generations with
environment `i`. -/
theorem lineageSize_eq_prod_pow (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ) (x : ℕ → Fin k)
    (n : ℕ) : lineageSize o f x n = ∏ i, (o *ᵥ f) i ^ #{t ∈ range n | x t = i} := by
  unfold lineageSize
  rw [← Finset.prod_fiberwise (range n) x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2], Finset.prod_const]

private lemma mulVec_nonneg {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) (i : Fin k) : 0 ≤ (o *ᵥ f) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (ho i j) (hf j)

theorem growthRate_nonneg {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {p f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) : 0 ≤ growthRate o p f :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mulVec_nonneg ho hf i) _

end Model

/-! ### The growth rate as an almost sure limit -/

section GrowthRate

open Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Environment frequencies converge almost surely to the environment probabilities. -/
private lemma tendsto_freq_ae {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {p : Fin k → ℝ} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p i)
    (i : Fin k) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (#{t ∈ range n | X t ω = i} : ℝ) / n) atTop (𝓝 (p i)) := by
  set g : Fin k → ℝ := fun e => if e = i then 1 else 0 with hg_def
  have hg : Measurable g := measurable_of_finite g
  have hident : ∀ t, IdentDistrib (X t) (X 0) P P := by
    intro t
    refine ⟨(hX t).aemeasurable, (hX 0).aemeasurable, ?_⟩
    rw [Measure.ext_iff_singleton]
    intro e
    rw [Measure.map_apply (hX t) (measurableSet_singleton e),
      Measure.map_apply (hX 0) (measurableSet_singleton e)]
    have h1 := hlaw t e
    rw [← hlaw 0 e] at h1
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp h1
  have hlim := strong_law_ae_real (fun t => g ∘ X t)
    (Integrable.of_bound ((hg.comp (hX 0)).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω => by
        simp only [Function.comp_apply, hg_def]; split_ifs <;> simp))
    (fun s t hst => (hind.indepFun hst).comp hg hg)
    (fun t => (hident t).comp hg)
  have hmean : ∫ ω, (g ∘ X 0) ω ∂P = p i := by
    have : (g ∘ X 0) = (X 0 ⁻¹' {i}).indicator 1 := by
      ext ω
      by_cases h : X 0 ω = i <;> simp [hg_def, h]
    rw [this, integral_indicator_one ((hX 0) (measurableSet_singleton i)), ← hlaw 0 i]
    rfl
  filter_upwards [hlim] with ω hω
  rw [hmean] at hω
  refine hω.congr fun n => ?_
  congr 1
  simp only [Function.comp_apply, hg_def]
  rw [Finset.sum_boole]

private lemma ae_forall_ne_of_prob_zero {X : ℕ → Ω → Fin k} {i : Fin k}
    (h0 : ∀ t, P.real {ω | X t ω = i} = 0) : ∀ᵐ ω ∂P, ∀ t, X t ω ≠ i := by
  rw [ae_all_iff]
  intro t
  have h : P {ω | X t ω = i} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (h0 t)
  rw [ae_iff]
  simpa using h

/-- For i.i.d. environments, `W_n(f) ^ (1 / n)` converges almost surely to the growth rate
`G(f) = ∏ i, ō_i(f) ^ p_i`. -/
theorem tendsto_lineageSize_rpow_ae {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X P) {p : Fin k → ℝ} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p i) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => lineageSize o f (X · ω) n ^ (1 / (n : ℝ))) atTop
      (𝓝 (growthRate o p f)) := by
  have hfreq : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n : ℕ => (#{t ∈ range n | X t ω = i} : ℝ) / n)
      atTop (𝓝 (p i)) := ae_all_iff.mpr (tendsto_freq_ae hX hind hlaw)
  have hzero : ∀ᵐ ω ∂P, ∀ i, p i = 0 → ∀ t, X t ω ≠ i := by
    rw [ae_all_iff]
    intro i
    by_cases hpi : p i = 0
    · filter_upwards [ae_forall_ne_of_prob_zero (fun t => (hlaw t i).trans hpi)] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hpi
  filter_upwards [hfreq, hzero] with ω hω hω0
  have key : ∀ n : ℕ, lineageSize o f (X · ω) n ^ (1 / (n : ℝ)) =
      ∏ i, (o *ᵥ f) i ^ ((#{t ∈ range n | X t ω = i} : ℝ) / n) := by
    intro n
    rw [lineageSize_eq_prod_pow, ← Real.finsetProd_rpow _ _
      (fun i _ => pow_nonneg (mulVec_nonneg ho hf i) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mulVec_nonneg ho hf i), mul_one_div]
  simp_rw [key]
  unfold growthRate
  refine tendsto_finsetProd _ fun i _ => ?_
  by_cases h : (o *ᵥ f) i ≠ 0 ∨ p i ≠ 0
  · rcases h with h | h
    · exact (Real.continuousAt_const_rpow h).tendsto.comp (hω i)
    · exact (Real.continuousAt_const_rpow' h).tendsto.comp (hω i)
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    have hc : ∀ n : ℕ, #{t ∈ range n | X t ω = i} = 0 := by
      intro n
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      exact hω0 i h2 t
    simp only [hc, h1, h2, Nat.cast_zero, zero_div, Real.rpow_zero]
    exact tendsto_const_nhds

end GrowthRate

/-! ### Kelly strategies -/

section Kelly

open Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem continuous_growthRate (o : Matrix (Fin k) (Fin k) ℝ) {p : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) : Continuous (growthRate o p) := by
  unfold growthRate
  refine continuous_finsetProd _ fun i _ => ?_
  refine (Real.continuous_rpow_const (hp i)).comp ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- A Kelly strategy, a maximizer of the growth rate over the simplex, exists. -/
theorem exists_forall_growthRate_le (o : Matrix (Fin k) (Fin k) ℝ) (p : StdSimplex ℝ (Fin k)) :
    ∃ f : StdSimplex ℝ (Fin k), ∀ g : StdSimplex ℝ (Fin k),
      growthRate o p.weights g.weights ≤ growthRate o p.weights f.weights := by
  have hc : Continuous fun g : StdSimplex ℝ (Fin k) => growthRate o p.weights g.weights :=
    (continuous_growthRate o (fun i => p.weights_nonneg i)).comp
      (continuous_pi fun j => StdSimplex.continuous_weights_apply ℝ j)
  have : Nonempty (StdSimplex ℝ (Fin k)) := ⟨p⟩
  obtain ⟨f, -, hf⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  exact ⟨f, fun g => hf (Set.mem_univ g)⟩

private lemma integral_comp_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Y : Ω → α} (hY : Measurable Y) (h : α → ℝ) :
    ∫ ω, h (Y ω) ∂P = ∑ a, P.real {ω | Y ω = a} * h a := by
  rw [← integral_map hY.aemeasurable (measurable_of_finite h).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, map_measureReal_apply hY (measurableSet_singleton a)]
  rfl

theorem log_growthRate {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    {p f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) (hG : 0 < growthRate o p f) :
    Real.log (growthRate o p f) = ∑ i, p i * Real.log ((o *ᵥ f) i) := by
  have hne : ∀ i ∈ (univ : Finset (Fin k)), (o *ᵥ f) i ^ p i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hG.ne'
  unfold growthRate
  rw [Real.log_prod hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hc : (o *ᵥ f) i = 0
  · have h := hne i (mem_univ i)
    rw [hc] at h ⊢
    have hp : p i = 0 := by
      by_contra hp
      exact h (Real.zero_rpow hp)
    simp [hp]
  · exact Real.log_rpow (lt_of_le_of_ne (mulVec_nonneg ho hf i) (Ne.symm hc)) _

/-- Proportional betting `f = p` has a positive growth rate. -/
theorem growthRate_self_pos {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (hdiag : ∀ i, 0 < o i i) {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 < growthRate o p p := by
  unfold growthRate
  refine Finset.prod_pos fun i _ => ?_
  rcases (hp i).lt_or_eq with h | h
  · have hle : o i i * p i ≤ (o *ᵥ p) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (f := fun j => o i j * p j)
        (fun j _ => mul_nonneg (ho i j) (hp j)) (mem_univ i)
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (mul_pos (hdiag i) h) hle) _
  · rw [← h, Real.rpow_zero]
    exact one_pos

theorem integral_log_lineageSize_one {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    {p : Fin k → ℝ} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p i)
    (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ) :
    ∫ ω, Real.log (lineageSize o f (X · ω) 1) ∂P = ∑ i, p i * Real.log ((o *ᵥ f) i) := by
  simp only [lineageSize, range_one, Finset.prod_singleton]
  rw [integral_comp_eq_sum (hX 0) (fun i => Real.log ((o *ᵥ f) i))]
  simp only [hlaw]

/-- A strategy maximizes the growth rate exactly when its growth rate is positive and it
maximizes the expected logarithm `E[log W₁]` among the strategies of positive growth rate. -/
theorem forall_growthRate_le_iff {o : Matrix (Fin k) (Fin k) ℝ} (ho : ∀ i j, 0 ≤ o i j)
    (hdiag : ∀ i, 0 < o i i) {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    {p : StdSimplex ℝ (Fin k)} (hlaw : ∀ t i, P.real {ω | X t ω = i} = p.weights i)
    (f : StdSimplex ℝ (Fin k)) :
    (∀ g : StdSimplex ℝ (Fin k),
        growthRate o p.weights g.weights ≤ growthRate o p.weights f.weights) ↔
      0 < growthRate o p.weights f.weights ∧ ∀ g : StdSimplex ℝ (Fin k),
        0 < growthRate o p.weights g.weights →
        ∫ ω, Real.log (lineageSize o g.weights (X · ω) 1) ∂P ≤
          ∫ ω, Real.log (lineageSize o f.weights (X · ω) 1) ∂P := by
  simp only [integral_log_lineageSize_one hX hlaw]
  constructor
  · intro hmax
    have hpos : 0 < growthRate o p.weights f.weights :=
      lt_of_lt_of_le (growthRate_self_pos ho hdiag (fun i => p.weights_nonneg i)) (hmax p)
    refine ⟨hpos, fun g hg => ?_⟩
    rw [← log_growthRate ho (fun j => g.weights_nonneg j) hg,
      ← log_growthRate ho (fun j => f.weights_nonneg j) hpos]
    exact Real.log_le_log hg (hmax g)
  · rintro ⟨hpos, hlog⟩ g
    rcases (growthRate_nonneg ho (fun j => g.weights_nonneg j) (p := p.weights)).lt_or_eq
      with hg | hg
    · have h := hlog g hg
      rw [← log_growthRate ho (fun j => g.weights_nonneg j) hg,
        ← log_growthRate ho (fun j => f.weights_nonneg j) hpos] at h
      exact (Real.log_le_log_iff hg hpos).mp h
    · rw [← hg]
      exact hpos.le

end Kelly

/-! ### Two environments -/

section TwoEnvironments

open Finset

-- The linear expression `ℓ(p) = (1 - p) o₁₂ / (o₁₂ - o₁₁) + p o₂₂ / (o₂₂ - o₂₁)` of the Kelly
-- fraction, with the environments and phenotypes indexed by `0` and `1`.
noncomputable def kellyLinear (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) : ℝ :=
  (1 - p) * o 0 1 / (o 0 1 - o 0 0) + p * o 1 1 / (o 1 1 - o 1 0)

/-- **Kelly fraction of the two-environment bet-hedging model.** -/
noncomputable def kellyFraction (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) : ℝ :=
  max 0 (min 1 (kellyLinear o p))


/-- `ℓ(p)` in the coordinates `u = o₁₂`, `v = o₂₁`, `a = o₁₁ - o₁₂`, `b = o₂₂ - o₂₁`. -/
private noncomputable def lin (u v a b p : ℝ) : ℝ := p * (v + b) / b - (1 - p) * u / a

private noncomputable def clampK (u v a b p : ℝ) : ℝ := max 0 (min 1 (lin u v a b p))

variable {u v a b p f : ℝ}

private lemma clampK_mem (u v a b p : ℝ) : clampK u v a b p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampK_of_nonpos (h : lin u v a b p ≤ 0) : clampK u v a b p = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private lemma clampK_of_one_le (h : 1 ≤ lin u v a b p) : clampK u v a b p = 1 := by
  unfold clampK; rw [min_eq_left h]; exact max_eq_right zero_le_one

private lemma clampK_of_mem (h0 : 0 ≤ lin u v a b p) (h1 : lin u v a b p ≤ 1) :
    clampK u v a b p = lin u v a b p := by
  unfold clampK; rw [min_eq_right h1]; exact max_eq_right h0

private lemma lin_zero (ha : 0 < a) (hu : 0 ≤ u) : lin u v a b 0 ≤ 0 := by
  unfold lin; simp only [zero_mul, zero_div, sub_zero, one_mul, zero_sub, neg_nonpos]
  exact div_nonneg hu ha.le

private lemma lin_one (hb : 0 < b) (hv : 0 ≤ v) : 1 ≤ lin u v a b 1 := by
  unfold lin; simp only [one_mul, sub_self, zero_mul, zero_div, sub_zero]
  rw [le_div_iff₀ hb]; linarith

/-- The value of the first mean fitness at an interior Kelly fraction. -/
private lemma fit0_lin (ha : 0 < a) (hb : 0 < b) :
    u + a * lin u v a b p = p * (a * (v + b) + b * u) / b := by
  unfold lin; field_simp; ring

private lemma fit1_lin (ha : 0 < a) (hb : 0 < b) :
    v + b - b * lin u v a b p = (1 - p) * (a * (v + b) + b * u) / a := by
  unfold lin; field_simp; ring

/-- Kuhn–Tucker inequality for the clamped Kelly fraction. -/
private lemma ratio_le (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    p * (u + a * f) / (u + a * clampK u v a b p) +
      (1 - p) * (v + b - b * f) / (v + b - b * clampK u v a b p) ≤ 1 := by
  set ℓ := lin u v a b p with hℓ
  have hvb : 0 < v + b := by linarith
  rcases le_or_gt ℓ 0 with hl | hl
  · rw [clampK_of_nonpos hl, mul_zero, add_zero, mul_zero, sub_zero]
    rcases hu.lt_or_eq with hu' | hu'
    · -- `p a (v + b) ≤ (1 - p) b u`
      have key : p * a * (v + b) ≤ (1 - p) * b * u := by
        have h := hl
        rw [hℓ, lin, sub_nonpos, div_le_div_iff₀ hb ha] at h
        nlinarith
      rw [div_add_div _ _ hu'.ne' hvb.ne', div_le_one (mul_pos hu' hvb)]
      nlinarith [mul_nonneg hf0 (sub_nonneg.mpr key)]
    · subst hu'
      have hp : p = 0 := by
        have h := hl
        rw [hℓ, lin] at h
        simp only [mul_zero, zero_div, sub_zero] at h
        have : 0 ≤ p * (v + b) / b := div_nonneg (mul_nonneg hp0 hvb.le) hb.le
        have h' : p * (v + b) / b = 0 := le_antisymm h this
        rcases (div_eq_zero_iff.mp h') with h'' | h''
        · rcases mul_eq_zero.mp h'' with h3 | h3
          · exact h3
          · linarith
        · linarith
      subst hp
      simp only [zero_mul, zero_div, sub_zero, one_mul, zero_add]
      exact div_le_one_of_le₀ (by nlinarith) hvb.le
  rcases le_or_gt 1 ℓ with hl1 | hl1
  · rw [clampK_of_one_le hl1, mul_one, mul_one]
    have hvb' : v + b - b = v := by ring
    rw [hvb']
    rcases hv.lt_or_eq with hv' | hv'
    · have key : (1 - p) * b * (u + a) ≤ p * a * v := by
        have h := hl1
        rw [hℓ, lin, le_sub_iff_add_le, le_div_iff₀ hb] at h
        have hw : (1 - p) * u / a * a = (1 - p) * u := div_mul_cancel₀ _ ha.ne'
        nlinarith [mul_le_mul_of_nonneg_left h ha.le]
      have hua : 0 < u + a := by linarith
      rw [div_add_div _ _ hua.ne' hv'.ne', div_le_one (mul_pos hua hv')]
      nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr key)]
    · subst hv'
      have hp : p = 1 := by
        have h := hl1
        rw [hℓ, lin] at h
        simp only [zero_add] at h
        rw [mul_div_assoc, div_self hb.ne', mul_one] at h
        have : 0 ≤ (1 - p) * u / a := div_nonneg (mul_nonneg (by linarith) hu) ha.le
        linarith
      subst hp
      simp only [one_mul, sub_self, zero_mul, zero_div, add_zero]
      exact div_le_one_of_le₀ (by nlinarith) (by linarith)
  · -- interior: `0 < p < 1` and the ratio is `1`
    have hp0' : 0 < p := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd (lin_zero ha hu) (not_le.mpr hl)
    have hp1' : p < 1 := by
      rcases hp1.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd (lin_one (u := u) (a := a) hb hv) (not_le.mpr hl1)
    rw [clampK_of_mem hl.le hl1.le, fit0_lin ha hb, fit1_lin ha hb]
    have hΔ : 0 < a * (v + b) + b * u := by positivity
    apply le_of_eq
    field_simp
    ring


private lemma fit0_pos (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    0 < u + a * clampK u v a b p := by
  rcases hu.lt_or_eq with hu' | hu'
  · have := (clampK_mem u v a b p).1
    positivity
  · subst hu'
    have hl : 0 < lin 0 v a b p := by
      unfold lin
      simp only [mul_zero, zero_div, sub_zero]
      have : 0 < v + b := by linarith
      positivity
    have : 0 < clampK 0 v a b p := by
      unfold clampK
      exact lt_max_of_lt_right (lt_min one_pos hl)
    simp only [zero_add]
    positivity

private lemma fit1_pos (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp : p < 1) :
    0 < v + b - b * clampK u v a b p := by
  have hF := clampK_mem u v a b p
  rcases hv.lt_or_eq with hv' | hv'
  · nlinarith [hF.2]
  · subst hv'
    have hl : lin u 0 a b p < 1 := by
      unfold lin
      rw [zero_add, mul_div_assoc, div_self hb.ne', mul_one]
      have : 0 ≤ (1 - p) * u / a := div_nonneg (mul_nonneg (by linarith) hu) ha.le
      linarith
    have : clampK u 0 a b p < 1 := by
      unfold clampK
      exact max_lt one_pos ((min_le_right _ _).trans_lt hl)
    nlinarith

/-- The Kuhn–Tucker inequality is an equality for every `f` exactly in the bet-hedging region. -/
private lemma ratio_eq_one_iff (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∀ f ∈ Set.Icc (0 : ℝ) 1, p * (u + a * f) / (u + a * clampK u v a b p) +
        (1 - p) * (v + b - b * f) / (v + b - b * clampK u v a b p) = 1) ↔
      0 < p ∧ p < 1 ∧ 0 ≤ lin u v a b p ∧ lin u v a b p ≤ 1 := by
  have hvb : 0 < v + b := by linarith
  constructor
  · intro H
    have hp0' : 0 < p := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · subst h
        have h1 := H 1 ⟨zero_le_one, le_rfl⟩
        rw [clampK_of_nonpos (lin_zero ha hu)] at h1
        simp only [zero_mul, zero_div, sub_zero, one_mul, zero_add, mul_zero, mul_one] at h1
        rw [div_eq_one_iff_eq hvb.ne'] at h1
        linarith
    have hp1' : p < 1 := by
      rcases hp1.lt_or_eq with h | h
      · exact h
      · subst h
        have h0 := H 0 ⟨le_rfl, zero_le_one⟩
        rw [clampK_of_one_le (lin_one (u := u) (a := a) hb hv)] at h0
        simp only [mul_zero, add_zero, one_mul, sub_self, zero_mul, zero_div, mul_one,
          sub_zero] at h0
        rw [div_eq_one_iff_eq (by linarith)] at h0
        linarith
    refine ⟨hp0', hp1', ?_, ?_⟩
    · by_contra hl
      push Not at hl
      have hu' : 0 < u := by
        rcases hu.lt_or_eq with h | h
        · exact h
        · subst h
          have : 0 ≤ lin 0 v a b p := by
            unfold lin
            simp only [mul_zero, zero_div, sub_zero]
            positivity
          linarith
      have key : p * a * (v + b) < (1 - p) * b * u := by
        have h := hl
        rw [lin, sub_neg, div_lt_div_iff₀ hb ha] at h
        nlinarith
      have h1 := H 1 ⟨zero_le_one, le_rfl⟩
      rw [clampK_of_nonpos hl.le, mul_zero, add_zero, mul_zero, sub_zero,
        div_add_div _ _ hu'.ne' hvb.ne', div_eq_one_iff_eq (mul_pos hu' hvb).ne'] at h1
      nlinarith
    · by_contra hl
      push Not at hl
      have hv' : 0 < v := by
        rcases hv.lt_or_eq with h | h
        · exact h
        · subst h
          have : lin u 0 a b p ≤ 1 := by
            unfold lin
            rw [zero_add, mul_div_assoc, div_self hb.ne', mul_one]
            have : 0 ≤ (1 - p) * u / a := div_nonneg (mul_nonneg (by linarith) hu) ha.le
            linarith
          linarith
      have key : (1 - p) * b * (u + a) < p * a * v := by
        have h := hl
        rw [lin, lt_sub_iff_add_lt, lt_div_iff₀ hb] at h
        have hw : (1 - p) * u / a * a = (1 - p) * u := div_mul_cancel₀ _ ha.ne'
        nlinarith [mul_lt_mul_of_pos_left h ha]
      have hua : 0 < u + a := by linarith
      have h0 := H 0 ⟨le_rfl, zero_le_one⟩
      rw [clampK_of_one_le hl.le, mul_one, mul_one, mul_zero, add_zero, mul_zero, sub_zero,
        show v + b - b = v by ring, div_add_div _ _ hua.ne' hv'.ne',
        div_eq_one_iff_eq (mul_pos hua hv').ne'] at h0
      nlinarith
  · rintro ⟨hp0', hp1', hl0, hl1⟩ f _
    rw [clampK_of_mem hl0 hl1, fit0_lin ha hb, fit1_lin ha hb]
    have hΔ : 0 < a * (v + b) + b * u := by positivity
    have : 0 < 1 - p := by linarith
    field_simp
    ring

/-- The clamped Kelly fraction is the unique maximizer of the two-environment growth rate. -/
private lemma rpow_le_clampK (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (u + a * f) ^ p * (v + b - b * f) ^ (1 - p) ≤
      (u + a * clampK u v a b p) ^ p * (v + b - b * clampK u v a b p) ^ (1 - p) ∧
    ((u + a * f) ^ p * (v + b - b * f) ^ (1 - p) =
      (u + a * clampK u v a b p) ^ p * (v + b - b * clampK u v a b p) ^ (1 - p) →
        f = clampK u v a b p) := by
  set F := clampK u v a b p with hF
  have hFm := clampK_mem u v a b p
  have hx0 : 0 ≤ u + a * f := by positivity
  have hx1 : 0 ≤ v + b - b * f := by nlinarith
  rcases hp0.lt_or_eq with hp0' | hp0'
  · rcases hp1.lt_or_eq with hp1' | hp1'
    · have hc0 := fit0_pos hu hv ha hb hp0' (v := v)
      have hc1 := fit1_pos hu hv ha hb hp1' (u := u) (a := a)
      rw [← hF] at hc0 hc1
      set c0 := u + a * F
      set c1 := v + b - b * F
      set α0 := (u + a * f) / c0
      set α1 := (v + b - b * f) / c1
      have hα0 : 0 ≤ α0 := div_nonneg hx0 hc0.le
      have hα1 : 0 ≤ α1 := div_nonneg hx1 hc1.le
      have hsplit : (u + a * f) ^ p * (v + b - b * f) ^ (1 - p) =
          (α0 ^ p * α1 ^ (1 - p)) * (c0 ^ p * c1 ^ (1 - p)) := by
        have e0 : u + a * f = α0 * c0 := (div_mul_cancel₀ _ hc0.ne').symm
        have e1 : v + b - b * f = α1 * c1 := (div_mul_cancel₀ _ hc1.ne').symm
        rw [e0, e1, Real.mul_rpow hα0 hc0.le, Real.mul_rpow hα1 hc1.le]
        ring
      have hamgm : α0 ^ p * α1 ^ (1 - p) ≤ p * α0 + (1 - p) * α1 :=
        Real.geom_mean_le_arith_mean2_weighted hp0'.le (by linarith) hα0 hα1 (by ring)
      have hratio : p * α0 + (1 - p) * α1 ≤ 1 := by
        have := ratio_le hu hv ha hb hp0 hp1 hf0 hf1
        simpa only [α0, α1, mul_div_assoc] using this
      have hGF : 0 < c0 ^ p * c1 ^ (1 - p) := by positivity
      refine ⟨?_, fun heq => ?_⟩
      · rw [hsplit]
        calc α0 ^ p * α1 ^ (1 - p) * (c0 ^ p * c1 ^ (1 - p)) ≤ 1 * (c0 ^ p * c1 ^ (1 - p)) :=
              mul_le_mul_of_nonneg_right (hamgm.trans hratio) hGF.le
          _ = c0 ^ p * c1 ^ (1 - p) := one_mul _
      · rw [hsplit] at heq
        have hone : α0 ^ p * α1 ^ (1 - p) = 1 := by
          have := mul_right_cancel₀ hGF.ne' (heq.trans (one_mul _).symm)
          exact this
        have heqα : α0 = α1 := by
          by_contra hne
          have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (w₁ := p) (w₂ := 1 - p)
            hp0' (sub_pos.mpr hp1') hα0 hα1 (by ring)).mpr hne
          linarith
        rw [← heqα] at hone
        have hα0pos : 0 < α0 := by
          rcases hα0.lt_or_eq with h | h
          · exact h
          · rw [← h, Real.zero_rpow hp0'.ne', zero_mul] at hone
            exact absurd hone zero_ne_one
        rw [← Real.rpow_add hα0pos, add_sub_cancel, Real.rpow_one] at hone
        have : u + a * f = c0 := by
          have := (div_eq_one_iff_eq hc0.ne').mp hone
          exact this
        have : a * f = a * F := by simp only [c0] at this; linarith
        exact mul_left_cancel₀ ha.ne' this
    · -- `p = 1`
      subst hp1'
      have hF1 : F = 1 := clampK_of_one_le (lin_one hb hv)
      rw [hF1]
      simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      refine ⟨by nlinarith, fun h => by nlinarith⟩
  · -- `p = 0`
    subst hp0'
    have hF0 : F = 0 := clampK_of_nonpos (lin_zero ha hu)
    rw [hF0]
    simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one, mul_zero]
    refine ⟨by nlinarith, fun h => by nlinarith⟩


private lemma kellyLinear_eq_lin (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) :
    kellyLinear o p = lin (o 0 1) (o 1 0) (o 0 0 - o 0 1) (o 1 1 - o 1 0) p := by
  simp only [kellyLinear, lin]
  rw [show o 1 0 + (o 1 1 - o 1 0) = o 1 1 by ring,
    show o 0 1 - o 0 0 = -(o 0 0 - o 0 1) by ring, div_neg]
  ring

private lemma kellyFraction_eq_clampK (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) :
    kellyFraction o p = clampK (o 0 1) (o 1 0) (o 0 0 - o 0 1) (o 1 1 - o 1 0) p := by
  rw [kellyFraction, clampK, kellyLinear_eq_lin]

theorem mulVec_two_zero (o : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) :
    (o *ᵥ ![f, 1 - f]) 0 = o 0 1 + (o 0 0 - o 0 1) * f := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem mulVec_two_one (o : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ) :
    (o *ᵥ ![f, 1 - f]) 1 = o 1 0 + (o 1 1 - o 1 0) - (o 1 1 - o 1 0) * f := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem growthRate_two (o : Matrix (Fin 2) (Fin 2) ℝ) (p f : ℝ) :
    growthRate o ![p, 1 - p] ![f, 1 - f] =
      (o *ᵥ ![f, 1 - f]) 0 ^ p * (o *ᵥ ![f, 1 - f]) 1 ^ (1 - p) := by
  simp [growthRate, Fin.prod_univ_two]

theorem kellyFraction_mem_Icc (o : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ) :
    kellyFraction o p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [kellyFraction_eq_clampK]
  exact clampK_mem _ _ _ _ _

end TwoEnvironments

/-! ### Fair randomization of the initial sizes -/

section FairRandomization

open Set



variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W₀ V₀ : Ω → ℝ} {L : ℝ}

/-- The uniform law on `[0, L]`. -/
local notation "U" L => ProbabilityTheory.cond (volume : Measure ℝ) (Icc (0 : ℝ) L)

private lemma volume_Icc_zero (L : ℝ) : volume (Icc (0 : ℝ) L) = ENNReal.ofReal L := by
  rw [Real.volume_Icc, sub_zero]

private lemma unif_apply {t : Set ℝ} (ht : MeasurableSet t) :
    (U L) t = (ENNReal.ofReal L)⁻¹ * volume (Icc 0 L ∩ t) := by
  rw [cond_apply' ht, volume_Icc_zero L]

private lemma unif_isProb (hL : 0 < L) : IsProbabilityMeasure (U L) := by
  constructor
  rw [unif_apply MeasurableSet.univ, inter_univ, volume_Icc_zero L]
  exact ENNReal.inv_mul_cancel (by simpa using hL) ENNReal.ofReal_ne_top

private lemma unif_singleton (x : ℝ) : (U L) {x} = 0 := by
  rw [unif_apply (measurableSet_singleton x)]
  have : volume (Icc (0 : ℝ) L ∩ {x}) = 0 :=
    measure_mono_null inter_subset_right (Real.volume_singleton)
  rw [this, mul_zero]

/-- Joint law of two independent uniform initial sizes. -/
private lemma map_pair (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) :
    P.map (fun ω => (W₀ ω, V₀ ω)) = (U L).prod (U L) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hV.aemeasurable).mp hWV,
    hW.map_eq, hV.map_eq]

private lemma measure_pair (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    P {ω | (W₀ ω, V₀ ω) ∈ S} = ((U L).prod (U L)) S := by
  rw [← map_pair hW hV hWV, Measure.map_apply (hWm.prodMk hVm) hS]
  rfl


private lemma unif_Iio_le (hL : 0 < L) (c : ℝ) : (U L) (Iio c) ≤ ENNReal.ofReal (c / L) := by
  rw [unif_apply measurableSet_Iio]
  rcases le_or_gt c 0 with hc | hc
  · have : Icc (0 : ℝ) L ∩ Iio c = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h
      linarith [h.1]
    rw [this, measure_empty, mul_zero]
    positivity
  · calc (ENNReal.ofReal L)⁻¹ * volume (Icc 0 L ∩ Iio c)
        ≤ (ENNReal.ofReal L)⁻¹ * volume (Ico 0 c) := by
          gcongr
          intro x hx
          exact ⟨hx.1.1, hx.2⟩
      _ = ENNReal.ofReal (c / L) := by
          rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_div_of_pos hL, ENNReal.div_eq_inv_mul]

private lemma integrable_id_unif (hL : 0 < L) : Integrable (fun x : ℝ => x) (U L) := by
  have h : IntegrableOn (fun x : ℝ => x) (Icc 0 L) := continuous_id.integrableOn_Icc
  have hne : volume (Icc (0 : ℝ) L) ≠ 0 := by
    rw [volume_Icc_zero]; simpa using hL
  exact (h.smul_measure (ENNReal.inv_ne_top.mpr hne))

private lemma integral_id_unif (hL : 0 < L) : ∫ x, x ∂(U L) = L / 2 := by
  have := pdf.IsUniform.integral_of_Icc hL (pdf.IsUniform.cond (μ := volume) (s := Icc 0 L))
  simpa using this

/-- A uniform initial size beats a uniform opponent scaled by `b / a` with probability at most
`a / (2 b)`, strictly so when `a > b`. -/
private lemma prob_lt_le (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (hL : 0 < L)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    P.real {ω | b * V₀ ω < a * W₀ ω} ≤ a / (2 * b) ∧
      (b < a → P.real {ω | b * V₀ ω < a * W₀ ω} < a / (2 * b)) := by
  have hU := unif_isProb hL
  set S : Set (ℝ × ℝ) := {q | b * q.2 < a * q.1} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  have hP : P {ω | b * V₀ ω < a * W₀ ω} = ∫⁻ w, (U L) (Iio (a * w / b)) ∂(U L) := by
    have := measure_pair hW hV hWV hWm hVm hSm
    simp only [hS, mem_ofPred_eq] at this
    rw [this, Measure.prod_apply hSm]
    refine lintegral_congr fun w => ?_
    congr 1
    ext v
    simp only [mem_preimage, mem_ofPred_eq, mem_Iio, hS]
    rw [lt_div_iff₀ hb, mul_comm v b]
  set f : ℝ → ℝ≥0∞ := fun w => (U L) (Iio (a * w / b)) with hf
  set g : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (a * w / b / L) with hg
  have hfg : ∀ w, f w ≤ g w := fun w => unif_Iio_le hL _
  have hgint : ∫⁻ w, g w ∂(U L) = ENNReal.ofReal (a / (2 * b)) := by
    have hint : Integrable (fun w : ℝ => a * w / b / L) (U L) :=
      (((integrable_id_unif hL).const_mul a).div_const b).div_const L
    have hnn : 0 ≤ᵐ[U L] fun w : ℝ => a * w / b / L := by
      filter_upwards [ae_cond_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) L))]
        with w hw
      exact div_nonneg (div_nonneg (mul_nonneg ha hw.1) hb.le) hL.le
    rw [hg, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    simp_rw [div_div, mul_div_assoc]
    rw [integral_const_mul, integral_div, integral_id_unif hL]
    field_simp
  have hfin : ∫⁻ w, f w ∂(U L) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (1 : ℝ≥0∞) ∂(U L)) ?_ (lintegral_mono fun w => ?_)
    · simp
    · exact prob_le_one
  constructor
  · rw [measureReal_def, hP]
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg ha (by positivity)) ?_
    rw [← hgint]
    exact lintegral_mono hfg
  · intro hba
    rw [measureReal_def, hP]
    have ha' : 0 < a := hb.trans hba
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    rw [← hgint]
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (s := Ioc (b * L / a) L)
      (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable hfin
      (Eventually.of_forall hfg) ?_ (Eventually.of_forall fun w hw => ?_)
    · have hlt : b * L / a < L := by
        rw [div_lt_iff₀ ha']
        nlinarith
      have hsub : Ioc (b * L / a) L ⊆ Icc 0 L := fun x hx =>
        ⟨le_trans (by positivity) hx.1.le, hx.2⟩
      rw [unif_apply measurableSet_Ioc, inter_eq_right.mpr hsub, Real.volume_Ioc]
      refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
      simpa using hlt
    · have h1 : 1 < a * w / b / L := by
        rw [lt_div_iff₀ hL, one_mul, lt_div_iff₀ hb]
        have := hw.1
        rw [div_lt_iff₀ ha'] at this
        nlinarith
      calc f w ≤ 1 := prob_le_one
        _ < g w := by simpa [hg] using h1


private lemma prob_tie (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    {a : ℝ} (ha : 0 < a) (b : ℝ) : P {ω | a * W₀ ω = b * V₀ ω} = 0 := by
  have hSm : MeasurableSet {q : ℝ × ℝ | a * q.1 = b * q.2} :=
    measurableSet_eq_fun (measurable_const.mul measurable_fst) (measurable_const.mul measurable_snd)
  have := measure_pair hW hV hWV hWm hVm hSm
  simp only [mem_ofPred_eq] at this
  rw [this, Measure.prod_apply_symm hSm]
  have hz : ∀ v : ℝ,
      (U L) ((fun x => (x, v)) ⁻¹' {q : ℝ × ℝ | a * q.1 = b * q.2}) = 0 := by
    intro v
    have : (fun x => (x, v)) ⁻¹' {q : ℝ × ℝ | a * q.1 = b * q.2} = {b * v / a} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      rw [eq_div_iff ha.ne', mul_comm x a]
    rw [this, unif_singleton]
  simp only [hz, lintegral_zero]

private lemma prob_swap (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (a b : ℝ) :
    P {ω | a * V₀ ω < b * W₀ ω} = P {ω | a * W₀ ω < b * V₀ ω} := by
  have hS1 : MeasurableSet {q : ℝ × ℝ | a * q.2 < b * q.1} :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  have hS2 : MeasurableSet {q : ℝ × ℝ | a * q.1 < b * q.2} :=
    measurableSet_lt (measurable_const.mul measurable_fst) (measurable_const.mul measurable_snd)
  have h1 := measure_pair hW hV hWV hWm hVm hS1
  have h2 := measure_pair hW hV hWV hWm hVm hS2
  simp only [mem_ofPred_eq] at h1 h2
  rw [h1, h2]
  have : {q : ℝ × ℝ | a * q.2 < b * q.1} = Prod.swap ⁻¹' {q : ℝ × ℝ | a * q.1 < b * q.2} := by
    ext q; simp
  rw [this, ← Measure.map_apply measurable_swap hS2, Measure.prod_swap]

private lemma psi_add_le (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀) (a b : ℝ) :
    P.real {ω | b * V₀ ω < a * W₀ ω} + P.real {ω | a * V₀ ω < b * W₀ ω} ≤ 1 := by
  rw [measureReal_def, measureReal_def (s := {ω | a * V₀ ω < b * W₀ ω}),
    prob_swap hW hV hWV hWm hVm a b, ← measureReal_def, ← measureReal_def,
    ← measureReal_union]
  · exact measureReal_le_one
  · refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  · exact measurableSet_lt (measurable_const.mul hWm) (measurable_const.mul hVm)

private lemma psi_add_eq (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    P.real {ω | b * V₀ ω < a * W₀ ω} + P.real {ω | a * V₀ ω < b * W₀ ω} = 1 := by
  rw [measureReal_def, measureReal_def (s := {ω | a * V₀ ω < b * W₀ ω}),
    prob_swap hW hV hWV hWm hVm a b, ← measureReal_def, ← measureReal_def,
    ← measureReal_union]
  · have hT := prob_tie hW hV hWV hWm hVm ha b
    have hunion : {ω | b * V₀ ω < a * W₀ ω} ∪ {ω | a * W₀ ω < b * V₀ ω} =
        {ω | a * W₀ ω = b * V₀ ω}ᶜ := by
      ext ω
      simp only [mem_union, mem_ofPred_eq, mem_compl_iff]
      constructor
      · rintro (h | h) <;> intro h' <;> linarith
      · intro h
        rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr h
        · exact Or.inl h
    have hTm : MeasurableSet {ω | a * W₀ ω = b * V₀ ω} :=
      measurableSet_eq_fun (measurable_const.mul hWm) (measurable_const.mul hVm)
    rw [hunion, probReal_compl_eq_one_sub hTm, measureReal_def, hT]
    simp
  · refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  · exact measurableSet_lt (measurable_const.mul hWm) (measurable_const.mul hVm)

private lemma psi_self (hW : pdf.IsUniform W₀ (Icc 0 L) P) (hV : pdf.IsUniform V₀ (Icc 0 L) P)
    (hWV : IndepFun W₀ V₀ P) (hWm : Measurable W₀) (hVm : Measurable V₀)
    {a : ℝ} (ha : 0 < a) : P.real {ω | a * V₀ ω < a * W₀ ω} = 1 / 2 := by
  have := psi_add_eq hW hV hWV hWm hVm ha a
  linarith


end FairRandomization

/-! ### The competitive game -/

section Competition

open Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **Competitive payoff of two bet-hedging lineages.** -/
noncomputable def competitivePayoff (P : Measure Ω) (o : Matrix (Fin k) (Fin k) ℝ)
    (X : ℕ → Ω → Fin k) (W₀ V₀ : Ω → ℝ) (n : ℕ) (f g : Fin k → ℝ) : ℝ :=
  P.real {ω | V₀ ω * lineageSize o g (X · ω) n < W₀ ω * lineageSize o f (X · ω) n}

/-- **Competitive bet-hedging game between two lineages.** -/
noncomputable def competitiveGame (P : Measure Ω) (o : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (n : ℕ) :
    MathlibExt.GameTheory.StrategicGame (Fin 2) (fun _ => Set.Icc (0 : ℝ) 1) where
  payoff i σ :=
    ![competitivePayoff P o X W₀ V₀ n ![(σ 0 : ℝ), 1 - σ 0] ![(σ 1 : ℝ), 1 - σ 1],
      competitivePayoff P o X W₀ V₀ n ![(σ 1 : ℝ), 1 - σ 1] ![(σ 0 : ℝ), 1 - σ 0]] i
  strategy_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩⟩

theorem competitiveGame_isNash_iff (P : Measure Ω) (o : Matrix (Fin 2) (Fin 2) ℝ)
    (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (n : ℕ) (σ : Fin 2 → Set.Icc (0 : ℝ) 1) :
    (competitiveGame P o X W₀ V₀ n).IsNash σ ↔
      (∀ f ∈ Set.Icc (0 : ℝ) 1,
        competitivePayoff P o X W₀ V₀ n ![f, 1 - f] ![(σ 1 : ℝ), 1 - σ 1] ≤
          competitivePayoff P o X W₀ V₀ n ![(σ 0 : ℝ), 1 - σ 0] ![(σ 1 : ℝ), 1 - σ 1]) ∧
      (∀ g ∈ Set.Icc (0 : ℝ) 1,
        competitivePayoff P o X W₀ V₀ n ![g, 1 - g] ![(σ 0 : ℝ), 1 - σ 0] ≤
          competitivePayoff P o X W₀ V₀ n ![(σ 1 : ℝ), 1 - σ 1] ![(σ 0 : ℝ), 1 - σ 0]) := by
  simp only [MathlibExt.GameTheory.StrategicGame.IsNash,
    MathlibExt.GameTheory.StrategicGame.IsBestResponse, Fin.forall_fin_two, competitiveGame,
    Function.update_self, Function.update_eq_self, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne, one_ne_zero,
    Subtype.forall]

variable {P : Measure Ω} [IsProbabilityMeasure P]

-- The lineage size as a product over the first `n` generations.
private lemma lineageSize_eq_fin (o : Matrix (Fin k) (Fin k) ℝ) (f : Fin k → ℝ)
    (x : ℕ → Fin k) (n : ℕ) : lineageSize o f x n = ∏ t : Fin n, (o *ᵥ f) (x t) := by
  unfold lineageSize
  rw [Fin.prod_univ_eq_prod_range (fun t => (o *ᵥ f) (x t)) n]

omit [IsProbabilityMeasure P] in
private lemma prob_path {X : ℕ → Ω → Fin k} (hind : iIndepFun X P) (n : ℕ)
    (x : Fin n → Fin k) :
    P.real {ω | ∀ t : Fin n, X t ω = x t} = ∏ t : Fin n, P.real {ω | X t ω = x t} := by
  have hind' : iIndepFun (fun t : Fin n => X t) P := hind.precomp Fin.val_injective
  have h := hind'.measure_inter_preimage_eq_mul univ (sets := fun t => {x t})
    (fun t _ => measurableSet_singleton _)
  have hset : {ω | ∀ t : Fin n, X t ω = x t} =
      ⋂ t ∈ (univ : Finset (Fin n)), (fun t : Fin n => X t) t ⁻¹' {x t} := by
    ext ω
    simp
  rw [measureReal_def, hset, h, ENNReal.toReal_prod]
  rfl

/-- The payoff is an average over the environment paths of the probability that one fairly
randomized initial size beats the other. -/
private lemma payoff_eq_sum {X : ℕ → Ω → Fin k} (hX : ∀ t, Measurable (X t))
    {W₀ V₀ : Ω → ℝ} (hWm : Measurable W₀) (hVm : Measurable V₀)
    (hWVX : IndepFun (fun ω => (W₀ ω, V₀ ω)) (fun ω t => X t ω) P)
    (o : Matrix (Fin k) (Fin k) ℝ) (n : ℕ) (f g : Fin k → ℝ) :
    competitivePayoff P o X W₀ V₀ n f g = ∑ x : Fin n → Fin k,
      P.real {ω | ∀ t : Fin n, X t ω = x t} *
        P.real {ω | V₀ ω * ∏ t, (o *ᵥ g) (x t) < W₀ ω * ∏ t, (o *ᵥ f) (x t)} := by
  set E : Ω → (Fin n → Fin k) := fun ω t => X t ω with hE_def
  have hE : Measurable E := measurable_pi_iff.mpr (fun t => hX t)
  have hpair : Measurable fun ω => (W₀ ω, V₀ ω) := hWm.prodMk hVm
  have hind : IndepFun E (fun ω => (W₀ ω, V₀ ω)) P := by
    have hr : Measurable (fun e : ℕ → Fin k => fun t : Fin n => e t) :=
      measurable_pi_iff.mpr (fun t => measurable_pi_apply _)
    exact (hWVX.comp measurable_id hr).symm
  set S : (Fin n → Fin k) → Set (ℝ × ℝ) := fun x =>
    {q | q.2 * ∏ t, (o *ᵥ g) (x t) < q.1 * ∏ t, (o *ᵥ f) (x t)} with hS_def
  have hSm : ∀ x, MeasurableSet (S x) := fun x =>
    measurableSet_lt (measurable_snd.mul measurable_const) (measurable_fst.mul measurable_const)
  have hA : {ω | V₀ ω * lineageSize o g (X · ω) n < W₀ ω * lineageSize o f (X · ω) n} =
      ⋃ x ∈ (univ : Finset (Fin n → Fin k)),
        (E ⁻¹' {x} ∩ (fun ω => (W₀ ω, V₀ ω)) ⁻¹' S x) := by
    ext ω
    simp only [lineageSize_eq_fin, Set.mem_ofPred_eq, mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hS_def, hE_def]
    constructor
    · intro h
      exact ⟨fun t => X t ω, rfl, h⟩
    · rintro ⟨x, hx, h⟩
      subst hx
      exact h
  rw [competitivePayoff, hA, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h := hind.measure_inter_preimage_eq_mul {x} (S x) (measurableSet_singleton x) (hSm x)
    rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    congr 1
    congr 1
    ext ω
    simp [hE_def, funext_iff]
  · intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω h1 h2 => hxy ?_
    exact (Set.mem_singleton_iff.mp h1.1).symm.trans (Set.mem_singleton_iff.mp h2.1)
  · exact fun x _ => (hE (measurableSet_singleton x)).inter (hpair (hSm x))

end Competition

end Domains.Biology.Ecology.KellyBetHedging
