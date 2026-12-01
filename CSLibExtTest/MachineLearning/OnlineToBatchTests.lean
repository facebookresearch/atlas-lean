/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineToBatch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MathlibExt.Probability.Independence.IteratedIntegral

/-!
# Online-to-batch conversion tests

Closed-form checks on finite examples: a constant algorithm at the comparator
has zero regret, one- and two-round runs on a quadratic loss give the predicted
averaged risk, the projected-gradient corollary yields the `G * D / √T` rate on
numbers, and the high-probability bounds hold at an explicit confidence with the
bad-event measure computed independently.
-/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal
open CSLibExt.MachineLearning.GeneralizationBounds
open CSLibExt.MachineLearning.OnlineToBatch

namespace CSLibExt.MachineLearning.OnlineToBatchTests

/-- A constant family of random variables is independent. -/
theorem iIndepFun_const {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : 𝒵) :
    iIndepFun (fun (_ : ℕ) (_ : Ω) => c) μ := by
  rw [iIndepFun_iff]
  intro s f hf
  have hbot : ∀ i ∈ s, f i = ∅ ∨ f i = Set.univ := by
    intro i hi
    have hfi := hf i hi
    rw [MeasurableSpace.comap_const] at hfi
    rw [MeasurableSpace.measurableSet_bot_iff] at hfi
    exact hfi
  by_cases h : ∃ i ∈ s, f i = ∅
  · obtain ⟨i, hi, hfi⟩ := h
    have h0 : μ (f i) = 0 := by rw [hfi, measure_empty]
    have hsub : (⋂ j ∈ s, f j) ⊆ f i := by
      intro ω hω
      simp only [Set.mem_iInter] at hω
      exact hω i hi
    have hle : μ (⋂ j ∈ s, f j) = 0 :=
      le_antisymm
        (calc μ (⋂ j ∈ s, f j) ≤ μ (f i) := measure_mono hsub
          _ = 0 := h0)
        zero_le
    rw [hle]
    exact (Finset.prod_eq_zero hi h0).symm
  · push Not at h
    have huniv : ∀ i ∈ s, f i = Set.univ := by
      intro i hi
      rcases hbot i hi with h0 | hu
      · exact absurd h0 (h i hi).ne_empty
      · exact hu
    have hinter : (⋂ j ∈ s, f j) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      simp only [Set.mem_iInter]
      intro j hj
      rw [huniv j hj]
      exact Set.mem_univ ω
    rw [hinter, measure_univ]
    have h1 : ∀ i ∈ s, μ (f i) = 1 := fun i hi => by rw [huniv i hi, measure_univ]
    calc (1 : ℝ≥0∞) = ∏ _ ∈ s, 1 := (Finset.prod_const_one).symm
      _ = ∏ i ∈ s, μ (f i) := Finset.prod_congr rfl (fun i hi => (h1 i hi).symm)

/-- The quadratic loss is jointly measurable. -/
theorem measurable_uncurry_quadLoss : Measurable (Function.uncurry
    fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) := by
  show Measurable fun p : ℝ × Fin 2 => (p.1 - (p.2 : ℝ)) ^ 2
  exact Measurable.pow_const
    (Measurable.sub measurable_fst
      (Measurable.comp (measurable_of_finite fun z : Fin 2 => (z : ℝ))
        measurable_snd)) 2

/-- The quadratic loss is convex in the predictor on `[0, 1]`. -/
theorem convexOn_quadLoss (z : Fin 2) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun w => (w - (z : ℝ)) ^ 2 := by
  have h2 := Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two
  refine ⟨convex_Icc (0 : ℝ) 1, fun x _ y _ a b ha hb hab => ?_⟩
  have hc : (z : ℝ) = a • (z : ℝ) + b • (z : ℝ) := by
    rw [← add_smul, hab, one_smul]
  have harg : a • x + b • y - (z : ℝ)
      = a • (x - (z : ℝ)) + b • (y - (z : ℝ)) := by
    conv_lhs => rw [hc]
    simp only [smul_sub]
    abel
  show (a • x + b • y - (z : ℝ)) ^ 2
    ≤ a • (x - (z : ℝ)) ^ 2 + b • (y - (z : ℝ)) ^ 2
  rw [harg]
  exact h2.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The quadratic loss on `[0, 1]` is bounded by `1`. -/
theorem bdd_quadLoss (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (z : Fin 2) :
    |(w - (z : ℝ)) ^ 2| ≤ 1 := by
  rw [Set.mem_Icc] at hw
  rw [abs_of_nonneg (by positivity)]
  fin_cases z
  · show (w - ((0 : ℕ) : ℝ)) ^ 2 ≤ 1
    rw [Nat.cast_zero, sub_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (add_nonneg zero_le_one hw.1)]
  · show (w - ((1 : ℕ) : ℝ)) ^ 2 ≤ 1
    rw [Nat.cast_one]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.1 (show w - 2 ≤ 0 by linarith)]

/-- The quadratic loss on `[0, 1]` takes values in `[0, 1]`. -/
theorem quadLoss_mem_Icc01 (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (z : Fin 2) :
    (w - (z : ℝ)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc] at hw ⊢
  refine ⟨by positivity, ?_⟩
  fin_cases z
  · show (w - ((0 : ℕ) : ℝ)) ^ 2 ≤ 1
    rw [Nat.cast_zero, sub_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (add_nonneg zero_le_one hw.1)]
  · show (w - ((1 : ℕ) : ℝ)) ^ 2 ≤ 1
    rw [Nat.cast_one]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.1 (show w - 2 ≤ 0 by linarith)]

/-- Fair-bit measure: half mass on each of `0` and `1`. -/
noncomputable def fairBit : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure fairBit where
  measure_univ := by
    simp [fairBit, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Integral over the fair-bit measure is the average of the two values. -/
theorem integral_fairBit (f : Fin 2 → ℝ) : ∫ z, f z ∂fairBit = (f 0 + f 1) / 2 := by
  unfold fairBit
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The i.i.d. fair-bit sequence measure on the infinite product space. -/
noncomputable abbrev bitSeq : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ => fairBit

-- Constant algorithm at the comparator: zero regret over two rounds, so the
-- expected-risk bound collapses to `0 ≤ 0`.
example : (0 : ℝ) ≤ 0 := by
  have hreg0 : ∀ ω : Fin 1, ∑ t ∈ Finset.range 2,
      ((fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        ((fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)
        ((fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2)) t ω)
        - (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) 0
          ((fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2)) t ω)) = 0 := by
    intro _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have h : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
          (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)
        ∂(Measure.dirac (0 : Fin 1))
      ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((2 : ℕ) : ℝ) :=
    integral_risk_average_le (ν := Measure.dirac (0 : Fin 2))
      (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) (M := 1)
      (Z := fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2))
      (w := fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) (u := (0 : ℝ)) (R := 0)
      (T := 2) (convex_Icc 0 1) measurable_uncurry_quadLoss
      (fun z => convexOn_quadLoss z) (fun w hw z => bdd_quadLoss w hw z)
      (fun _ => measurable_const) (iIndepFun_const (0 : Fin 2))
      (fun _ => by simp) (fun _ _ => by simp) (fun _ => measurable_const)
      ⟨le_rfl, zero_le_one⟩ (by norm_num) (fun ω => le_of_eq (hreg0 ω))
  have hLHS : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
          (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)
        ∂(Measure.dirac (0 : Fin 1)) = 0 := by
    simp only [risk, integral_dirac]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [smul_eq_mul]
  have hRHS : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((2 : ℕ) : ℝ) = 0 := by
    simp only [risk, integral_dirac]
    norm_num
  simp only [hLHS, hRHS] at h
  exact h

-- One-round run: the average is the single iterate `1 / 2`, risk `1 / 4`.
example : (1 / 4 : ℝ) ≤ 1 / 4 := by
  have h : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
          (fun (_ : ℕ) (_ : Fin 1) => (1 / 2 : ℝ)) t ω)
        ∂(Measure.dirac (0 : Fin 1))
      ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (1 / 4 : ℝ) / ((1 : ℕ) : ℝ) :=
    integral_risk_average_le (ν := Measure.dirac (0 : Fin 2))
      (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) (M := 1)
      (Z := fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2))
      (w := fun (_ : ℕ) (_ : Fin 1) => (1 / 2 : ℝ)) (u := (0 : ℝ))
      (R := 1 / 4) (T := 1) (convex_Icc 0 1) measurable_uncurry_quadLoss
      (fun z => convexOn_quadLoss z) (fun w hw z => bdd_quadLoss w hw z)
      (fun _ => measurable_const) (iIndepFun_const (0 : Fin 2))
      (fun _ => by simp) (fun _ _ => by norm_num) (fun _ => measurable_const)
      ⟨le_rfl, zero_le_one⟩ (by norm_num) (by
        intro _
        rw [Finset.sum_range_one]
        norm_num)
  have hLHS : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
          (fun (_ : ℕ) (_ : Fin 1) => (1 / 2 : ℝ)) t ω)
        ∂(Measure.dirac (0 : Fin 1)) = 1 / 4 := by
    simp only [risk, integral_dirac]
    rw [Finset.sum_range_one]
    norm_num [smul_eq_mul]
  have hRHS : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (1 / 4 : ℝ) / ((1 : ℕ) : ℝ)
        = 1 / 4 := by
    simp only [risk, integral_dirac]
    norm_num
  simp only [hLHS, hRHS] at h
  exact h

-- Two-round run `0` then `1`: the average is `1 / 2` with risk `1 / 4`,
-- against regret `1` over two rounds.
example : (1 / 4 : ℝ) ≤ 1 / 2 := by
  have h : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
          (fun (t : ℕ) (_ : Fin 1) => if t = 0 then (0 : ℝ) else 1) t ω)
        ∂(Measure.dirac (0 : Fin 1))
      ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (1 : ℝ) / ((2 : ℕ) : ℝ) :=
    integral_risk_average_le (ν := Measure.dirac (0 : Fin 2))
      (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) (M := 1)
      (Z := fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2))
      (w := fun (t : ℕ) (_ : Fin 1) => if t = 0 then (0 : ℝ) else 1)
      (u := (0 : ℝ)) (R := 1) (T := 2) (convex_Icc 0 1)
      measurable_uncurry_quadLoss (fun z => convexOn_quadLoss z)
      (fun w hw z => bdd_quadLoss w hw z) (fun _ => measurable_const)
      (iIndepFun_const (0 : Fin 2)) (fun _ => by simp)
      (fun t _ => by
        by_cases ht : t = 0
        · simp [ht]
        · simp [ht])
      (fun _ => measurable_const) ⟨le_rfl, zero_le_one⟩ (by norm_num) (by
        intro _
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num)
  have hLHS : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
          (fun (t : ℕ) (_ : Fin 1) => if t = 0 then (0 : ℝ) else 1) t ω)
        ∂(Measure.dirac (0 : Fin 1)) = 1 / 4 := by
    simp only [risk, integral_dirac]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [smul_eq_mul]
  have hRHS : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by
    simp only [risk, integral_dirac]
    norm_num
  simp only [hLHS, hRHS] at h
  exact h

-- Projected-gradient corollary on a one-dimensional quadratic: with the tuned
-- step size `1 / (2 * √4) = 1 / 4`, four clamped steps from `1` give iterates
-- `1, 1 / 2, 1 / 4, 1 / 8`, average `15 / 32` and risk `225 / 1024`, against
-- the rate `2 * 1 / √4 = 1`.
example : (225 / 1024 : ℝ) ≤ 1 := by
  have h4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heta : (1 : ℝ) / (2 * √((4 : ℕ) : ℝ)) = 1 / 4 := by
    rw [h4]
    norm_num
  have hx0 : ogdIter (fun x : ℝ => max 0 (min x 1))
      (fun (_ : ℕ) (x : ℝ) => 2 * (x - ((0 : Fin 2) : ℝ)))
      ((1 : ℝ) / (2 * √((4 : ℕ) : ℝ))) 1 0 = 1 := by
    simp [ogdIter]
  have hx1 : ogdIter (fun x : ℝ => max 0 (min x 1))
      (fun (_ : ℕ) (x : ℝ) => 2 * (x - ((0 : Fin 2) : ℝ)))
      ((1 : ℝ) / (2 * √((4 : ℕ) : ℝ))) 1 1 = 1 / 2 := by
    simp only [ogdIter]
    rw [heta]
    norm_num
  have hx2 : ogdIter (fun x : ℝ => max 0 (min x 1))
      (fun (_ : ℕ) (x : ℝ) => 2 * (x - ((0 : Fin 2) : ℝ)))
      ((1 : ℝ) / (2 * √((4 : ℕ) : ℝ))) 1 2 = 1 / 4 := by
    simp only [ogdIter]
    rw [heta]
    norm_num
  have hx3 : ogdIter (fun x : ℝ => max 0 (min x 1))
      (fun (_ : ℕ) (x : ℝ) => 2 * (x - ((0 : Fin 2) : ℝ)))
      ((1 : ℝ) / (2 * √((4 : ℕ) : ℝ))) 1 3 = 1 / 8 := by
    simp only [ogdIter]
    rw [heta]
    norm_num
  have h : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((4 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 4,
          ogdIter (fun x : ℝ => max 0 (min x 1))
            (fun (s : ℕ) (x : ℝ) =>
              (fun (x : ℝ) (z : Fin 2) => 2 * (x - (z : ℝ))) x
                ((fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2)) s ω))
            ((1 : ℝ) / (2 * √((4 : ℕ) : ℝ))) 1 t)
        ∂(Measure.dirac (0 : Fin 1))
      ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (2 : ℝ) * 1 / √((4 : ℕ) : ℝ) :=
    integral_risk_ogd_average_le (ν := Measure.dirac (0 : Fin 2))
      (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) (M := 1)
      (Z := fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2))
      (proj := fun x : ℝ => max 0 (min x 1))
      (g := fun (x : ℝ) (z : Fin 2) => 2 * (x - (z : ℝ))) (u := (0 : ℝ))
      (G := 2) (D := 1) (x0 := 1) (T := 4)
      (convex_Icc 0 1) measurable_uncurry_quadLoss
      (fun z => convexOn_quadLoss z) (fun w hw z => bdd_quadLoss w hw z)
      (fun _ => measurable_const) (iIndepFun_const (0 : Fin 2))
      (fun _ => by simp)
      (by
        have hbase : LipschitzWith 1 (fun x : ℝ => x) :=
          LipschitzWith.of_dist_le_mul (fun x y => by simp)
        exact (hbase.min_const 1).const_max 0)
      (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
      (by
        have hsnd : Measurable (Prod.snd : ℝ × Fin 2 → Fin 2) := measurable_snd
        have hcomp : Measurable ((fun z : Fin 2 => (z : ℝ)) ∘
            (Prod.snd : ℝ × Fin 2 → Fin 2)) :=
          Measurable.comp (measurable_of_finite fun z : Fin 2 => (z : ℝ)) hsnd
        show Measurable fun p : ℝ × Fin 2 => 2 * (p.1 - (p.2 : ℝ))
        exact Measurable.mul measurable_const
          (Measurable.sub measurable_fst hcomp))
      ⟨le_rfl, zero_le_one⟩ (by norm_num)
      (fun x _ z => by
        rw [Real.inner_apply]
        fin_cases z
        · show (x - ((0 : ℕ) : ℝ)) ^ 2
              + 2 * (x - ((0 : ℕ) : ℝ)) * (0 - x)
              ≤ (0 - ((0 : ℕ) : ℝ)) ^ 2
          rw [Nat.cast_zero, sub_zero]
          nlinarith [sq_nonneg x]
        · show (x - ((1 : ℕ) : ℝ)) ^ 2
              + 2 * (x - ((1 : ℕ) : ℝ)) * (0 - x)
              ≤ (0 - ((1 : ℕ) : ℝ)) ^ 2
          rw [Nat.cast_one]
          nlinarith [sq_nonneg x])
      (by norm_num) (by norm_num)
      (fun x hx z => by
        rw [Set.mem_Icc] at hx
        fin_cases z
        · show ‖2 * (x - ((0 : ℕ) : ℝ))‖ ≤ 2
          rw [Nat.cast_zero, sub_zero, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg zero_le_two hx.1)]
          linarith [hx.2]
        · show ‖2 * (x - ((1 : ℕ) : ℝ))‖ ≤ 2
          rw [Nat.cast_one, Real.norm_eq_abs,
            abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two
              (sub_nonpos.mpr hx.2))]
          linarith [hx.1])
      ⟨zero_le_one, le_rfl⟩ (by norm_num) (by norm_num)
  have hLHS : ∫ ω, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2))
        ((((4 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 4,
          ogdIter (fun x : ℝ => max 0 (min x 1))
            (fun (s : ℕ) (x : ℝ) =>
              (fun (x : ℝ) (z : Fin 2) => 2 * (x - (z : ℝ))) x
                ((fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2)) s ω))
            ((1 : ℝ) / (2 * √((4 : ℕ) : ℝ))) 1 t)
        ∂(Measure.dirac (0 : Fin 1)) = 225 / 1024 := by
    simp only [risk, integral_dirac]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hx0, hx1, hx2, hx3]
    norm_num [smul_eq_mul]
  have hRHS : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (2 : ℝ) * 1 / √((4 : ℕ) : ℝ)
        = 1 := by
    simp only [risk, integral_dirac]
    rw [h4]
    norm_num
  simp only [hLHS, hRHS] at h
  exact h

-- The `G * D / √T` rate halves when the horizon quadruples.
example : (2 : ℝ) * 1 / √((16 : ℕ) : ℝ) = 1 / 2 := by
  have h16 : √((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  norm_num

-- High-probability form at confidence `1 / 2`: with a constant algorithm the
-- bad event is empty (the deviation term is nonnegative), so its measure is
-- `0`, both through the theorem and by direct computation.
example : (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + ((1 : ℝ) - (0 : ℝ))
          * √(8 * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} = 0
    ∧ (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + ((1 : ℝ) - (0 : ℝ))
          * √(8 * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} ≤ 1 / 2 := by
  have hempty : {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + ((1 : ℝ) - (0 : ℝ))
          * √(8 * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro _ hmem
    simp only [Set.mem_ofPred_eq, Finset.sum_range_one, smul_eq_mul,
      Nat.cast_one, inv_one, mul_zero] at hmem
    have hdev : (0 : ℝ) ≤ ((1 : ℝ) - (0 : ℝ))
        * √(8 * Real.log (1 / (1 / 2 : ℝ)) / (1 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h1 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2)) 0
        ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / (1 : ℝ) :=
      le_add_of_nonneg_right (by norm_num)
    have h2 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / (1 : ℝ)
        ≤ (risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
            (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / (1 : ℝ))
          + ((1 : ℝ) - (0 : ℝ))
            * √(8 * Real.log (1 / (1 / 2 : ℝ)) / (1 : ℝ)) :=
      le_add_of_nonneg_right hdev
    exact absurd hmem (not_lt_of_ge (le_trans h1 h2))
  have hEq : (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + ((1 : ℝ) - (0 : ℝ))
          * √(8 * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} = 0 := by
    rw [hempty]
    simp [measureReal_def]
  have h : (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + ((1 : ℝ) - (0 : ℝ))
          * √(8 * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} ≤ 1 / 2 :=
    measureReal_risk_average_gt_le (ν := Measure.dirac (0 : Fin 2))
      (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (Z := fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2))
      (w := fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) (u := (0 : ℝ)) (R := 0)
      (T := 1) (δ := (1 / 2 : ℝ)) (convex_Icc 0 1)
      measurable_uncurry_quadLoss (fun z => convexOn_quadLoss z)
      (fun w hw z => quadLoss_mem_Icc01 w hw z)
      (fun _ => measurable_const) (iIndepFun_const (0 : Fin 2))
      (fun _ => by simp) (fun _ _ => by simp) (fun _ => measurable_const)
      ⟨le_rfl, zero_le_one⟩ (by norm_num) (by
        intro _
        rw [Finset.sum_range_one]
        simp) (by norm_num)
  rw [hEq] at h
  exact ⟨hEq, by rw [hEq]; exact h⟩

-- Primary-source `[0, 1]` form at confidence `1 / 2`: same empty bad event.
example : (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} = 0
    ∧ (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} ≤ 1 / 2 := by
  have hempty : {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro _ hmem
    simp only [Set.mem_ofPred_eq, Finset.sum_range_one, smul_eq_mul,
      Nat.cast_one, inv_one, mul_zero] at hmem
    have hdev : (0 : ℝ)
        ≤ √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / (1 : ℝ)) :=
      Real.sqrt_nonneg _
    have h1 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2)) 0
        ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / (1 : ℝ) :=
      le_add_of_nonneg_right (by norm_num)
    have h2 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / (1 : ℝ)
        ≤ (risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
            (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / (1 : ℝ))
          + √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / (1 : ℝ)) :=
      le_add_of_nonneg_right hdev
    exact absurd hmem (not_lt_of_ge (le_trans h1 h2))
  have hEq : (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} = 0 := by
    rw [hempty]
    simp [measureReal_def]
  have h : (Measure.dirac (0 : Fin 1)).real
      {ω : Fin 1 | risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
        (Measure.dirac (0 : Fin 2)) 0 + (0 : ℝ) / ((1 : ℕ) : ℝ)
        + √(8 * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ))
        < risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          (Measure.dirac (0 : Fin 2))
          ((((1 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 1,
            (fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) t ω)} ≤ 1 / 2 :=
    measureReal_risk_average_gt_le_zero_one (ν := Measure.dirac (0 : Fin 2))
      (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
      (Z := fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 2))
      (w := fun (_ : ℕ) (_ : Fin 1) => (0 : ℝ)) (u := (0 : ℝ)) (R := 0)
      (T := 1) (δ := (1 / 2 : ℝ)) (convex_Icc 0 1)
      measurable_uncurry_quadLoss (fun z => convexOn_quadLoss z)
      (fun w hw z => quadLoss_mem_Icc01 w hw z)
      (fun _ => measurable_const) (iIndepFun_const (0 : Fin 2))
      (fun _ => by simp) (fun _ _ => by simp) (fun _ => measurable_const)
      ⟨le_rfl, zero_le_one⟩ (by norm_num) (by
        intro _
        rw [Finset.sum_range_one]
        simp) (by norm_num)
  rw [hEq] at h
  exact ⟨hEq, by rw [hEq]; exact h⟩

-- Strict-past test on the infinite fair-bit product: the round-1 iterate copies the
-- round-0 bit, so its loss on the fresh round-1 observation is `1 / 2` while its loss
-- on the reused round-0 bit is `0`. The two-round average risk is `3 / 8`, within the
-- `1` the expectation bound predicts.
example : (3 / 8 : ℝ) ≤ 1
    ∧ (∫ ω : ℕ → Fin 2, ((((ω 0 : Fin 2) : ℝ) - ((ω 1 : Fin 2) : ℝ)) ^ 2) ∂bitSeq) = 1 / 2
    ∧ (∫ ω : ℕ → Fin 2, ((((ω 0 : Fin 2) : ℝ) - ((ω 0 : Fin 2) : ℝ)) ^ 2) ∂bitSeq) = 0 := by
  have hw0 : (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) 0
      = fun _ => (0 : ℝ) := rfl
  have h2bit : ∀ z : Fin 2, z = 0 ∨ z = 1 := by
    intro z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hwK : ∀ (t : ℕ) (ω : ℕ → Fin 2),
      (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t ω
        ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ω
    by_cases ht : t = 0
    · subst ht
      rw [hw0]
      exact ⟨le_rfl, zero_le_one⟩
    · have heq : (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t
          = fun ω : ℕ → Fin 2 => ((ω 0 : Fin 2) : ℝ) := by
        funext ω
        simp only [ht, ite_false]
      rw [heq]
      show ((ω 0 : Fin 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1
      have hle : (ω 0).val ≤ 1 := by
        have h := (ω 0).isLt
        omega
      refine ⟨by positivity, by exact_mod_cast hle⟩
  have hwpast : ∀ t, Measurable[pastSigma (fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) t]
      ((fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [hw0]
      exact measurable_const
    · have h1t : 1 ≤ t := by omega
      have hcast : Measurable (fun z : Fin 2 => (z : ℝ)) := measurable_of_finite _
      have h0 : Measurable[pastSigma (fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) 1]
          (fun ω : ℕ → Fin 2 => ((ω 0 : Fin 2) : ℝ)) :=
        hcast.comp (measurable_past_of_lt
          (Z := fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) (show (0 : ℕ) < 1 from zero_lt_one))
      have hmono := h0.mono (pastSigma_mono
        (Z := fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) h1t) le_rfl
      have heq : (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t
          = fun ω : ℕ → Fin 2 => ((ω 0 : Fin 2) : ℝ) := by
        funext ω
        simp only [ht, ite_false]
      rw [heq]
      exact hmono
  have hreg : ∀ ω : ℕ → Fin 2, ∑ t ∈ Finset.range 2,
      ((fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2)
          ((fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t ω)
          ((fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) t ω)
        - (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) 0
          ((fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) t ω)) ≤ 1 := by
    intro ω
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ite_true, one_ne_zero, ite_false]
    rcases h2bit (ω 0) with h0 | h0 <;> rcases h2bit (ω 1) with h1 | h1 <;>
      rw [h0, h1] <;> norm_num
  have hbound : ∫ ω : ℕ → Fin 2, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit
        ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
          (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t ω)
        ∂bitSeq
      ≤ risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit 0
        + (1 : ℝ) / ((2 : ℕ) : ℝ) :=
    integral_risk_average_le (ν := fairBit) (K := Set.Icc (0 : ℝ) 1)
      (ℓ := fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) (M := 1)
      (Z := fun (s : ℕ) (ω : ℕ → Fin 2) => ω s)
      (w := fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ))
      (u := (0 : ℝ)) (R := 1) (T := 2)
      (convex_Icc 0 1) measurable_uncurry_quadLoss (fun z => convexOn_quadLoss z)
      (fun w hw z => bdd_quadLoss w hw z)
      (fun t => measurable_pi_apply t)
      (iIndepFun_infinitePi (P := fun _ : ℕ => fairBit) (X := fun _ => id)
        (fun _ => measurable_id))
      (fun t => Measure.infinitePi_map_eval (fun _ : ℕ => fairBit) t)
      hwK hwpast ⟨le_rfl, zero_le_one⟩ (by norm_num) hreg
  have havg : ∀ ω : ℕ → Fin 2, ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
        (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t ω)
      = ((ω 0 : Fin 2) : ℝ) / 2 := by
    intro ω
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ite_true, one_ne_zero, ite_false, smul_eq_mul, zero_add]
    ring
  have hR : Measurable (fun z : Fin 2 =>
      risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit ((z : ℝ) / 2)) :=
    measurable_of_finite _
  have hR0 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit (((0 : Fin 2) : ℝ) / 2)
      = 1 / 2 := by
    simp only [risk, integral_fairBit]
    norm_num
  have hR1 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit (((1 : Fin 2) : ℝ) / 2)
      = 1 / 4 := by
    simp only [risk, integral_fairBit]
    norm_num
  have hLHS : (∫ ω : ℕ → Fin 2, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit
        ((((2 : ℕ)) : ℝ)⁻¹ • ∑ t ∈ Finset.range 2,
          (fun (t : ℕ) (ω : ℕ → Fin 2) => if t = 0 then (0 : ℝ) else ((ω 0 : Fin 2) : ℝ)) t ω)
        ∂bitSeq) = 3 / 8 := by
    simp only [havg]
    have hmap_gen : ∀ R : Fin 2 → ℝ, Measurable R →
        (∫ ω : ℕ → Fin 2, R (ω 0) ∂bitSeq) = ∫ z, R z ∂fairBit := by
      intro R hRm
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hRm.aestronglyMeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ => fairBit) 0]
    have hmap : (∫ ω : ℕ → Fin 2, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit
          ((((ω 0 : Fin 2) : ℝ)) / 2) ∂bitSeq)
        = ∫ z : Fin 2, risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit ((z : ℝ) / 2)
          ∂fairBit :=
      hmap_gen (fun z : Fin 2 =>
        risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit ((z : ℝ) / 2)) hR
    rw [hmap]
    simp only [integral_fairBit]
    rw [hR0, hR1]
    norm_num
  have hRHS : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit 0
      + (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by
    have hr0 : risk (fun (w : ℝ) (z : Fin 2) => (w - (z : ℝ)) ^ 2) fairBit 0 = 1 / 2 := by
      simp only [risk, integral_fairBit]
      norm_num
    rw [hr0]
    norm_num
  have hfresh : (∫ ω : ℕ → Fin 2, ((((ω 0 : Fin 2) : ℝ) - ((ω 1 : Fin 2) : ℝ)) ^ 2) ∂bitSeq)
      = 1 / 2 := by
    have hF : Measurable (Function.uncurry
        (fun (a : Fin 2) (z : Fin 2) => ((a : ℝ) - (z : ℝ)) ^ 2)) :=
      measurable_of_finite _
    have hFb : ∀ a z : Fin 2, |((a : ℝ) - (z : ℝ)) ^ 2| ≤ (1 : ℝ) := by
      intro a z
      fin_cases a <;> fin_cases z <;> norm_num
    have hindep : IndepFun ((fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) 0)
        ((fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) 1) bitSeq :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => fairBit) (X := fun _ => id)
        (fun _ => measurable_id)).indepFun (by norm_num)
    have hthm := integral_comp_eq_integral_integral_of_indepFun
      (X := (fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) 0)
      (Y := (fun (s : ℕ) (ω : ℕ → Fin 2) => ω s) 1)
      (F := fun (a : Fin 2) (z : Fin 2) => ((a : ℝ) - (z : ℝ)) ^ 2) (M := 1)
      (measurable_pi_apply 0) (measurable_pi_apply 1) hindep
      (Measure.infinitePi_map_eval (fun _ : ℕ => fairBit) 1) hF hFb
    rw [hthm]
    have hinner : ∀ ω : ℕ → Fin 2, (∫ z : Fin 2,
        ((((ω 0 : Fin 2) : ℝ) - (z : ℝ)) ^ 2) ∂fairBit) = 1 / 2 := by
      intro ω
      simp only [integral_fairBit]
      rcases h2bit (ω 0) with h0 | h0 <;> rw [h0] <;> norm_num
    simp only [hinner]
    rw [integral_const, probReal_univ, one_smul]
  have hreused : (∫ ω : ℕ → Fin 2, ((((ω 0 : Fin 2) : ℝ) - ((ω 0 : Fin 2) : ℝ)) ^ 2) ∂bitSeq)
      = 0 := by
    have hfun : (fun ω : ℕ → Fin 2 => ((((ω 0 : Fin 2) : ℝ) - ((ω 0 : Fin 2) : ℝ)) ^ 2))
        = fun _ => (0 : ℝ) := by
      funext ω
      rw [sub_self]
      norm_num
    simp only [hfun]
    rw [integral_const, probReal_univ, one_smul]
  simp only [hLHS, hRHS] at hbound
  exact ⟨hbound, hfresh, hreused⟩

#print axioms integral_comp_eq_integral_integral_of_indepFun
#print axioms integral_risk_average_le
#print axioms integral_risk_ogd_average_le
#print axioms measureReal_risk_average_gt_le
#print axioms measureReal_risk_average_gt_le_zero_one
#print axioms measureReal_risk_ogd_average_gt_le

end CSLibExt.MachineLearning.OnlineToBatchTests
