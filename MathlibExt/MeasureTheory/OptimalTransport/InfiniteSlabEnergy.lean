/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Infinite quadratic barycenter energy for translated uniform intervals -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace QuadraticTransport

open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

/-- The uniform probability law on the real interval `[a,a+1]`, without a normalization factor
because that interval has Lebesgue measure one.

Sources: Kim, Pass and Schneider, https://doi.org/10.2140/paa.2020.2.581, use probability
vertical marginals in Definition 2.2. This explicit example is derived here. -/
noncomputable def unitSlab (a : ℝ) : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc a (a + 1)), ⟨by simp [Real.volume_Icc]⟩⟩

/-- The weights `1/((n+1)(n+2))`, for naturals `n` starting at zero, form a probability vector.

Sources: derived here by telescoping for the translated-interval example concerning Corollary 2.6
of Kim, Pass and Schneider, https://doi.org/10.2140/paa.2020.2.581. -/
theorem slabWeight_hasSum : HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * (n + 2))) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).2
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * (i + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      field_simp
      ring
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem lower_transportCost (η : ProbabilityMeasure ℝ) (a r : ℝ) (ha : 0 ≤ a)
    (hr : 2 * r ≤ a) :
    ENNReal.ofReal ((a / 2) ^ 2) * (η : Measure ℝ) (Iic r) ≤ transportCost 2 η (unitSlab a) := by
  refine le_iInf₂ fun π hπ ↦ ?_
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic r
  have hA : MeasurableSet A := measurable_fst measurableSet_Iic
  have hy : ∀ᵐ z ∂(π : Measure (ℝ × ℝ)), a ≤ z.2 := by
    apply ae_of_ae_map (p := fun y : ℝ ↦ a ≤ y) measurable_snd.aemeasurable
    rw [← hπ.2]
    exact (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc).mono fun y h ↦ h.1
  have hm : (π : Measure (ℝ × ℝ)) A = (η : Measure ℝ) (Iic r) := by
    rw [hπ.1, Measure.map_apply measurable_fst measurableSet_Iic]
  calc
    _ = ∫⁻ _ in A, ENNReal.ofReal ((a / 2) ^ 2) ∂(π : Measure (ℝ × ℝ)) := by
      rw [setLIntegral_const, hm]
    _ ≤ ∫⁻ z in A, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (ℝ × ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (π : Measure (ℝ × ℝ))) hA, ae_restrict_of_ae hy]
        with z hz hyz
      have hx : z.1 ≤ r := hz
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) (by norm_num),
        Real.rpow_two, Real.dist_eq, abs_of_nonpos (by linarith : z.1 - z.2 ≤ 0)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- For every candidate probability on real depth, the weighted sum of the squared Wasserstein
costs to the uniform laws on `[n+1,n+2]` is infinite for weights `1/((n+1)(n+2))`. Each input
itself has a bounded Lebesgue density and compact support. Thus the depth term alone rules out
a finite barycenter objective for the associated uniform unit rectangles.

Sources: counterexample derived here to omitting a finite expected squared-distance condition
in Corollary 2.6 of Kim, Pass and Schneider, https://doi.org/10.2140/paa.2020.2.581. -/
theorem unitSlab_energy_eq_top (η : ProbabilityMeasure ℝ) :
    (∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) * (n + 2))) *
      transportCost 2 η (unitSlab (n + 1))) = ∞ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (η : Measure ℝ) (Iic (r : ℝ)) ≠ 0 := by
    by_contra! h
    have hcover : (⋃ r : ℕ, Iic (r : ℝ)) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.mpr ⟨n, hn⟩
    have hz := measure_iUnion_null h
    rw [hcover, measure_univ] at hz
    exact one_ne_zero hz
  let b := (η : Measure ℝ) (Iic (r : ℝ))
  have hb : 0 < ENNReal.ofReal (1 / 8) * b :=
    pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hr)
  by_contra hfin
  have hsmall := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin).eventually_lt_const hb
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop (2 * r)).and hsmall).exists
  have hnr : (2 : ℝ) * r ≤ (n : ℝ) := by exact_mod_cast hn
  have hlow := lower_transportCost η ((n : ℝ) + 1) r (by positivity) (by linarith)
  have hnum : (1 / 8 : ℝ) ≤ (1 / (((n : ℝ) + 1) * (n + 2))) * (((n : ℝ) + 1) / 2) ^ 2 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    field_simp
    <;> nlinarith [sq_nonneg (n : ℝ)]
  apply (not_lt_of_ge ?_) hsmall
  calc
    ENNReal.ofReal (1 / 8) * b ≤ ENNReal.ofReal ((1 / (((n : ℝ) + 1) * (n + 2))) *
        (((n : ℝ) + 1) / 2) ^ 2) * b :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hnum) (zero_le _)
    _ = ENNReal.ofReal (1 / (((n : ℝ) + 1) * (n + 2))) *
        (ENNReal.ofReal ((((n : ℝ) + 1) / 2) ^ 2) * b) := by
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (zero_le _)

end QuadraticTransport
