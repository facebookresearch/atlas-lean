/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinMixture

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExtTest.MeasureTheory.OptimalTransport.WassersteinMixture

/-- The Dirac probability measure at a real number. -/
noncomputable abbrev δ (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩

/-- The weights `1/2, 1/2` on `Fin 2`. -/
noncomputable abbrev half : Fin 2 → ℝ≥0 := fun _ ↦ 2⁻¹

theorem sum_half : ∑ i, half i = 1 := by
  rw [Fin.sum_univ_two]
  apply NNReal.eq
  push_cast
  norm_num

/-- The weights `1, 0` on `Fin 2`. -/
abbrev oneZero : Fin 2 → ℝ≥0 := ![1, 0]

theorem sum_oneZero : ∑ i, oneZero i = 1 := by
  simp [Fin.sum_univ_two]

/-- A mixture of a constant family is its common component. -/
example (ν : ProbabilityMeasure ℝ) : mixture half sum_half (fun _ ↦ ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_mixture, ← Finset.sum_smul, sum_half, one_smul]

/-- With the weights `1, 0` the mixture is the first component, whatever the second. -/
example (ν₀ ν₁ : ProbabilityMeasure ℝ) : mixture oneZero sum_oneZero ![ν₀, ν₁] = ν₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [Fin.sum_univ_two]

/-- The bound can be strict. For `ν = (δ_0, δ_1)`, `μ = (δ_1, δ_0)` and the weights `1/2, 1/2`,
both mixtures are `(δ_0 + δ_1)/2`, so the left side is `0`, while each pair of components is at
distance `1`, so the right side is `1/2 · 1 + 1/2 · 1 = 1`. -/
example {p : ℝ} (hp : 1 ≤ p) :
    wasserstein p (mixture half sum_half ![δ 0, δ 1]) (mixture half sum_half ![δ 1, δ 0]) ^ p =
        0 ∧
      ∑ i, (half i : ℝ≥0∞) * wasserstein p (![δ 0, δ 1] i) (![δ 1, δ 0] i) ^ p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have heq : mixture half sum_half ![δ 0, δ 1] = mixture half sum_half ![δ 1, δ 0] := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [toMeasure_mixture, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact add_comm _ _
  refine ⟨?_, ?_⟩
  · rw [heq, wasserstein_self hp0, ENNReal.zero_rpow_of_pos hp0]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [wasserstein_dirac hp0, wasserstein_dirac hp0]
    norm_num [edist_dist, Real.dist_eq, ENNReal.inv_two_add_inv_two]

/-- A lower bound for `W_p ^ p` from supports: if `ν` is carried by `S`, `μ` by `T`, and points of
`S` and `T` are at distance at least `c`, then every coupling of `ν` and `μ` costs at least
`c ^ p`. -/
theorem rpow_le_wasserstein_rpow_of_support {p : ℝ} (hp : 0 < p) {ν μ : ProbabilityMeasure ℝ}
    {S T : Set ℝ} (hνS : (ν : Measure ℝ) Sᶜ = 0) (hμT : (μ : Measure ℝ) Tᶜ = 0) {c : ℝ≥0∞}
    (hc : ∀ x ∈ S, ∀ y ∈ T, c ≤ edist x y) :
    c ^ p ≤ wasserstein p ν μ ^ p := by
  rw [wasserstein_rpow_eq_transportCost hp.ne']
  refine le_iInf₂ fun π hπ ↦ ?_
  have h1 : ∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.1 ∈ S := by
    refine ae_of_ae_map (p := (· ∈ S)) measurable_fst.aemeasurable ?_
    rw [← hπ.1]
    exact ae_iff.2 hνS
  have h2 : ∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z.2 ∈ T := by
    refine ae_of_ae_map (p := (· ∈ T)) measurable_snd.aemeasurable ?_
    rw [← hπ.2]
    exact ae_iff.2 hμT
  calc c ^ p = ∫⁻ _, c ^ p ∂(π : Measure (ℝ × ℝ)) := by simp
    _ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (ℝ × ℝ)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [h1, h2] with z hz1 hz2
      exact ENNReal.rpow_le_rpow (hc _ hz1 _ hz2) hp.le

/-- Points of `{0, 2}` and `{1, 3}` are at distance at least `1`. -/
theorem one_le_edist : ∀ x ∈ ({0, 2} : Set ℝ), ∀ y ∈ ({1, 3} : Set ℝ), 1 ≤ edist x y := by
  rintro x (rfl | rfl) y (rfl | rfl) <;> norm_num [edist_dist, Real.dist_eq, abs_of_neg]

/-- The bound is attained. For `ν = (δ_0, δ_2)`, `μ = (δ_1, δ_3)` and the weights `1/2, 1/2`, the
first item gives `W_p ^ p ≤ 1/2 · 1 + 1/2 · 1 = 1` between the mixtures `(δ_0 + δ_2)/2` and
`(δ_1 + δ_3)/2`; every coupling of these moves all mass by at least `1`, so both sides equal `1`. -/
example {p : ℝ} (hp : 1 ≤ p) :
    wasserstein p (mixture half sum_half ![δ 0, δ 2]) (mixture half sum_half ![δ 1, δ 3]) ^ p =
        1 ∧
      ∑ i, (half i : ℝ≥0∞) * wasserstein p (![δ 0, δ 2] i) (![δ 1, δ 3] i) ^ p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrhs : ∑ i, (half i : ℝ≥0∞) * wasserstein p (![δ 0, δ 2] i) (![δ 1, δ 3] i) ^ p = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [wasserstein_dirac hp0, wasserstein_dirac hp0]
    norm_num [edist_dist, Real.dist_eq, ENNReal.inv_two_add_inv_two]
  refine ⟨le_antisymm ?_ ?_, hrhs⟩
  · exact ((wasserstein_rpow_mixture_and_partition_le.{0} hp).1 half sum_half _ _).trans_eq hrhs
  · rw [← ENNReal.one_rpow p]
    refine rpow_le_wasserstein_rpow_of_support hp0 ?_ ?_ one_le_edist
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]

/-- The uniform probability measure on `Fin 2`, the mixture `(δ_0 + δ_1)/2`. -/
noncomputable abbrev unif : ProbabilityMeasure (Fin 2) :=
  mixture half sum_half fun i ↦ (Measure.dirac i).toProbabilityMeasure

theorem unif_singleton (i : Fin 2) : (unif : Measure (Fin 2)) {i} = 2⁻¹ := by
  rw [unif, toMeasure_mixture]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The partition form on two equally likely outcomes. For the cells `{0}` and `{1}` of `Fin 2`
under the uniform law, `U = (0, 2)` and `V = (1, 3)`, the conditional laws are the Dirac masses at
the values of `U` and `V`, and the second item gives `W_p(Law U, Law V) ^ p ≤ 1/2 · 1 + 1/2 · 1 = 1`.
This is an equality: `Law U = (δ_0 + δ_2)/2` and `Law V = (δ_1 + δ_3)/2` are at `W_p ^ p` cost `1`. -/
example {p : ℝ} (hp : 1 ≤ p) :
    wasserstein p (unif.map (![0, 2] : Fin 2 → ℝ)) (unif.map (![1, 3] : Fin 2 → ℝ)) ^ p = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcond : ∀ i, (unif : Measure (Fin 2))[|{i}] = Measure.dirac i := by
    intro i
    rw [ProbabilityTheory.cond, Measure.restrict_singleton, smul_smul, unif_singleton,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]
  have hlaw : ∀ (f : Fin 2 → ℝ) i,
      (δ (f i) : Measure ℝ) = ((unif : Measure (Fin 2))[|{i}]).map f := by
    intro f i
    rw [hcond, Measure.map_dirac' (measurable_of_finite f)]
    rfl
  refine le_antisymm ?_ ?_
  · refine ((wasserstein_rpow_mixture_and_partition_le hp).2 unif (fun i ↦ {i})
      (fun i ↦ measurableSet_singleton i) ?_ (Set.iUnion_of_singleton _) ?_
      (measurable_of_finite _) (measurable_of_finite _) (fun i ↦ δ (![0, 2] i))
      (fun i ↦ δ (![1, 3] i)) (hlaw ![0, 2]) (hlaw ![1, 3])).trans_eq ?_
    · intro i j hij
      simpa [Function.onFun] using hij
    · intro i
      refine pos_iff_ne_zero.2 ((ProbabilityMeasure.null_iff_toMeasure_null _ _).not.2 ?_)
      rw [unif_singleton]
      simp
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [wasserstein_dirac hp0, wasserstein_dirac hp0]
      norm_num [edist_dist, Real.dist_eq, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        unif_singleton, ENNReal.inv_two_add_inv_two]
  · rw [← ENNReal.one_rpow p]
    refine rpow_le_wasserstein_rpow_of_support hp0 ?_ ?_ one_le_edist
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_finite _)
        (by measurability)]
      convert measure_empty (μ := (unif : Measure (Fin 2)))
      ext i
      fin_cases i <;> simp
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_finite _)
        (by measurability)]
      convert measure_empty (μ := (unif : Measure (Fin 2)))
      ext i
      fin_cases i <;> simp

end MathlibExtTest.MeasureTheory.OptimalTransport.WassersteinMixture
