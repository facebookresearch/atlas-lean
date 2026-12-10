/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Variance of a stopped sum with bounded count

Finite collective model: for i.i.d. `MemLp`-2 severities independent of the
bounded count `N`, the variance of the stopped sum splits into `E[N] * Var[X]`
plus `Var[N] * (E[X]) ^ 2`.
-/
open MeasureTheory ProbabilityTheory
namespace MathlibExt.Probability.Finance.FiniteCollectiveVariance
private theorem variance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (h : f =ᵐ[μ] g) :
    ProbabilityTheory.variance f μ = ProbabilityTheory.variance g μ :=
  ProbabilityTheory.variance_congr h
private theorem indepFun_integral_mul_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G H : Ω → ℝ} (h : ProbabilityTheory.IndepFun G H μ)
    (hG : AEStronglyMeasurable G μ) (hH : AEStronglyMeasurable H μ) :
    ∫ ω, G ω * H ω ∂μ = (∫ ω, G ω ∂μ) * ∫ ω, H ω ∂μ :=
  ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral h hG hH
private theorem indepFun_N_bridge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hindepN : ProbabilityTheory.Indep (MeasurableSpace.comap N inferInstance)
      (⨆ i, MeasurableSpace.comap (X i) inferInstance) μ)
    (G : Ω → ℝ) (φ : ℕ → ℝ)
    (hG : @Measurable Ω ℝ (⨆ i, MeasurableSpace.comap (X i) inferInstance) inferInstance G)
    (hφ : Measurable φ) :
    ProbabilityTheory.IndepFun G (φ ∘ N) μ := by
  have hsym : ProbabilityTheory.Indep
      (⨆ i, MeasurableSpace.comap (X i) inferInstance)
      (MeasurableSpace.comap N inferInstance) μ :=
    hindepN.symm
  have hleG : MeasurableSpace.comap G inferInstance ≤
      (⨆ i, MeasurableSpace.comap (X i) inferInstance) :=
    hG.comap_le
  have hleN : MeasurableSpace.comap (φ ∘ N) inferInstance ≤
      MeasurableSpace.comap N inferInstance :=
    MeasurableSpace.comap_le_comap_of_eq_comp φ hφ rfl
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.Kernel.indep_of_indep_of_le hsym hleG hleN
/-- If the count `N` is independent of `⨆ i, comap (X i)`, `G` is measurable for that
σ-algebra and a.e. strongly measurable for `μ`, `N` is measurable and `φ : ℕ → ℝ` is
measurable, then `∫ G * φ (N) = (∫ G) * ∫ φ (N)`. -/
private theorem integral_mul_comp_N_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hindepN : ProbabilityTheory.Indep (MeasurableSpace.comap N inferInstance)
      (⨆ i, MeasurableSpace.comap (X i) inferInstance) μ)
    (hN : Measurable N) (G : Ω → ℝ) (φ : ℕ → ℝ)
    (hG : @Measurable Ω ℝ (⨆ i, MeasurableSpace.comap (X i) inferInstance) inferInstance G)
    (hφ : Measurable φ) (hGm : AEStronglyMeasurable G μ) :
    ∫ ω, G ω * φ (N ω) ∂μ = (∫ ω, G ω ∂μ) * ∫ ω, φ (N ω) ∂μ :=
  indepFun_integral_mul_eq (indepFun_N_bridge μ N X hindepN G φ hG hφ) hGm
    (hφ.comp hN).aestronglyMeasurable
/-- Variance of a stopped sum with bounded count (finite collective model). -/
theorem variance_stopped_sum_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℕ) (hN : Measurable N)
    (nmax : ℕ) (hNb : ∀ᵐ ω ∂μ, N ω ≤ nmax) (X : ℕ → Ω → ℝ)
    (hX2 : ∀ i, MemLp (X i) 2 μ) (hmeas : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hindepX : iIndepFun X μ)
    (hindepN : ProbabilityTheory.Indep (MeasurableSpace.comap N inferInstance)
      (⨆ i, MeasurableSpace.comap (X i) inferInstance) μ) :
    ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) μ =
      (∫ ω, (N ω : ℝ) ∂μ) * ProbabilityTheory.variance (X 0) μ +
        ProbabilityTheory.variance (fun ω => (N ω : ℝ)) μ *
          (∫ ω, X 0 ω ∂μ) ^ 2 := by
  have hφmeas : ∀ i : ℕ, Measurable (fun n : ℕ => if i < n then (1 : ℝ) else (0 : ℝ)) := by
    intro i
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const measurable_id'
  have ha_meas : ∀ i : ℕ, Measurable (fun ω => if i < N ω then (1 : ℝ) else (0 : ℝ)) := by
    intro i
    exact (hφmeas i).comp hN
  have hY_meas : ∀ i : ℕ,
      Measurable (fun ω => X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) :=
    fun i => (hmeas i).mul (ha_meas i)
  have hA_meas : Measurable
      (fun ω => ∑ i ∈ Finset.range nmax, (if i < N ω then (1 : ℝ) else (0 : ℝ))) :=
    Finset.measurable_sum _ (fun i _ => ha_meas i)
  have hXX_meas : ∀ i j : ℕ, Measurable (fun ω => X i ω * X j ω) :=
    fun i j => (hmeas i).mul (hmeas j)
  have hrange : ∀ᵐ ω ∂μ, Finset.range (N ω) ⊆ Finset.range nmax := by
    filter_upwards [hNb] with ω hω
    exact Finset.range_subset_range.mpr hω
  have hA_N : (fun ω => ∑ i ∈ Finset.range nmax, (if i < N ω then (1 : ℝ) else (0 : ℝ))) =ᵐ[μ]
      (fun ω => (N ω : ℝ)) := by
    filter_upwards [hrange] with ω hsub
    show (∑ i ∈ Finset.range nmax, (if i < N ω then (1 : ℝ) else (0 : ℝ))) = (N ω : ℝ)
    have hz : ∀ x ∈ Finset.range nmax, x ∉ Finset.range (N ω) →
        (if x < N ω then (1 : ℝ) else (0 : ℝ)) = 0 :=
      fun x _ hx => ite_eq_right (fun hlt => hx (Finset.mem_range.mpr hlt))
    have hcongr : ∑ i ∈ Finset.range (N ω), (if i < N ω then (1 : ℝ) else (0 : ℝ))
        = ∑ i ∈ Finset.range (N ω), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact ite_eq_left (Finset.mem_range.mp hi)
    have hcard : ∑ i ∈ Finset.range (N ω), (1 : ℝ) = (N ω : ℝ) := by simp
    calc (∑ i ∈ Finset.range nmax, (if i < N ω then (1 : ℝ) else (0 : ℝ)))
        = ∑ i ∈ Finset.range (N ω), (if i < N ω then (1 : ℝ) else (0 : ℝ)) :=
          (Finset.sum_subset hsub hz).symm
      _ = ∑ i ∈ Finset.range (N ω), (1 : ℝ) := hcongr
      _ = (N ω : ℝ) := hcard
  have hF_S : (fun ω => ∑ i ∈ Finset.range nmax,
      X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) =ᵐ[μ]
      (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) := by
    filter_upwards [hrange] with ω hsub
    show (∑ i ∈ Finset.range nmax, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ)))
      = ∑ i ∈ Finset.range (N ω), X i ω
    have hYif : ∀ k : ℕ, X k ω * (if k < N ω then (1 : ℝ) else (0 : ℝ))
        = (if k < N ω then X k ω else (0 : ℝ)) := by
      intro k
      by_cases hk : k < N ω <;> simp [hk]
    have hz : ∀ x ∈ Finset.range nmax, x ∉ Finset.range (N ω) →
        X x ω * (if x < N ω then (1 : ℝ) else (0 : ℝ)) = 0 := by
      intro x _ hx
      rw [hYif x, ite_eq_right (fun hlt => hx (Finset.mem_range.mpr hlt))]
    rw [← Finset.sum_subset hsub hz]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hYif i, ite_eq_left (Finset.mem_range.mp hi)]
  have ha_top : ∀ i : ℕ, MemLp (fun ω => if i < N ω then (1 : ℝ) else (0 : ℝ)) ⊤ μ := by
    intro i
    have hbdd : ∀ᵐ ω ∂μ, ‖(if i < N ω then (1 : ℝ) else (0 : ℝ))‖ ≤ 1 := by
      apply Filter.Eventually.of_forall
      intro ω
      by_cases h : i < N ω <;> simp [h]
    exact MemLp.of_bound (ha_meas i).aestronglyMeasurable 1 hbdd
  have hYmem : ∀ i : ℕ,
      MemLp (fun ω => X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) 2 μ :=
    fun i => MemLp.mul (hX2 i) (ha_top i)
  have ha2 : ∀ i : ℕ, MemLp (fun ω => if i < N ω then (1 : ℝ) else (0 : ℝ)) 2 μ :=
    fun i => (ha_top i).mono_exponent le_top
  have haint : ∀ i : ℕ, Integrable (fun ω => if i < N ω then (1 : ℝ) else (0 : ℝ)) μ :=
    fun i => (ha_top i).integrable le_top
  have hmean : ∀ i : ℕ, ∫ ω, X i ω ∂μ = ∫ ω, X 0 ω ∂μ :=
    fun i => (hident i).integral_eq
  have hsq : ∀ i : ℕ, ∫ ω, (X i ω) ^ 2 ∂μ = ∫ ω, (X 0 ω) ^ 2 ∂μ := by
    intro i
    have hφ : Measurable (fun x : ℝ => x ^ 2) := measurable_id'.pow_const 2
    exact ((hident i).comp hφ).integral_eq
  have hVarX0 : ProbabilityTheory.variance (X 0) μ
      = ∫ ω, (X 0 ω) ^ 2 ∂μ - (∫ ω, X 0 ω ∂μ) ^ 2 :=
    ProbabilityTheory.variance_eq_sub (hX2 0)
  have hpair : ∀ i j : ℕ, i ≠ j → ProbabilityTheory.IndepFun (X i) (X j) μ :=
    fun i j hij => hindepX.indepFun hij
  have hXsup : ∀ i : ℕ, @Measurable Ω ℝ (⨆ k, MeasurableSpace.comap (X k) inferInstance)
      inferInstance (X i) :=
    fun i => measurable_iff_comap_le.mpr
      (le_iSup (fun k => MeasurableSpace.comap (X k) inferInstance) i)
  have hYint_eq : ∀ i : ℕ, ∫ ω, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ
      = (∫ ω, X 0 ω ∂μ) * ∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ := by
    intro i
    rw [← hmean i]
    exact integral_mul_comp_N_eq μ N X hindepN hN (X i)
      (fun n : ℕ => if i < n then (1 : ℝ) else (0 : ℝ)) (hXsup i) (hφmeas i)
      (hmeas i).aestronglyMeasurable
  have hYYint_eq : ∀ i j : ℕ, ∫ ω, (X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) *
      (X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ))) ∂μ
      = (∫ ω, X i ω * X j ω ∂μ) * ∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
        (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ := by
    intro i j
    have hfact := integral_mul_comp_N_eq μ N X hindepN hN (fun ω => X i ω * X j ω)
      (fun n : ℕ => (if i < n then (1 : ℝ) else (0 : ℝ)) * (if j < n then (1 : ℝ) else (0 : ℝ)))
      ((hXsup i).mul (hXsup j)) ((hφmeas i).mul (hφmeas j)) (hXX_meas i j).aestronglyMeasurable
    refine Eq.trans (integral_congr_ae ?_) hfact
    apply Filter.Eventually.of_forall
    intro ω
    ring
  have hXX_eq : ∀ i j : ℕ, ∫ ω, X i ω * X j ω ∂μ
      = (∫ ω, X 0 ω ∂μ) ^ 2 + (if i = j then ProbabilityTheory.variance (X 0) μ else 0) := by
    intro i j
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      have c : ∫ ω, X i ω * X j ω ∂μ = ∫ ω, (X j ω) ^ 2 ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        rw [hij]
        ring
      rw [c, hsq j, hVarX0]
      ring
    · rw [ite_eq_right hij]
      have hfact := indepFun_integral_mul_eq (hpair i j hij) (hmeas i).aestronglyMeasurable
        (hmeas j).aestronglyMeasurable
      rw [hmean i, hmean j] at hfact
      rw [hfact]
      ring
  have hAint_eq : ∫ ω, (N ω : ℝ) ∂μ
      = ∑ i ∈ Finset.range nmax, ∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ := by
    have hexpand : ∫ ω, ∑ i ∈ Finset.range nmax, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ
        = ∑ i ∈ Finset.range nmax, ∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ :=
      integral_finsetSum _ (fun i _ => haint i)
    have hcongr : ∫ ω, (N ω : ℝ) ∂μ
        = ∫ ω, ∑ i ∈ Finset.range nmax, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ :=
      integral_congr_ae hA_N.symm
    rw [hcongr, hexpand]
  have hterm : ∀ i j : ℕ, ∫ ω, (X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) *
      (X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ))) ∂μ
      - (∫ ω, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ) *
        (∫ ω, X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
      = (∫ ω, X 0 ω ∂μ) ^ 2 * ((∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
          (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
          - (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ) *
            (∫ ω, (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ))
        + (if i = j then ProbabilityTheory.variance (X 0) μ *
          (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) * (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
          else 0) := by
    intro i j
    rw [hYYint_eq i j, hYint_eq i, hYint_eq j, hXX_eq i j]
    split_ifs with hij <;> ring
  have hsum : ∑ i ∈ Finset.range nmax, ∑ j ∈ Finset.range nmax,
      (∫ ω, (X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) *
        (X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ))) ∂μ
        - (∫ ω, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ) *
          (∫ ω, X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ))
      = (∫ ω, X 0 ω ∂μ) ^ 2 * ProbabilityTheory.variance (fun ω => (N ω : ℝ)) μ
        + ProbabilityTheory.variance (X 0) μ * ∫ ω, (N ω : ℝ) ∂μ := by
    simp only [hterm]
    simp only [Finset.sum_add_distrib]
    have hA : ∑ i ∈ Finset.range nmax, ∑ j ∈ Finset.range nmax,
        (∫ ω, X 0 ω ∂μ) ^ 2 * ((∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
          (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
          - (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ) *
            (∫ ω, (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ))
        = (∫ ω, X 0 ω ∂μ) ^ 2 * ProbabilityTheory.variance (fun ω => (N ω : ℝ)) μ := by
      rw [← variance_congr_ae hA_N, variance_fun_sum' (fun i _ => ha2 i)]
      simp only [← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        (covariance_eq_sub (ha2 i) (ha2 j)).symm))
    have hB : ∑ i ∈ Finset.range nmax, ∑ j ∈ Finset.range nmax,
        (if i = j then ProbabilityTheory.variance (X 0) μ *
          (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) * (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
          else 0)
        = ProbabilityTheory.variance (X 0) μ * ∫ ω, (N ω : ℝ) ∂μ := by
      have hinner : ∀ i ∈ Finset.range nmax, ∑ j ∈ Finset.range nmax,
          (if i = j then ProbabilityTheory.variance (X 0) μ *
            (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
              (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
            else 0)
          = ProbabilityTheory.variance (X 0) μ *
            (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
              (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ) := by
        intro i hi
        have h0 : ∀ b ∈ Finset.range nmax, b ≠ i →
            (if i = b then ProbabilityTheory.variance (X 0) μ *
              (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
                (if b < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
              else (0 : ℝ)) = 0 := by
          intro b _ hb
          exact ite_eq_right (Ne.symm hb)
        have h1 : i ∉ Finset.range nmax →
            (if i = i then ProbabilityTheory.variance (X 0) μ *
              (∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
                (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)
              else (0 : ℝ)) = 0 :=
          fun hi' => absurd hi hi'
        have hsingle := Finset.sum_eq_single i h0 h1
        simpa using hsingle
      refine (Finset.sum_congr rfl hinner).trans ?_
      rw [← Finset.mul_sum]
      congr 1
      have haa : ∀ i : ℕ, ∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) *
          (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ
          = ∫ ω, (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ := by
        intro i
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        by_cases h : i < N ω <;> simp [h]
      simp only [haa]
      exact hAint_eq.symm
    rw [hA, hB]
  have hVarF : ProbabilityTheory.variance
      (fun ω => ∑ i ∈ Finset.range nmax, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) μ
      = ∑ i ∈ Finset.range nmax, ∑ j ∈ Finset.range nmax,
        (∫ ω, (X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) *
          (X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ))) ∂μ
          - (∫ ω, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ) *
            (∫ ω, X j ω * (if j < N ω then (1 : ℝ) else (0 : ℝ)) ∂μ)) := by
    rw [variance_fun_sum' (fun i _ => hYmem i)]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      covariance_eq_sub (hYmem i) (hYmem j)))
  have hmain : ProbabilityTheory.variance
      (fun ω => ∑ i ∈ Finset.range nmax, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) μ
      = (∫ ω, X 0 ω ∂μ) ^ 2 * ProbabilityTheory.variance (fun ω => (N ω : ℝ)) μ
        + ProbabilityTheory.variance (X 0) μ * ∫ ω, (N ω : ℝ) ∂μ := by
    rw [hVarF, hsum]
  have hcongr : ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.range (N ω), X i ω) μ
      = ProbabilityTheory.variance
        (fun ω => ∑ i ∈ Finset.range nmax, X i ω * (if i < N ω then (1 : ℝ) else (0 : ℝ))) μ :=
    variance_congr_ae hF_S.symm
  rw [hcongr, hmain]
  ring
end MathlibExt.Probability.Finance.FiniteCollectiveVariance
