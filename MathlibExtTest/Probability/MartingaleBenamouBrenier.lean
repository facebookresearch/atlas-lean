/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.MartingaleBenamouBrenier
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open MathlibExt.Probability.MartingaleBenamouBrenier

namespace MathlibExtTest.Probability.MartingaleBenamouBrenier

/-! ## The convex order -/

-- The convex order is reflexive.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) :
    IsConvexOrder μ μ :=
  fun _ _ _ _ ↦ le_rfl

-- A point mass is below every probability measure with that mean (Jensen's inequality): `δ₀`
-- is in convex order below the standard Gaussian measure of the plane.
example : IsConvexOrder (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
    (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro φ hφ _ hφν
  have hcont : ContinuousOn φ Set.univ := hφ.continuousOn isOpen_univ
  have := hφ.map_integral_le hcont isClosed_univ (by simp) IsGaussian.integrable_id
    (by simpa using hφν)
  simp only [id_eq] at this
  rw [integral_id_stdGaussian] at this
  simpa using this

-- Negative: the order is not symmetric. `δ₁` is not below `δ₀`, as the identity is convex.
example : ¬ IsConvexOrder (Measure.dirac (1 : ℝ)) (Measure.dirac 0) := by
  intro h
  have := h id (LinearMap.id.convexOn convex_univ) (integrable_dirac (by simp))
    (integrable_dirac (by simp))
  simp at this
  linarith

-- Negative: a probability measure with a different mean is not above a point mass.
example : ¬ IsConvexOrder (Measure.dirac (0 : ℝ)) (Measure.dirac 1) := by
  intro h
  have := h (fun x ↦ -x) ((-LinearMap.id).convexOn convex_univ) (integrable_dirac (by simp))
    (integrable_dirac (by simp))
  simp at this
  linarith

/-! ## The static problem -/

private theorem integral_sq_proj_stdGaussian (d : ℕ) (i : Fin d) :
    ∫ x, (x i) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have h := variance_dual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) L
  rw [variance_of_integral_eq_zero L.continuous.aemeasurable
    (integral_strongDual_stdGaussian _)] at h
  have hn : ‖L‖ = 1 := by simp [L, innerSL_apply_norm]
  have hL : ∀ x : EuclideanSpace ℝ (Fin d), L x = x i := fun x ↦ by
    simp [L, EuclideanSpace.inner_single_left]
  rw [hn] at h
  simpa [hL] using h

private theorem integrable_sq_proj_stdGaussian (d : ℕ) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hL : ∀ x : EuclideanSpace ℝ (Fin d), L x = x i := fun x ↦ by
    simp [L, EuclideanSpace.inner_single_left]
  have := (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) L 2
    (by simp)).integrable_sq
  simpa [hL] using this

private theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  have hint := integrable_sq_proj_stdGaussian d
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp [integral_sq_proj_stdGaussian]

private theorem weakTransportValue_dirac_stdGaussian (d : ℕ) :
    weakTransportValue (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 2 (by simp)).integrable_norm_pow
      (by norm_num)
  have hnorm : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ρ := fun ρ ↦
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2).aestronglyMeasurable
  apply le_antisymm
  · refine iSup_le fun π ↦ iSup_le fun hπ ↦ iSup_le fun hmean ↦ iSup_le fun hbind ↦ ?_
    have h0 : π 0 = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [← hbind, Measure.dirac_bind π.measurable]
    rw [lintegral_dirac, h0]
    refine iSup_le fun q ↦ iSup_le fun hq ↦ ?_
    obtain ⟨hqp, h1, h2⟩ := hq
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hI1 : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1‖ ^ 2) q :=
      (integrable_map_measure (hnorm _) measurable_fst.aemeasurable).1 (by rw [h1]; exact hsq)
    have hI2 : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2) q :=
      (integrable_map_measure (hnorm _) measurable_snd.aemeasurable).1 (by rw [h2]; exact hsq)
    have hE1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.1‖ ^ 2 ∂q = d :=
      calc ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.1‖ ^ 2 ∂q
          = ∫ x, ‖x‖ ^ 2 ∂(q.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable (hnorm _)).symm
        _ = d := by rw [h1, integral_norm_sq_stdGaussian]
    have hE2 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 ∂q = d :=
      calc ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 ∂q
          = ∫ x, ‖x‖ ^ 2 ∂(q.map Prod.snd) :=
            (integral_map measurable_snd.aemeasurable (hnorm _)).symm
        _ = d := by rw [h2, integral_norm_sq_stdGaussian]
    by_cases hint : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.1 p.2) q
    · calc ∫ p, inner ℝ p.1 p.2 ∂q
          ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 ∂q := by
            refine integral_mono hint ((hI1.add hI2).div_const 2) fun p ↦ ?_
            have := real_inner_le_norm p.1 p.2
            nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
        _ = d := by
            rw [integral_div, integral_add hI1 hI2, hE1, hE2]
            ring
    · rw [integral_undef hint]
      positivity
  · have hdiag : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (x, x) :=
      measurable_id.prodMk measurable_id
    refine le_iSup_of_le (Kernel.const _ (stdGaussian (EuclideanSpace ℝ (Fin d))))
      (le_iSup_of_le inferInstance (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_)))
    · rw [ae_dirac_eq, Filter.eventually_pure]
      simp [integral_id_stdGaussian, IsGaussian.integrable_id]
    · rw [Measure.dirac_bind (Kernel.measurable _) 0, Kernel.const_apply]
    · rw [lintegral_dirac, Kernel.const_apply]
      have hp : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
          fun x ↦ (x, x)) := inferInstance
      refine le_iSup_of_le ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun x ↦ (x, x))
        (le_iSup_of_le ⟨hp, ?_, ?_⟩ ?_)
      · rw [Measure.map_map measurable_fst hdiag]
        exact Measure.map_id
      · rw [Measure.map_map measurable_snd hdiag]
        exact Measure.map_id
      · rw [integral_map hdiag.aemeasurable (by fun_prop)]
        simp only [real_inner_self_eq_norm_sq, integral_norm_sq_stdGaussian]
        rw [ENNReal.ofReal_natCast]


/-! ## The dynamic problem: the Bass martingale from `δ₀` to the standard Gaussian -/

private theorem exists_filteredBrownian :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (hW : ∀ t, Measurable (W t)),
      (∀ ω, Continuous fun t ↦ W t ω) ∧ IsProbabilityMeasure P ∧ IsBrownianReal W P ∧
      IsFBrownianMotion P (Filtration.natural W fun t ↦ (hW t).stronglyMeasurable)
        (fun _ : Fin 1 ↦ W) := by
  obtain ⟨P, hB⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hWm, hWc, -, hW⟩ := hB.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  refine ⟨P, W, hWm, hWc, this, hW, fun _ ↦ hW, fun _ t ↦ measurable_iff_comap_le.2
      (le_iSup₂ (f := fun j (_ : j ≤ t) ↦ MeasurableSpace.comap (W j) inferInstance) t le_rfl), ?_,
    iIndepFun.of_subsingleton⟩
  intro s t hst
  have hind : Indep (MeasurableSpace.comap (fun ω u ↦ W (s + u) ω - W s ω) inferInstance)
      (MeasurableSpace.comap (fun ω (u : Set.Iic s) ↦ W u ω) inferInstance) P :=
    hW.toIsPreBrownianReal.indepFun_shift s
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · refine iSup₂_le fun j hj ↦ ?_
    have : W j = (fun f : Set.Iic s → ℝ ↦ f ⟨j, hj⟩) ∘ (fun ω (u : Set.Iic s) ↦ W u ω) := rfl
    show MeasurableSpace.comap (W j) inferInstance ≤ _
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · have : (fun ω (_ : Fin 1) ↦ W t ω - W s ω) =
        (fun f : ℝ≥0 → ℝ ↦ fun _ : Fin 1 ↦ f (t - s)) ∘ (fun ω u ↦ W (s + u) ω - W s ω) := by
      ext ω j
      simp [add_tsub_cancel_of_le hst]
    rw [this, ← MeasurableSpace.comap_comp]
    have hg : Measurable (fun f : ℝ≥0 → ℝ ↦ fun _ : Fin 1 ↦ f (t - s)) :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_apply (t - s)
    exact MeasurableSpace.comap_mono hg.comap_le


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem martingale_min [IsFiniteMeasure P] {X : ℝ≥0 → Ω → E} (hX : Martingale X F P)
    (T : ℝ≥0) :
    Martingale (fun t ↦ X (min t T)) F P := by
  refine ⟨fun t ↦ ((hX.1 (min t T)).mono (F.mono (min_le_left t T))), fun s t hst ↦ ?_⟩
  by_cases hsT : s ≤ T
  · have h : min s T = s := min_eq_left hsT
    simp only [h]
    exact hX.condExp_ae_eq (le_min hst hsT)
  · have hT : T ≤ s := (not_le.1 hsT).le
    have h1 : min s T = T := min_eq_right hT
    have h2 : min t T = T := min_eq_right (hT.trans hst)
    simp only [h1, h2]
    rw [condExp_of_stronglyMeasurable (F.le s)
      ((hX.1 T).mono (F.mono hT)) (hX.integrable T)]

private theorem martingale_clm {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X F P)
    (L : ℝ →L[ℝ] E) : Martingale (fun t ω ↦ L (X t ω)) F P := by
  refine ⟨fun t ↦ L.continuous.comp_stronglyMeasurable (hX.1 t), fun s t hst ↦ ?_⟩
  have h1 := L.comp_condExp_comm (m := (F s : MeasurableSpace Ω)) (hX.integrable t)
  filter_upwards [h1, hX.condExp_ae_eq hst] with ω h1 h2
  have h3 : P[fun ω ↦ L (X t ω) | F s] ω = L (P[X t | F s] ω) := h1.symm
  rw [h3, h2]


-- the coordinate embedding of `ℝ` into the Euclidean line
private noncomputable def emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)

private theorem emb_apply (x : ℝ) : emb x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by
  ext i
  fin_cases i
  simp [emb]

private theorem stdGaussian_one :
    stdGaussian (EuclideanSpace ℝ (Fin 1)) = (gaussianReal 0 1).map emb := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin 1) ℝ)]
  have hfun : (fun x : Fin 1 → ℝ ↦ ∑ i, x i • (EuclideanSpace.basisFun (Fin 1) ℝ) i) =
      emb ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext x
    rw [Function.comp_apply, emb_apply]
    ext i
    fin_cases i
    simp
  have hmp := measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)
  rw [hfun, ← Measure.map_map emb.continuous.measurable (MeasurableEquiv.measurable _)]
  exact congrArg (Measure.map emb) hmp.map_eq

private theorem bass_feasible :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (B : Fin 1 → ℝ≥0 → (ℝ≥0 → ℝ) → ℝ)
      (σ : ℝ≥0 → (ℝ≥0 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (M₀ : (ℝ≥0 → ℝ) → EuclideanSpace ℝ (Fin 1)),
      IsMBBFeasible (Measure.dirac 0) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P F B σ M₀ ∧
        mbbCost P σ = 1 := by
  obtain ⟨P, W, hW, hWc, hP, hBr, hF⟩ := exists_filteredBrownian
  have hL2 : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖(1 : ℝ)‖ₑ ^ 2) ∂P ≠ ∞ := by
    intro t
    simp [Real.volume_Ioc]
  set F := Filtration.natural W fun t ↦ (hW t).stronglyMeasurable with hFdef
  have hproc : ∀ t, mbbProcess P F (fun _ : Fin 1 ↦ W) (fun _ _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t =
      fun ω ↦ emb (itoIntegral P F W (fun _ _ ↦ (1 : ℝ)) t ω) := by
    intro t
    funext ω
    rw [emb_apply]
    ext i
    simp [mbbProcess]
  refine ⟨P, F, fun _ ↦ W, fun _ _ ↦ Matrix.of fun _ _ ↦ 1, fun _ ↦ 0,
    ⟨hP, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact @measurable_const (EuclideanSpace ℝ (Fin 1)) (ℝ≥0 → ℝ) _ (F 0) 0
  · intro i j
    exact isProgressive_const _ (1 : ℝ)
  · intro i j
    simp
  · have hX : Martingale (itoIntegral P F W (fun _ _ ↦ (1 : ℝ))) F P :=
      martingale_itoIntegral_of_isProgressive hBr.toIsPreBrownianReal (hF.adapted 0)
        (hF.indep_increment_apply 0) (isProgressive_const F 1) hL2
    have := martingale_clm (martingale_min hX 1) emb
    simpa only [hproc] using this
  · simp [Measure.map_const]
  · rw [hproc 1]
    have h0 := hBr.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have h1 := itoIntegral_deterministic_eq hBr (hF.adapted 0) (hF.indep_increment_apply 0)
      (g := fun _ ↦ (1 : ℝ)) contDiff_const 1
    have h2 : (fun ω ↦ emb (itoIntegral P F W (fun _ _ ↦ (1 : ℝ)) 1 ω)) =ᵐ[P]
        fun ω ↦ emb (W 1 ω) := by
      filter_upwards [h0, h1] with ω hω0 hω1
      simp [hω1, hω0]
    rw [Measure.map_congr h2, stdGaussian_one,
      show (fun ω ↦ emb (W 1 ω)) = emb ∘ W 1 from rfl,
      ← Measure.map_map emb.continuous.measurable (hW 1), (hBr.hasLaw_eval 1).map_eq]
  · simp [mbbCost, Matrix.trace]

private theorem one_le_value :
    (1 : EReal) ≤ martingaleBenamouBrenierValue.{0} (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨P, F, B, σ, M₀, hfeas, hcost⟩ := bass_feasible
  refine le_sSup ⟨_, inferInstance, P, F, B, σ, M₀, hfeas, ?_⟩
  rw [hcost]
  simp



/-! ## The Bass martingale is optimal -/

private theorem cost_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {B : Fin 1 → ℝ≥0 → Ω → ℝ}
    {σ : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ} {M₀ : Ω → EuclideanSpace ℝ (Fin 1)}
    (h : IsMBBFeasible (Measure.dirac 0) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P F B σ M₀) :
    mbbCost P σ ≤ 1 := by
  have hP := h.isProbabilityMeasure
  have hM₀ : Measurable M₀ := h.initial_measurable.mono (F.le 0) le_rfl
  have hM₀0 : M₀ =ᵐ[P] fun _ ↦ 0 := by
    have : ∀ᵐ x ∂(P.map M₀), x = 0 := by
      rw [h.law_initial]
      exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact (ae_of_ae_map hM₀.aemeasurable this)
  have hprog : IsProgressive F (fun u ω ↦ σ u ω 0 0) := h.progressive 0 0
  have hB := h.brownian
  have hiso := lintegral_itoIntegral_sq_of_isProgressive (hB.brownian 0).toIsPreBrownianReal
    (hB.adapted 0) (hB.indep_increment_apply 0) hprog 1 (by simpa using h.square_integrable 0 0)
  have hM1 : ∀ᵐ ω ∂P, mbbProcess P F B σ M₀ 1 ω 0 =
      itoIntegral P F (B 0) (fun u ω ↦ σ u ω 0 0) 1 ω := by
    filter_upwards [hM₀0] with ω hω
    simp [mbbProcess, hω]
  have hlaw : ∫⁻ ω, ‖mbbProcess P F B σ M₀ 1 ω 0‖ₑ ^ 2 ∂P = 1 := by
    have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x 0‖ₑ ^ 2 := by fun_prop
    have hm1 : AEMeasurable (mbbProcess P F B σ M₀ 1) P := by
      have := h.martingale.integrable 1
      simpa using this.aemeasurable
    calc ∫⁻ ω, ‖mbbProcess P F B σ M₀ 1 ω 0‖ₑ ^ 2 ∂P
        = ∫⁻ x, ‖x 0‖ₑ ^ 2 ∂(P.map (mbbProcess P F B σ M₀ 1)) :=
          (lintegral_map' hmeas.aemeasurable hm1).symm
      _ = ∫⁻ x, ‖x 0‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
          rw [h.law_terminal]
      _ = 1 := by
          have hint := integrable_sq_proj_stdGaussian 1 0
          have h2 := integral_sq_proj_stdGaussian 1 0
          have : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x 0‖ₑ ^ 2 = ENNReal.ofReal ((x 0) ^ 2) := by
            intro x
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
              sq_abs]
          simp_rw [this]
          rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall
            fun x ↦ sq_nonneg _), h2]
          simp
  -- the second moment of the volatility
  have hsq : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖σ u.toNNReal ω 0 0‖ₑ ^ 2) ∂P = 1 := by
    have e : ∫⁻ ω, ‖mbbProcess P F B σ M₀ 1 ω 0‖ₑ ^ 2 ∂P =
        ∫⁻ ω, ‖itoIntegral P F (B 0) (fun u ω ↦ σ u ω 0 0) 1 ω‖ₑ ^ 2 ∂P :=
      lintegral_congr_ae (hM1.mono fun ω hω ↦ by simp only [hω])
    rw [← hlaw, e, hiso]
    simp
  -- the product measure and the integrand
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hmeas : Measurable fun p : ℝ × Ω ↦ σ p.1.toNNReal p.2 0 0 :=
    IsProgressive.measurable_toNNReal hprog
  have hL2 : ∫⁻ p, ‖σ p.1.toNNReal p.2 0 0‖ₑ ^ 2 ∂(ν.prod P) = 1 := by
    rw [lintegral_prod_symm _ ((hmeas.eNorm.pow_const 2).aemeasurable)]
    exact hsq
  have hint2 : Integrable (fun p : ℝ × Ω ↦ (σ p.1.toNNReal p.2 0 0) ^ 2) (ν.prod P) := by
    refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [eNorm_pow]
    rw [hL2]
    exact ENNReal.one_lt_top
  have hint1 : Integrable (fun p : ℝ × Ω ↦ σ p.1.toNNReal p.2 0 0) (ν.prod P) := by
    refine Integrable.mono' (hint2.add (integrable_const (1 : ℝ))) hmeas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|σ p.1.toNNReal p.2 0 0| - 1), sq_abs (σ p.1.toNNReal p.2 0 0),
      abs_nonneg (σ p.1.toNNReal p.2 0 0)]
  have h3 : ∫ p : ℝ × Ω, (σ p.1.toNNReal p.2 0 0) ^ 2 ∂(ν.prod P) = 1 := by
    have e := ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun p ↦ sq_nonneg _)
    have e2 : ∀ x : ℝ, ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := fun x ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    simp_rw [e2] at e
    rw [hL2] at e
    exact ENNReal.ofReal_eq_one.1 e
  have hcost : mbbCost P σ = ∫ p : ℝ × Ω, σ p.1.toNNReal p.2 0 0 ∂(ν.prod P) := by
    rw [integral_prod_symm _ hint1, mbbCost]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [hν, Matrix.trace]
  rw [hcost]
  calc ∫ p : ℝ × Ω, σ p.1.toNNReal p.2 0 0 ∂(ν.prod P)
      ≤ ∫ p : ℝ × Ω, ((σ p.1.toNNReal p.2 0 0) ^ 2 + 1) / 2 ∂(ν.prod P) := by
        refine integral_mono hint1 ((hint2.add (integrable_const (1 : ℝ))).div_const 2) fun p ↦ ?_
        simp only
        nlinarith [sq_nonneg (σ p.1.toNNReal p.2 0 0 - 1)]
    _ = 1 := by
        rw [integral_div, integral_add hint2 (integrable_const _), h3]
        simp

/-- The value of the problem from `δ₀` to `γ¹` is `1`: the cost of a feasible point is at most
`E ∫₀¹ σ dt ≤ (E ∫₀¹ σ² dt)^{1/2} = (E M₁²)^{1/2} = 1`, by Cauchy–Schwarz and the Itô isometry. -/
private theorem value_eq_one :
    martingaleBenamouBrenierValue.{0} (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 := by
  refine le_antisymm (sSup_le ?_) one_le_value
  rintro c ⟨Ω, mΩ, P, F, B, σ, M₀, hfeas, rfl⟩
  have := EReal.coe_le_coe_iff.2 (cost_le_one hfeas)
  simpa using this

-- The Bass martingale is a stretched Brownian motion from `δ₀` to `γ¹`.
private theorem bass_isStretched :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
      (B : Fin 1 → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ)
      (M₀ : Ω → EuclideanSpace ℝ (Fin 1)),
      IsStretchedBrownianMotion.{0} (Measure.dirac 0) (stdGaussian (EuclideanSpace ℝ (Fin 1)))
        P F B σ M₀ := by
  obtain ⟨P, F, B, σ, M₀, hfeas, hcost⟩ := bass_feasible
  exact ⟨_, _, P, F, B, σ, M₀, hfeas, by rw [hcost, value_eq_one]; simp⟩

-- The martingale displacement interpolation from `δ₀` to `γ¹` starts at `δ₀` and ends at `γ¹`.
example : IsMartingaleDisplacementInterpolation.{0} (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
    (stdGaussian (EuclideanSpace ℝ (Fin 1))) 1 (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨Ω, mΩ, P, F, B, σ, M₀, hs⟩ := bass_isStretched
  exact ⟨le_rfl, Ω, mΩ, P, F, B, σ, M₀, hs, hs.1.law_terminal⟩

example : IsMartingaleDisplacementInterpolation.{0} (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
    (stdGaussian (EuclideanSpace ℝ (Fin 1))) 0 (Measure.dirac 0) := by
  obtain ⟨Ω, mΩ, P, F, B, σ, M₀, hs⟩ := bass_isStretched
  refine ⟨zero_le_one, Ω, mΩ, P, F, B, σ, M₀, hs, ?_⟩
  have hP := hs.1.isProbabilityMeasure
  rw [Measure.map_congr hs.1.mbbProcess_zero_ae, hs.1.law_initial]

/-! ## The standard stretched Brownian motion: the Brownian motion itself -/

private theorem hasGradientAt_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul ((1 : ℝ) / 2)
  have hf : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) =
      fun y ↦ ((1 : ℝ) / 2) • ‖y‖ ^ 2 := by
    ext y; simp [div_eq_inv_mul]
  rw [hf]
  convert h using 1
  ext y
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private theorem martingale_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hBr : IsBrownianReal W P)
    (hadapt : ∀ t, Measurable[F t] (W t))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P) :
    Martingale W F P := by
  refine ⟨fun t ↦ (hadapt t).stronglyMeasurable, fun s t hst ↦ ?_⟩
  have hint : ∀ u, Integrable (W u) P := fun u ↦
    (hBr.isGaussianProcess.hasGaussianLaw_eval u).integrable
  have hmeas : ∀ u, Measurable (W u) := fun u ↦ (hadapt u).mono (F.le u) le_rfl
  have hsub : Integrable (fun ω ↦ W t ω - W s ω) P := (hint t).sub (hint s)
  have hWs : StronglyMeasurable[F s] (W s) := (hadapt s).stronglyMeasurable
  have hdec : W t = fun ω ↦ W s ω + (W t ω - W s ω) := by ext ω; ring
  have e1 : P[(fun ω ↦ W s ω + (W t ω - W s ω)) | F s] =ᵐ[P]
      fun ω ↦ P[W s | F s] ω + P[fun ω ↦ W t ω - W s ω | F s] ω :=
    condExp_add (hint s) hsub _
  have e2 : P[W s | F s] = W s := condExp_of_stronglyMeasurable (F.le s) hWs (hint s)
  have hle : MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance ≤ mΩ :=
    ((hmeas t).sub (hmeas s)).comap_le
  have e3 : P[fun ω ↦ W t ω - W s ω | F s] =ᵐ[P] fun _ ↦ P[fun ω ↦ W t ω - W s ω] :=
    condExp_indep_eq hle (F.le s) (comap_measurable _).stronglyMeasurable (hind s t hst)
  have e4 : P[fun ω ↦ W t ω - W s ω] = 0 := by
    rw [integral_sub (hint t) (hint s), hBr.integral_eval, hBr.integral_eval, sub_zero]
  filter_upwards [e1, e3] with ω h1 h3
  rw [hdec]
  simp only [h1, e2, h3, e4, add_zero]


private theorem bass_isStandard :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (M : ℝ≥0 → (ℝ≥0 → ℝ) → EuclideanSpace ℝ (Fin 1)),
      IsStandardStretchedBrownianMotion (Measure.dirac 0)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) P F M := by
  obtain ⟨P, W, hW, hWc, hP, hBr, hF⟩ := exists_filteredBrownian
  set F := Filtration.natural W fun t ↦ (hW t).stronglyMeasurable with hFdef
  have hmart : Martingale W F P := martingale_brownian hBr (hF.adapted 0)
    (hF.indep_increment_apply 0)
  have h0 := hBr.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) = id :=
    funext fun x ↦ (hasGradientAt_half_norm_sq x).gradient
  have hint : Integrable (W 1) P := hmart.integrable 1
  have hfun : (fun ω ↦ id ((fun _ : (ℝ≥0 → ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 1))) ω +
      WithLp.toLp 2 fun _ : Fin 1 ↦ W 1 ω)) = fun ω ↦ emb (W 1 ω) := by
    funext ω
    rw [emb_apply]
    simp
  refine ⟨P, F, fun t ω ↦ emb (W t ω), hP, fun ω ↦ (emb.continuous.comp (hWc ω)).continuousOn,
    martingale_clm (martingale_min hmart 1) emb, ?_, Measure.dirac 0, inferInstance,
    fun y ↦ ‖y‖ ^ 2 / 2, ?_, ?_, fun _ ↦ W, fun _ ↦ 0, hF, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_congr (h0.mono fun ω hω ↦ by simp [hω])
      (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))]
    simp [Measure.map_const]
  · have h2 := (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin 1))).pow
      (fun _ _ ↦ norm_nonneg _) 2
    have := h2.smul (c := (1 : ℝ) / 2) (by norm_num)
    simpa [div_eq_inv_mul] using this
  · rw [hgrad]
    simp
  · exact @measurable_const (EuclideanSpace ℝ (Fin 1)) (ℝ≥0 → ℝ) _ (F 0) 0
  · simp [Measure.map_const]
  · rw [hgrad, hfun]
    exact emb.integrable_comp hint
  · intro t ht
    rw [hgrad, hfun]
    have h1 := emb.comp_condExp_comm (m := (F t : MeasurableSpace (ℝ≥0 → ℝ))) hint
    filter_upwards [h1, hmart.condExp_ae_eq ht] with ω h1 h2
    have h3 : P[fun ω ↦ emb (W 1 ω) | F t] ω = emb (P[W 1 | F t] ω) := h1.symm
    rw [h3, h2]

-- The Bass martingale is feasible, so its convex order follows from the general lemma too.
example : IsConvexOrder (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
    (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨P, F, B, σ, M₀, hfeas, -⟩ := bass_feasible
  exact hfeas.isConvexOrder

-- Negative: no point is feasible from `δ₁` to `δ₀`, so the value of the problem is `⊥`.
example : martingaleBenamouBrenierValue.{0}
    (Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (Measure.dirac 0) = ⊥ := by
  refine sSup_eq_bot.2 fun c ⟨Ω, mΩ, P, F, B, σ, M₀, hfeas, hc⟩ ↦ ?_
  exfalso
  have hconv : ConvexOn ℝ Set.univ fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap.convexOn
      convex_univ
  have h := hfeas.isConvexOrder (fun x ↦ x 0) hconv (integrable_dirac (by simp))
    (integrable_dirac (by simp))
  simp at h
  linarith

end MathlibExtTest.Probability.MartingaleBenamouBrenier
