/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tests for the non-local Cahn–Hilliard tumour model with optimal therapy.

* The unit disc `{‖x‖² - 1 < 0}` of `ℝ²` is a bounded connected `C²` domain.
* The models on the disc with Gaussian kernel `J(z) = c e^{-‖z‖²}`, `c = 2e⁴/|Ω|`, double-well
  potential `F(s) = (s² - 1)²/4`, proliferation and therapy weights `P(s) = h(s) = 1/(1 + s²)`,
  `A = B = 1` and any chemotaxis coefficient `0 ≤ χ < 1` satisfy A1–A7, B1 (through
  `J ∈ W^{2,1}_loc`), B2, B3–B4, B7 and C4. Here `a(x) ≥ 2` on the disc, so
  `A F''(s) + B a(x) = 3s² - 1 + a(x) ≥ 1 > χ²` although `F''` is negative near `0`.
* Constant initial data `φ₀ = 1/2`, `σ₀ = 1` are compatible in `H²` (condition (4.12)), in
  `M^{s,p}` (Definition 3.4) and in `M^{5/3,6}` with finite `W^{5/3,6}` norms, so the hypotheses
  of every wanted theorem hold together, with
  bounded controls and a control problem with box bounds `0 ≤ u, v ≤ 1`, weights `1` and zero
  targets satisfying C1–C3.
* The pointwise projection `projectBox` clips to the box, and the structural theorems apply.
-/

open MeasureTheory Set Filter Function Metric
open scoped ENNReal RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open Domains.Biology.CancerGenomics

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

local notation "E2" => EuclideanSpace ℝ (Fin 2)

local notation "disc" => ball (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The defining function `‖x‖² - 1` of the unit disc. -/
noncomputable def discρ (x : E2) : ℝ := ‖x‖ ^ 2 - 1

theorem hasFDerivAt_discρ (x : E2) : HasFDerivAt discρ (2 • innerSL ℝ x) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1

theorem disc_isC2Domain : IsC2Domain disc discρ := by
  refine ⟨(convex_ball (0 : E2) 1).isConnected (nonempty_ball.2 one_pos), isBounded_ball,
    (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [mem_ball, dist_zero_right, Set.mem_ofPred_eq, discρ]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · intro x hx h
    rw [(hasFDerivAt_discρ x).fderiv] at h
    have h1 := congrArg (fun L : E2 →L[ℝ] ℝ => L x) h
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
    simp only [discρ] at hx
    linarith

theorem volume_disc_pos : 0 < (volume disc).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- The scale `c = 2e⁴/|Ω|` of the Gaussian kernel. -/
noncomputable def kscale : ℝ := 2 * Real.exp 4 / (volume disc).toReal

theorem kscale_pos : 0 < kscale := by unfold kscale; have := volume_disc_pos; positivity

/-- The Gaussian kernel `J(z) = c e^{-‖z‖²}`. -/
noncomputable def kernel (z : E2) : ℝ := kscale * Real.exp (-‖z‖ ^ 2)

/-- The gradient `∇J(z) = -2c e^{-‖z‖²} z`. -/
noncomputable def kernelGrad (z : E2) : E2 := (-2 * kscale * Real.exp (-‖z‖ ^ 2)) • z

/-- The Hessian field `v ↦ -2c e^{-‖z‖²} v + 4c e^{-‖z‖²} ⟪z, v⟫ z` of `J`. -/
noncomputable def kernelHess (z v : E2) : E2 :=
  (-2 * kscale * Real.exp (-‖z‖ ^ 2)) • v + (4 * kscale * Real.exp (-‖z‖ ^ 2) * ⟪z, v⟫) • z

theorem hasFDerivAt_negNormSq (z : E2) :
    HasFDerivAt (fun z : E2 => -‖z‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
  (hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg

theorem hasFDerivAt_kernel (z : E2) : HasFDerivAt kernel (innerSL ℝ (kernelGrad z)) z := by
  have h := ((hasFDerivAt_negNormSq z).exp).const_mul kscale
  have e : innerSL ℝ (kernelGrad z) =
      kscale • Real.exp (-‖z‖ ^ 2) • -(2 • innerSL ℝ z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [kernelGrad]
    ring
  rw [e]
  exact h

theorem hasFDerivAt_kernelGrad_inner (v z : E2) :
    HasFDerivAt (fun x => ⟪kernelGrad x, v⟫) (innerSL ℝ (kernelHess z v)) z := by
  have hE := ((hasFDerivAt_negNormSq z).exp).const_mul (-2 * kscale)
  have hL : HasFDerivAt (fun x : E2 => ⟪x, v⟫) (innerSL ℝ v) z := by
    have := (innerSL ℝ v).hasFDerivAt (x := z)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [real_inner_comm]
  have h := hE.mul hL
  convert h using 1
  · funext x
    simp only [kernelGrad, inner_smul_left, RCLike.conj_to_real, Pi.mul_apply]
  · refine ContinuousLinearMap.ext fun w => ?_
    simp [kernelHess]
    ring

theorem continuous_kernelGrad : Continuous kernelGrad := by unfold kernelGrad; fun_prop

theorem continuous_kernelHess (v : E2) : Continuous fun z => kernelHess z v := by
  unfold kernelHess; fun_prop

theorem continuous_kernel : Continuous kernel := by unfold kernel; fun_prop

theorem mem_disc_norm_sub_lt {x y : E2} (hx : x ∈ disc) (hy : y ∈ disc) : ‖x - y‖ < 2 := by
  simp only [mem_ball, dist_zero_right] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ < 2 := by linarith

theorem integrableOn_disc {f : E2 → ℝ} (hf : Continuous f) : IntegrableOn f disc :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
    ball_subset_closedBall

theorem integrableOn_disc_vec {f : E2 → E2} (hf : Continuous f) : IntegrableOn f disc :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
    ball_subset_closedBall

theorem setIntegral_disc_const (c : ℝ) : ∫ _ in disc, c = (volume disc).toReal * c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def]

/-- The witness model on the unit disc, with chemotaxis coefficient `χ`. -/
noncomputable def model (χ : ℝ) : Model 2 where
  Ω := disc
  T := 1
  A := 1
  B := 1
  χ := χ
  J := kernel
  F := fun s => (s ^ 2 - 1) ^ 2 / 4
  P := fun s => 1 / (1 + s ^ 2)
  h := fun s => 1 / (1 + s ^ 2)

theorem kernelMass_ge (χ : ℝ) {x : E2} (hx : x ∈ disc) : 2 ≤ (model χ).kernelMass x := by
  have hint : IntegrableOn (fun y => kernel (x - y)) disc :=
    integrableOn_disc (continuous_kernel.comp (continuous_const.sub continuous_id))
  have hle : ∀ y ∈ disc, kscale * Real.exp (-4) ≤ kernel (x - y) := by
    intro y hy
    have h := mem_disc_norm_sub_lt hx hy
    unfold kernel
    have hk := kscale_pos.le
    gcongr
    nlinarith [norm_nonneg (x - y)]
  have h2 := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint
    measurableSet_ball hle
  rw [setIntegral_disc_const] at h2
  have e : (volume disc).toReal * (kscale * Real.exp (-4)) = 2 := by
    unfold kscale
    have := volume_disc_pos
    rw [Real.exp_neg]
    field_simp
  change 2 ≤ ∫ y in disc, kernel (x - y)
  linarith

theorem kernelMass_nonneg (χ : ℝ) (x : E2) : 0 ≤ (model χ).kernelMass x :=
  integral_nonneg fun y => by unfold model kernel; simp only; have := kscale_pos; positivity

theorem deriv_F : deriv (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) = fun s => s ^ 3 - s := by
  funext s
  have h0 : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).sub_const 1
  have h1 := (h0.pow 2).div_const 4
  have h : HasDerivAt (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) (s ^ 3 - s) s := by
    convert h1 using 1; push_cast; ring
  exact h.deriv

theorem iteratedDeriv_two_F (s : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) s = 3 * s ^ 2 - 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_F]
  have h : HasDerivAt (fun s : ℝ => s ^ 3 - s) (3 * s ^ 2 - 1) s := by
    have h := (hasDerivAt_pow 3 s).sub (hasDerivAt_id' s)
    convert h using 1
  exact h.deriv

theorem A5_F (s : ℝ) : |deriv (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) s| ^ (4 / 3 : ℝ) ≤
    32 * ((s ^ 2 - 1) ^ 2 / 4) + 12 := by
  rw [deriv_F]
  have hF : 0 ≤ (s ^ 2 - 1) ^ 2 / 4 := by positivity
  rcases le_total |s| 1 with hs | hs
  · have hb : |s ^ 3 - s| ≤ 2 := by
      have h1 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
      calc |s ^ 3 - s| ≤ |s ^ 3| + |s| := abs_sub _ _
        _ = |s| ^ 3 + |s| := by rw [abs_pow]
        _ ≤ 2 := by linarith
    have h2 : |s ^ 3 - s| ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hb (by norm_num)
    have h3 : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  · have hb : |s ^ 3 - s| ≤ |s| ^ 3 := by
      have e : s ^ 3 - s = s * (s ^ 2 - 1) := by ring
      have hs2 : 1 ≤ s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
      rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s ^ 2 - 1)]
      have : |s| ^ 3 = |s| * s ^ 2 := by rw [← sq_abs s]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
    have h2 : |s ^ 3 - s| ^ (4 / 3 : ℝ) ≤ (|s| ^ 3) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hb (by norm_num)
    have h3 : (|s| ^ 3) ^ (4 / 3 : ℝ) = s ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s)]
      norm_num
      rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
    nlinarith [sq_nonneg (s ^ 2 - 2)]

theorem contDiff_P : ContDiff ℝ ⊤ (fun s : ℝ => 1 / (1 + s ^ 2)) :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun s => by positivity

theorem P_le_one (s : ℝ) : |1 / (1 + s ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)

theorem standingHypotheses {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ < 1) :
    (model χ).StandingHypotheses := by
  refine ⟨⟨one_pos, one_pos, hχ₀⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A2
    refine ⟨⟨kernelGrad, isWeakGradientOn_of_hasFDerivAt hasFDerivAt_kernel continuous_kernelGrad
      univ, 4 * kscale * (volume disc).toReal, fun x hx => ⟨integrableOn_disc_vec
        (continuous_kernelGrad.comp (continuous_const.sub continuous_id)), ?_⟩⟩,
      fun z => by simp [model, kernel], ae_of_all _ (kernelMass_nonneg χ),
      kscale * (volume disc).toReal, fun x hx => ⟨integrableOn_disc
        (continuous_kernel.comp (continuous_const.sub continuous_id)), ?_⟩⟩
    · have hle : ∀ y ∈ disc, ‖kernelGrad (x - y)‖ ≤ 4 * kscale := by
        intro y hy
        have h := mem_disc_norm_sub_lt hx hy
        have he : Real.exp (-‖x - y‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hk := kscale_pos
        simp only [kernelGrad, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonpos (by have := Real.exp_pos (-‖x - y‖ ^ 2); nlinarith)]
        have hm : Real.exp (-‖x - y‖ ^ 2) * ‖x - y‖ ≤ 1 * 2 :=
          mul_le_mul he h.le (norm_nonneg _) zero_le_one
        nlinarith [mul_le_mul_of_nonneg_left hm hk.le]
      have h2 := setIntegral_mono_on ((integrableOn_disc_vec (f := fun y => kernelGrad (x - y))
        (continuous_kernelGrad.comp (continuous_const.sub continuous_id))).norm)
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hle
      rw [setIntegral_disc_const] at h2
      change ∫ y in disc, ‖kernelGrad (x - y)‖ ≤ _
      linarith
    · have hle : ∀ y ∈ disc, |kernel (x - y)| ≤ kscale := by
        intro y hy
        have hk := kscale_pos
        have he : Real.exp (-‖x - y‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - y‖])
        unfold kernel
        rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.exp_pos (-‖x - y‖ ^ 2)]
      have h2 := setIntegral_mono_on ((integrableOn_disc (f := fun y => kernel (x - y))
        (continuous_kernel.comp (continuous_const.sub continuous_id))).abs)
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hle
      rw [setIntegral_disc_const] at h2
      change ∫ y in disc, |kernel (x - y)| ≤ _
      linarith
  · -- A3
    refine ⟨by unfold model; fun_prop, 1, by change χ ^ 2 < 1; nlinarith, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx s
    have := kernelMass_ge χ hx
    simp only [model, iteratedDeriv_two_F] at this ⊢
    nlinarith [sq_nonneg s]
  · -- A4
    refine ⟨2, 1, by simp only [model]; nlinarith, fun s => ?_⟩
    simp only [model, sq_abs]
    nlinarith [sq_nonneg (s ^ 2 - 3)]
  · -- A5
    exact ⟨4 / 3, 32, 12, by norm_num, by norm_num, by norm_num, by norm_num, A5_F⟩
  · -- A6
    refine ⟨contDiff_P.continuous, 1, 1, one_pos, le_rfl, by norm_num, fun s => ⟨by
      simp only [model]; positivity, ?_⟩⟩
    have := P_le_one s
    rw [abs_of_nonneg (by positivity)] at this
    simp only [model, Real.rpow_one]
    linarith [abs_nonneg s]
  · -- A7
    exact ⟨contDiff_P.continuous, 1, P_le_one⟩

theorem B_hypotheses (χ : ℝ) : (model χ).B1 ∧ (model χ).B2 ∧ (model χ).B34 ∧ (model χ).B7 ∧
    (model χ).C4 := by
  refine ⟨Or.inl ⟨kernelGrad, kernelHess, isWeakGradientOn_of_hasFDerivAt hasFDerivAt_kernel
    continuous_kernelGrad univ, fun v => isWeakGradientOn_of_hasFDerivAt
      (hasFDerivAt_kernelGrad_inner v) (continuous_kernelHess v) univ⟩,
    by change ContDiff ℝ 4 (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4); fun_prop,
    ⟨contDiff_P.of_le le_top, contDiff_P.of_le le_top⟩, ⟨1, P_le_one⟩,
    contDiff_P.of_le le_top, contDiff_P.of_le le_top, ⟨1, P_le_one⟩, ⟨1, P_le_one⟩⟩

theorem isWeakGradientOn_const (c : ℝ) (U : Set E2) :
    IsWeakGradientOn U (fun _ => c) (fun _ => 0) :=
  isWeakGradientOn_of_hasFDerivAt (fun x => by simpa using hasFDerivAt_const c x)
    continuous_const U

instance : IsFiniteMeasure (volume.restrict disc) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

theorem isW1With_const (p : ℝ≥0∞) (c : ℝ) : IsW1With p disc (fun _ => c) (fun _ => 0) :=
  ⟨memLp_const c, isWeakGradientOn_const c disc, memLp_const 0⟩

theorem isW2With_const (c : ℝ) :
    IsW2With 2 disc (fun _ => c) (fun _ => 0) (fun _ _ => 0) :=
  ⟨isW1With_const 2 c, fun v => by simpa using isW1With_const 2 0⟩

theorem zeroNormalGreen : HasZeroNormalDerivGreen disc (fun _ => (0 : E2)) (fun _ _ => 0) := by
  unfold HasZeroNormalDerivGreen laplacian
  intro ζ _
  simp

theorem chemicalPotential_const (χ c d : ℝ) :
    (model χ).chemicalPotential (fun _ => c) (fun _ => d) =
      fun _ => 1 * deriv (model χ).F c - χ * d := by
  funext x
  simp only [Model.chemicalPotential, Model.convolve, Model.kernelMass, integral_mul_const]
  simp only [model]
  ring

theorem compatibleH2 (χ : ℝ) :
    (model χ).IsCompatibleH2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0) (fun _ _ => 0)
      (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨isW2With_const _, isW2With_const _, zeroNormalGreen, fun _ => 0, fun _ _ => 0, ?_,
    zeroNormalGreen⟩
  rw [chemicalPotential_const]
  exact isW2With_const _

theorem compatibleWsp (χ s p : ℝ) (hp : 0 < p) :
    (model χ).IsCompatibleWsp discρ s p (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) := by
  have hg : gagliardo 2 s p (fun _ => (0 : E2)) = fun _ => 0 := by
    funext z; simp [gagliardo, Real.zero_rpow hp.ne']
  have hW : ∀ c : ℝ, IsWspWith s p disc (fun _ => c) (fun _ => 0) := fun c =>
    ⟨isW1With_const _ c, by rw [hg]; exact integrableOn_zero⟩
  refine ⟨hW _, hW _, ⟨fun _ => 0, ?_, fun _ => 0, continuousOn_const, ae_of_all _ fun _ => rfl,
    fun x _ => by simp⟩, fun _ => 0, continuousOn_const, ae_of_all _ fun x => by
      change (0 : E2) = (0 : E2) - (model χ).χ • (0 : E2); rw [smul_zero, sub_zero],
    fun x _ => by simp⟩
  rw [chemicalPotential_const]
  exact isWeakGradientOn_const _ _

instance (χ : ℝ) : IsFiniteMeasure (volume.restrict (model χ).Ω) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

instance (χ : ℝ) :
    IsFiniteMeasure (NonlocalCahnHilliardTherapy.cylinder (model χ).Ω (model χ).T) := by
  unfold NonlocalCahnHilliardTherapy.cylinder
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  infer_instance

theorem wspNorm_const_lt_top (c : ℝ) :
    wspNorm (5 / 3) 6 disc (fun _ => c) (fun _ => (0 : E2)) < ⊤ := by
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  have hg : ∀ z, gagliardo 2 (5 / 3) 6 (fun _ => (0 : E2)) z = 0 := fun z => by
    simp [gagliardo, Real.zero_rpow h6]
  have h1 : ∫⁻ _ in disc, ENNReal.ofReal (|c| ^ (6 : ℝ)) < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  unfold wspNorm
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  simp only [norm_zero, Real.zero_rpow h6, ENNReal.ofReal_zero, lintegral_zero, hg, add_zero]
  exact h1.ne

/-- The witness control problem: weights `1`, zero targets, box `0 ≤ u, v ≤ 1`. -/
noncomputable def problem : ControlProblem 2 where
  αΩ := 1
  αQ := 1
  βΩ := 1
  βQ := 1
  αu := 1
  βv := 1
  φΩ := fun _ => 0
  σΩ := fun _ => 0
  φQ := fun _ _ => 0
  σQ := fun _ _ => 0
  uMin := fun _ _ => 0
  uMax := fun _ _ => 1
  vMin := fun _ _ => 0
  vMax := fun _ _ => 1

theorem problem_hypotheses (χ : ℝ) :
    problem.C1 ∧ problem.C2 (model χ) ∧ problem.C3 (model χ) := by
  refine ⟨⟨by simp [problem], by simp [problem], by simp [problem], by simp [problem],
    by simp [problem], by simp [problem], by simp [problem]⟩, ⟨memLp_const 0, memLp_const 0,
    memLp_const 0, memLp_const 0⟩, memLp_top_const _, memLp_top_const _, memLp_top_const _,
    memLp_top_const _, ae_of_all _ fun _ => zero_le_one, ae_of_all _ fun _ => zero_le_one⟩

/-- The hypotheses of all the wanted theorems hold together for the witness model with `χ = 0`:
domain, A1–A7, B1–B4, B7, C1–C4, bounded controls `u = v = 1/2`, initial data compatible in
`H²`, in `M^{s,p}` for `p = 5 > N + 2`, `ρ = 1`, `s = 2 - 2/p`, and in `M^{5/3,6}` with finite
`W^{5/3,6}` norms. -/
theorem wanted_hypotheses_nonvacuous :
    IsC2Domain (model 0).Ω discρ ∧ 0 < (model 0).T ∧ (model 0).StandingHypotheses ∧
      (model 0).B1 ∧ (model 0).B2 ∧ (model 0).B34 ∧ (model 0).B7 ∧ (model 0).C4 ∧
      (model 0).χ = 0 ∧ problem.C1 ∧ problem.C2 (model 0) ∧ problem.C3 (model 0) ∧
      MemLp (uncurry fun (_ : ℝ) (_ : E2) => (1 / 2 : ℝ)) ⊤
        (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T) ∧
      (model 0).IsCompatibleH2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0) (fun _ _ => 0)
        (fun _ => 0) (fun _ _ => 0) ∧
      (model 0).IsCompatibleWsp discρ (2 - 2 / 5) 5 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) ∧
      (model 0).IsCompatibleWsp discρ (5 / 3) 6 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) ∧
      wspNorm (5 / 3) 6 (model 0).Ω (fun _ => 1 / 2) (fun _ => 0) < ⊤ ∧
      wspNorm (5 / 3) 6 (model 0).Ω (fun _ => 1) (fun _ => 0) < ⊤ := by
  obtain ⟨b1, b2, b34, b7, c4⟩ := B_hypotheses 0
  obtain ⟨c1, c2, c3⟩ := problem_hypotheses 0
  exact ⟨disc_isC2Domain, one_pos, standingHypotheses le_rfl one_pos, b1, b2, b34, b7, c4, rfl,
    c1, c2, c3, memLp_top_const _, compatibleH2 0, compatibleWsp 0 _ 5 (by norm_num),
    compatibleWsp 0 _ 6 (by norm_num), wspNorm_const_lt_top _, wspNorm_const_lt_top _⟩

/-- With chemotaxis `χ = 1/2` the hypotheses of the local maximal-regularity theorem hold too. -/
theorem chemotaxis_hypotheses_nonvacuous :
    (model (1 / 2)).StandingHypotheses ∧ (model (1 / 2)).B1 ∧ (model (1 / 2)).B2 ∧
      (model (1 / 2)).B34 ∧ (model (1 / 2)).χ ≠ 0 ∧
      (model (1 / 2)).IsCompatibleWsp discρ (2 * (1 - 1 / 5)) 5 (fun _ => 1 / 2) (fun _ => 1)
        (fun _ => 0) (fun _ => 0) := by
  obtain ⟨b1, b2, b34, -, -⟩ := B_hypotheses (1 / 2)
  exact ⟨standingHypotheses (by norm_num) (by norm_num), b1, b2, b34,
    by simp [model], compatibleWsp _ _ 5 (by norm_num)⟩

/-- The potential is a genuine double well: `F''(0) < 0`, so A3 needs the kernel mass. -/
theorem F_double_well : iteratedDeriv 2 (model 0).F 0 < 0 := by
  simp only [model, iteratedDeriv_two_F]; norm_num

example : projectBox 0 1 2 = 1 := by norm_num [projectBox]
example : projectBox 0 1 (-1) = 0 := by norm_num [projectBox]
example : projectBox 0 1 (1 / 3) = 1 / 3 := by norm_num [projectBox]

/-- The witness kernel is even, so the non-local operator is symmetric on the disc. -/
theorem kernel_even (z : E2) : (model 0).J (-z) = (model 0).J z := by simp [model, kernel]

theorem lower_bound_admissible :
    uncurry problem.uMin ∈ admissible (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T)
      (uncurry problem.uMin)
      (uncurry problem.uMax) :=
  lower_mem_admissible (memLp_top_const _) (ae_of_all _ fun _ => zero_le_one)

end DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
