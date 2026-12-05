/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the nonlocal Cahn–Hilliard–nutrient tumour model

Non-vacuity witnesses for `Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient`: concrete
data on the unit ball of `ℝ³` (`A = B = 1`, `χ = 0`, `m = n = P = 1`, `Ψ(s) = s²`, `J ≡ 1`)
satisfy the hypotheses of the existence theorem with growth exponent `q = 1` and those of the
continuous-dependence theorem with exponent `r = 0`; the constant initial data `φ₀ ≡ 1`, `σ₀ ≡ 2`
are admissible; and the steady state `φ ≡ 1`, `σ ≡ 2` is a weak solution that satisfies every
conclusion of the existence theorem (energy equality, `L²` continuity, time derivatives in
`L²(0, T; (H¹)′)`). This joint witness is degenerate: it is constant in space and time. A
homogeneous state with a nonzero source term is not a weak solution, so the weak formulation is
not vacuous.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

/-- Concrete data: the unit ball, `A = B = 1`, `χ = 0`, `m = n = P = 1`, `Ψ(s) = s²`, `J ≡ 1`. -/
noncomputable def witness : Params where
  Ω := Metric.ball 0 1
  A := 1
  B := 1
  χ := 0
  m := fun _ => 1
  n := fun _ => 1
  P := fun _ => 1
  Ψ := fun s => s ^ 2
  J := fun _ => 1

theorem witness_measure_ne_top : volume witness.Ω ≠ ⊤ :=
  measure_ball_lt_top.ne

theorem witness_domain : IsBoundedC2Domain witness.Ω :=
  isBoundedC2Domain_ball

theorem witness_nonempty : witness.Ω.Nonempty :=
  ⟨0, Metric.mem_ball_self one_pos⟩

theorem deriv_witness_Ψ : deriv witness.Ψ = fun s => 2 * s := by
  funext s
  change deriv (fun s : ℝ => s ^ 2) s = 2 * s
  rw [(hasDerivAt_pow 2 s).deriv]
  norm_num

theorem deriv_deriv_witness_Ψ (s : ℝ) : deriv (deriv witness.Ψ) s = 2 := by
  rw [deriv_witness_Ψ, ((hasDerivAt_id' s).const_mul 2).deriv]
  ring

theorem witness_kernelMass (x : E 3) : witness.kernelMass x = volume.real witness.Ω := by
  simp [Params.kernelMass, witness]

theorem witness_kernelConv (u : E 3 → ℝ) (x : E 3) :
    witness.kernelConv u x = ∫ y in witness.Ω, u y := by
  simp [Params.kernelConv, witness]

theorem witness_kernelAbsSup : witness.kernelAbsSup = volume.real witness.Ω := by
  have h : (fun x : E 3 => ∫ y in witness.Ω, |witness.J (x - y)|) =
      fun _ => volume.real witness.Ω := by
    funext x
    simp [witness]
  rw [Params.kernelAbsSup, h,
    witness_nonempty.image_const, csSup_singleton]

theorem witness_kernelMassInf : witness.kernelMassInf = volume.real witness.Ω := by
  have h : witness.kernelMass = fun _ => volume.real witness.Ω := funext witness_kernelMass
  rw [Params.kernelMassInf, h,
    witness_nonempty.image_const, csInf_singleton]

theorem witness_kernel : witness.KernelHypotheses where
  locallyIntegrable := locallyIntegrable_const 1
  weakGradient := ⟨fun _ _ => 0, fun i => ⟨locallyIntegrable_const 0,
    isWeakPartialDerivOn_const univ i 1, 0, fun _ _ => ⟨integrableOn_zero, by simp⟩⟩⟩
  symm _ := rfl
  kernelMass_nonneg := ae_of_all _ fun x => by
    rw [witness_kernelMass]
    exact measureReal_nonneg
  absMass_bdd := ⟨volume.real witness.Ω, fun _ _ =>
    ⟨integrableOn_const witness_measure_ne_top, by simp [witness]⟩⟩

theorem witness_convexity : witness.ConvexityHypothesis := by
  refine ⟨ContDiff.pow contDiff_id 2, 1, by simp [witness], fun s => ae_of_all _ fun x => ?_⟩
  rw [deriv_deriv_witness_Ψ, witness_kernelMass]
  have := measureReal_nonneg (μ := (volume : Measure (E 3))) (s := Metric.ball (0 : E 3) 1)
  simp only [witness]
  linarith

theorem witness_existenceHypotheses : witness.ExistenceHypotheses 1 where
  mobility_m := ⟨continuous_const, 1, 1, one_pos, one_pos, fun _ => ⟨le_rfl, le_rfl⟩⟩
  mobility_n := ⟨continuous_const, 1, 1, one_pos, one_pos, fun _ => ⟨le_rfl, le_rfl⟩⟩
  kernel := witness_kernel
  convexity := witness_convexity
  quadratic_lower := ⟨0, 1, by
    rw [witness_kernelAbsSup, witness_kernelMassInf]
    simp [witness], fun s => by simp [witness]⟩
  derivative_growth := ⟨2, 4, 0, by norm_num, le_rfl, by norm_num, le_rfl, fun s => by
    rw [deriv_witness_Ψ, Real.rpow_two, sq_abs]
    simp only [witness]
    nlinarith⟩
  source_continuous := continuous_const
  exponent := ⟨le_rfl, by norm_num⟩
  source_growth := ⟨1, one_pos, fun s => ⟨by simp [witness], by
    simp only [witness, Real.rpow_one]
    linarith [abs_nonneg s]⟩⟩

theorem witness_continuousDependenceHypotheses : witness.ContinuousDependenceHypotheses 0 where
  kernel := witness_kernel
  mobility_m := rfl
  mobility_n := rfl
  source_lipschitz := ⟨0, LipschitzWith.const 1⟩
  source_bounded := ⟨1, fun _ => by simp [witness]⟩
  convexity := witness_convexity
  exponent := ⟨le_rfl, by norm_num⟩
  derivative_lipschitz := ⟨1, one_pos, fun s₁ s₂ => by
    rw [deriv_witness_Ψ]
    simp only [Real.rpow_zero]
    rw [show 2 * s₁ - 2 * s₂ = 2 * (s₁ - s₂) by ring, abs_mul]
    norm_num
    linarith [abs_nonneg (s₁ - s₂)]⟩

theorem witness_initialData : witness.IsAdmissibleInitialData (fun _ => 1) (fun _ => 2) := by
  have : IsFiniteMeasure (volume.restrict witness.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ⟨memLp_const 1, integrableOn_const witness_measure_ne_top, memLp_const 2⟩

theorem witness_source_zero :
    witness.P 1 * (2 + witness.χ * (1 - 1) - (witness.A * deriv witness.Ψ 1 - witness.χ * 2)) =
      0 := by
  rw [deriv_witness_Ψ]
  norm_num [witness]

/-- The steady state `φ ≡ 1`, `σ ≡ 2` is a weak solution on every `[0, T]`. -/
theorem witness_isWeakSolution (T : ℝ) :
    witness.IsWeakSolution T (fun _ => 1) (fun _ => 2) (fun _ _ => 1) (fun _ _ => 2)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) :=
  witness.isWeakSolution_const witness_measure_ne_top T 1 2 witness_source_zero

theorem witness_freeEnergy :
    witness.freeEnergy (fun _ => 1) (fun _ => 2) = 3 * volume.real witness.Ω := by
  rw [Params.freeEnergy_const]
  simp only [witness]
  ring

theorem witness_cylinder_real :
    volume.real (Ioo (0 : ℝ) 1 ×ˢ witness.Ω) = volume.real witness.Ω := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  simp [Measure.real]

theorem partialDeriv_const (c : ℝ) (i : Fin 3) :
    partialDeriv i (fun _ : E 3 => c) = fun _ => 0 := by
  funext x
  simp [partialDeriv]

/-- The squared `H¹` norm of the constant `1` on the unit ball is the volume of the ball. -/
theorem witness_h1NormSq_one : h1NormSq witness.Ω (fun _ => 1) = volume.real witness.Ω := by
  simp [h1NormSq, partialDeriv_const]

/-- The dual `H¹` norm of the zero function is `0`. -/
theorem witness_h1DualNorm_zero : h1DualNorm witness.Ω (fun _ => 0) = 0 := by
  have hne : ({ζ | ContDiff ℝ ∞ ζ ∧ h1NormSq witness.Ω ζ ≤ 1} : Set (E 3 → ℝ)).Nonempty :=
    ⟨fun _ => 0, contDiff_const, by simp [h1NormSq, partialDeriv_const]⟩
  simp only [h1DualNorm, zero_mul, integral_zero]
  rw [hne.image_const, csSup_singleton]

/-- The dual `H¹` norm of the constant `1` on the unit ball is at least `|Ω| / (1 + |Ω|) > 0`:
the set of integrals is bounded above by `(|Ω| + 1) / 2`, and the constant test function
`1 / (1 + |Ω|)` has squared `H¹` norm at most `1`. -/
theorem witness_h1DualNorm_one_ge :
    volume.real witness.Ω / (1 + volume.real witness.Ω) ≤ h1DualNorm witness.Ω (fun _ => 1) := by
  obtain ⟨V, hV⟩ : ∃ V, volume.real witness.Ω = V := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ measureReal_nonneg
  have hfin : IsFiniteMeasure (volume.restrict witness.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint : ∀ f : E 3 → ℝ, Continuous f → IntegrableOn f witness.Ω := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E 3) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [hV]
  refine le_csSup ⟨(V + 1) / 2, ?_⟩ ⟨fun _ => 1 / (1 + V), ⟨contDiff_const, ?_⟩, ?_⟩
  · rintro _ ⟨ζ, ⟨hζ, hn⟩, rfl⟩
    have hc : Continuous ζ := hζ.continuous
    have hd : ∀ i : Fin 3, Continuous (partialDeriv i ζ) := fun i =>
      (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsq : ∫ x in witness.Ω, ζ x ^ 2 ≤ 1 := by
      refine le_trans (setIntegral_mono (hint (fun x => ζ x ^ 2) (hc.pow 2))
        (hint (fun x => ζ x ^ 2 + ∑ i, partialDeriv i ζ x ^ 2)
          ((hc.pow 2).add (continuous_finsetSum _ fun i _ => (hd i).pow 2)))
        fun x => ?_) hn
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (partialDeriv i ζ x)
      linarith
    have hle : ∫ x in witness.Ω, 1 * ζ x ≤ ∫ x in witness.Ω, (1 + ζ x ^ 2) / 2 :=
      setIntegral_mono (hint (fun x => 1 * ζ x) (continuous_const.mul hc))
        (hint (fun x => (1 + ζ x ^ 2) / 2) ((continuous_const.add (hc.pow 2)).div_const 2))
        fun x => by nlinarith [sq_nonneg (ζ x - 1)]
    have heq : ∫ x in witness.Ω, (1 + ζ x ^ 2) / 2 = (V + ∫ x in witness.Ω, ζ x ^ 2) / 2 := by
      rw [integral_div, integral_add (integrable_const 1) (hint (fun x => ζ x ^ 2) (hc.pow 2)),
        setIntegral_const, hV, smul_eq_mul, mul_one]
    change ∫ x in witness.Ω, 1 * ζ x ≤ (V + 1) / 2
    linarith
  · have hpos : 0 < 1 + V := by linarith
    have h : h1NormSq witness.Ω (fun _ => 1 / (1 + V)) = V / (1 + V) ^ 2 := by
      simp only [h1NormSq, partialDeriv_const]
      simp [hV]
      field_simp
    rw [h, div_le_one (by positivity)]
    nlinarith
  · change ∫ x in witness.Ω, 1 * (1 / (1 + V)) = V / (1 + V)
    rw [setIntegral_const, hV, smul_eq_mul]
    ring

/-- The steady state `φ ≡ 1`, `σ ≡ 2`, with chemical potential `μ ≡ 2` and zero gradients,
satisfies the norm bounds `NormsLE` on `[0, 1]` with `R = 4 |Ω|`. -/
theorem witness_normsLE :
    witness.NormsLE 1 (4 * volume.real witness.Ω) (fun _ _ => 1) (fun _ _ => 2)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  have hV : 0 ≤ volume.real witness.Ω := measureReal_nonneg
  have hμ : witness.chemicalPotential (fun _ => 1) (fun _ => 2) = fun _ => 2 := by
    rw [Params.chemicalPotential_const, deriv_witness_Ψ]
    funext x
    norm_num [witness]
  refine ⟨fun _ _ => ?_, ?_, ?_, ?_⟩
  · simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
    linarith
  · simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, setIntegral_const, smul_eq_mul, mul_one,
      witness_cylinder_real]
    linarith
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero, setIntegral_const, smul_eq_mul, witness_cylinder_real]
    linarith
  · simp only [hμ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, setIntegral_const, smul_eq_mul, witness_cylinder_real]
    linarith

/-- The steady state satisfies every conclusion of the existence theorem. -/
theorem witness_existence_conclusions (T : ℝ) :
    IntegrableOn (witness.dissipation (fun _ _ => 1) (fun _ _ => 2) (fun _ _ _ => 0)
        (fun _ _ _ => 0) (fun _ _ _ => 0)) (Ioo 0 T ×ˢ witness.Ω) ∧
      (∀ t ∈ Ioc 0 T, IntegrableOn (fun _ => witness.Ψ 1) witness.Ω ∧
        witness.freeEnergy (fun _ => 1) (fun _ => 2) +
            ∫ w in Ioo 0 t ×ˢ witness.Ω, witness.dissipation (fun _ _ => 1) (fun _ _ => 2)
              (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) w =
          witness.freeEnergy (fun _ => 1) (fun _ => 2)) ∧
      IsL2DualFunctional witness.Ω T (fun _ _ _ => witness.m 1 * 0)
        (fun _ x => -witness.source (fun _ => 1) (fun _ => 2) x) ∧
      IsL2DualFunctional witness.Ω T (fun _ _ _ => witness.n 1 * (0 - witness.χ * 0))
        (fun _ x => witness.source (fun _ => 1) (fun _ => 2) x) ∧
      IsContinuousL2On witness.Ω T (fun _ _ => 1) ∧
      IsContinuousL2On witness.Ω T (fun _ _ => 2) := by
  have hd := witness.dissipation_const 1 2 witness_source_zero
  have hsrc : witness.source (fun _ => 1) (fun _ => 2) = fun _ => 0 := by
    funext x
    simp only [Params.source, Params.chemicalPotential_const]
    exact witness_source_zero
  have hzero : ∀ (F : Fin 3 → ℝ → E 3 → ℝ) (f : ℝ → E 3 → ℝ), (∀ i t x, F i t x = 0) →
      (∀ t x, f t x = 0) → IsL2DualFunctional witness.Ω T F f := by
    intro F f hF hf
    exact ⟨fun _ => 0, memLp_const 0, ae_of_all _ fun _ _ _ => by simp [hF, hf]⟩
  have hcont : ∀ e : ℝ, IsContinuousL2On witness.Ω T (fun _ _ => e) := by
    intro e t₀ _
    simpa using (tendsto_const_nhds (x := (0 : ENNReal)))
  have hd0 : witness.dissipation (fun _ _ => 1) (fun _ _ => 2) (fun _ _ _ => 0)
      (fun _ _ _ => 0) (fun _ _ _ => 0) = fun _ => 0 := funext hd
  refine ⟨by rw [hd0]; exact integrableOn_zero,
    fun _ _ => ⟨integrableOn_const witness_measure_ne_top, by simp [hd]⟩,
    hzero _ _ (fun _ _ _ => by simp) (fun _ _ => by simp [hsrc]),
    hzero _ _ (fun _ _ _ => by simp [witness]) (fun _ _ => by simp [hsrc]), hcont 1, hcont 2⟩

/-- A homogeneous state with a nonzero source term is not a weak solution: with `φ ≡ 0`,
`σ ≡ 1` (source `S ≡ 1`), the `φ` equation fails at `t = 1` for the test function `ζ ≡ 1`. -/
theorem not_isWeakSolution_of_source_ne_zero :
    ¬ witness.IsWeakSolution 1 (fun _ => 0) (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  intro h
  have heq := h.phi_eq 1 ⟨zero_le_one, le_rfl⟩ (fun _ => 1) contDiff_const
  have hsrc : witness.source (fun _ => 0) (fun _ => 1) = fun _ => 1 := by
    funext x
    simp only [Params.source, Params.chemicalPotential_const, deriv_witness_Ψ]
    norm_num [witness]
  have hQ := witness_cylinder_real
  have hpos : 0 < volume.real witness.Ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' witness_measure_ne_top
  simp only [hsrc, mul_one, mul_zero, zero_sub, setIntegral_const, smul_eq_mul] at heq
  have h0 : (0 : ℝ) = volume.real (Ioo (0 : ℝ) 1 ×ˢ witness.Ω) := by simpa using heq
  rw [hQ] at h0
  linarith

end DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardNutrient
