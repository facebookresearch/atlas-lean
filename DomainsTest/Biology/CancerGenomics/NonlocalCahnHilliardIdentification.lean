/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
Tests for the nonlocal Cahn–Hilliard identification model: a concrete model with zero kernel,
quadratic potential and zero proliferation profile on the unit disc satisfies the standing
assumptions, with `ε₀ = 1/4` for `C₀ = 2`; a nonzero constant state (zero phase field, nutrient
`1`, chemical potential `-1/2`) solves the state system for the admissible control
`(1, 1/2, 0, 1)`, with trivial linearized and adjoint solutions (zero increment, zero targets);
and a weak derivative witness that is not locally integrable is rejected. The norm of the state
space vanishes at zero and is finite on constant states, and the constant kernel `J ≡ 1` is
admissible. The constant state has no phase-field dynamics: it witnesses satisfiability, not the
identification theory.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardIdentification

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardIdentification

/-- The test model: the unit disc, `T = 1`, `J = 0`, `ℓ = ∞`, `F(r) = r²`, `f = 0`,
`A = B = 0`, `σS = 0`, unit bounds for `P`, `χ` and `C`, and `ηmax = 0`. -/
noncomputable def M0 : ModelData 2 where
  Ω := Metric.ball 0 1
  T := 1
  J := fun _ => 0
  gradJ := fun _ _ => 0
  ℓ := ⊤
  F := fun r => r ^ 2
  f := fun _ => 0
  A := 0
  B := 0
  σS := fun _ _ => 0
  Pmax := 1
  χmax := 1
  ηmax := 0
  Cmax := 1

/-- The test model has no active transport: ηmax = 0. -/
theorem ηmax_M0 : M0.ηmax = 0 := rfl

theorem volume_Ω_ne_top : volume M0.Ω ≠ ⊤ :=
  measure_ball_lt_top.ne

theorem volume_cyl_ne_top : volume (cyl M0.Ω M0.T) ≠ ⊤ := by
  change volume (Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : E 2) 1) ≠ ⊤
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne

theorem assumptions_M0 : Assumptions M0 where
  dim := Or.inl rfl
  domain := MathlibExt.Analysis.PDE.NeumannCylinder.isSmoothBoundedDomain_ball
  T_pos := one_pos
  A_nonneg := le_rfl
  B_nonneg := le_rfl
  Pmax_nonneg := zero_le_one
  χmax_nonneg := zero_le_one
  ηmax_nonneg := le_rfl
  Cmax_nonneg := zero_le_one
  f_nonneg := fun _ => le_rfl
  f_bounded := ⟨0, fun _ => by simp [M0]⟩
  f_lipschitz := ⟨0, LipschitzWith.const 0⟩
  σS_memLp := memLp_top_const 0
  σS_mem := ae_of_all _ fun _ => by norm_num [M0]
  ℓ_pos := by simp [M0]
  F_contDiffOn := by
    change ContDiffOn ℝ 4 (fun r : ℝ => r ^ 2) _
    fun_prop
  F_nonneg := fun r _ => sq_nonneg r
  deriv_F_zero := by
    change deriv (fun r : ℝ => r ^ 2) 0 = 0
    simp
  F_right := by
    have h : (fun r : ℝ => deriv (fun r : ℝ => r ^ 2) r - 1 * 0 * r) = fun r => 2 * r := by
      funext r
      rw [show deriv (fun r : ℝ => r ^ 2) r = 2 * r by simp]
      ring
    change Tendsto (fun r : ℝ => deriv (fun r : ℝ => r ^ 2) r - 1 * 0 * r) (rightEnd ⊤) atTop
    rw [h]
    simpa [rightEnd] using tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2)
  F_left := by
    have h : (fun r : ℝ => deriv (fun r : ℝ => r ^ 2) r - 1 * 0 * r) = fun r => 2 * r := by
      funext r
      rw [show deriv (fun r : ℝ => r ^ 2) r = 2 * r by simp]
      ring
    change Tendsto (fun r : ℝ => deriv (fun r : ℝ => r ^ 2) r - 1 * 0 * r) (leftEnd ⊤) atBot
    rw [h]
    simpa [leftEnd] using tendsto_id.const_mul_atBot (two_pos : (0 : ℝ) < 2)
  J_locallyIntegrable := locallyIntegrable_const 0
  gradJ_weak := fun _ => ⟨locallyIntegrable_const 0, fun _ _ => by simp [M0]⟩
  J_even := ae_of_all _ fun _ => rfl
  kernelMass_nonneg := fun _ _ => by simp [kernelMass, M0]
  aUpper_bdd := ⟨0, by rintro _ ⟨x, rfl⟩; simp [M0]⟩
  bUpper_bdd := ⟨0, by rintro _ ⟨x, rfl⟩; simp [M0]⟩
  kernel_regular := Or.inl ⟨integrableOn_zero, fun _ => 0, fun _ _ => 0,
    fun _ => ⟨integrableOn_zero, fun _ _ => by simp [M0]⟩,
    fun _ _ => ⟨integrableOn_zero, fun _ _ => by simp⟩⟩

theorem aLower_M0 : aLower M0 = 0 := by simp [aLower, kernelMass, M0]

theorem aUpper_M0 : aUpper M0 = 0 := by simp [aUpper, M0]

theorem bUpper_M0 : bUpper M0 = 0 := by simp [bUpper, M0]

/-- With `C₀ = 2` the convexity condition `a_* + F'' ≥ C₀` holds and `ε₀ = 1/4` (the third term
of `ε₀` is omitted because `a^* + b^* = 0`). -/
theorem convexity_M0 : ∀ r ∈ potentialDomain M0.ℓ, (2 : ℝ) ≤ aLower M0 + deriv (deriv M0.F) r := by
  intro r _
  have : deriv (fun r : ℝ => r ^ 2) = fun r => 2 * r := by
    funext r
    simp
  rw [aLower_M0]
  change (2 : ℝ) ≤ 0 + deriv (deriv (fun r : ℝ => r ^ 2)) r
  rw [this]
  simp

theorem epsZero_M0 : epsZero M0 2 = 1 / 4 := by
  simp only [epsZero, caConst, aLower_M0, aUpper_M0, bUpper_M0]
  norm_num

/-- The admissible control `(P, χ, η, C) = (1, 1/2, 0, 1)`. -/
noncomputable def u0 : ℝ × ℝ × ℝ × ℝ := (1, 1 / 2, 0, 1)

theorem u0_mem_Uad : u0 ∈ Uad M0 := by
  simp only [u0, Uad, M0, mem_prod, mem_Icc]
  norm_num

private theorem isWeakPartialDerivOn_const {U : Set (E 2)} (i : Fin 2) (k : ℝ) :
    IsWeakPartialDerivOn U i (fun _ => k) (fun _ => 0) := by
  intro φ hφ
  have : (volume : Measure (E 2)).IsAddHaarMeasure := inferInstance
  have h1 : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Integrable fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    hd.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)
  have hint := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E 2 => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i 1) (by simp)
    (by simpa using h2) (by simpa using h1) (fun _ _ => differentiableAt_const _)
    (fun x _ => (hφ.1.differentiable (by simp)).differentiableAt)
  have hsupp : ∀ x ∉ U, k * partialDeriv i φ x = 0 := fun x hx => by
    have hxt : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    have : fderiv ℝ φ x = 0 :=
      Function.notMem_support.mp fun h => hxt (support_fderiv_subset ℝ h)
    simp [partialDeriv, this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_const_mul]
  simp at hint
  simp [partialDeriv, hint]

private theorem memH1On_const (k : ℝ) : MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On
    M0.Ω (fun _ => k) := by
  have : IsFiniteMeasure (volume.restrict M0.Ω) := isFiniteMeasure_restrict.mpr volume_Ω_ne_top
  exact ⟨memLp_const k, fun i => ⟨fun _ => 0, memLp_const 0, isWeakPartialDerivOn_const i k⟩⟩

/-- Initial data `φ₀ = 0`, `μ₀ = F'(0) - χ = -1/2`, `σ₀ = 1` with level `r₀ = 1`. -/
theorem initialData_M0 :
    InitialData M0 (fun _ => 0) (fun _ => deriv M0.F 0 - u0.2.1 * 1) (fun _ => 1) 1 := by
  have : IsFiniteMeasure (volume.restrict M0.Ω) := isFiniteMeasure_restrict.mpr volume_Ω_ne_top
  refine ⟨⟨memLp_const 0, fun _ => 0, fun _ _ => 0,
      fun i => ⟨memLp_const 0, isWeakPartialDerivOn_const i 0⟩,
      fun _ j => ⟨memLp_const 0, isWeakPartialDerivOn_const j 0⟩⟩,
    memH1On_const _, memLp_top_const _, memH1On_const 1, memLp_top_const 1, one_pos,
    by simp [M0], ae_of_all _ fun _ => by norm_num⟩

/-- A strong solution for the control `u0` with `ε = 1/8 < ε₀` and `τ = 1/2`: `φ ≡ 0`, `σ ≡ 1`,
`μ ≡ -1/2`. -/
noncomputable def S0 : StateSolution M0 (1 / 8) (1 / 2) (fun _ => 0)
    (fun _ => deriv M0.F 0 - u0.2.1 * 1) (fun _ => 1) u0 :=
  StateSolution.ofConst volume_Ω_ne_top volume_cyl_ne_top (by simp [M0]) 1 (by simp [M0])
    (ae_of_all _ fun _ => by simp [M0])

example : (1 / 8 : ℝ) < epsZero M0 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  rw [epsZero_M0]
  norm_num

example : S0.σ 0 0 = 1 ∧ S0.μ 0 0 = -1 / 2 := by
  refine ⟨rfl, ?_⟩
  change deriv (fun r : ℝ => r ^ 2) 0 - 1 / 2 * 1 = -1 / 2
  simp
  norm_num

/-- Cost data with zero targets, unit weights and zero priors. -/
noncomputable def c0 : CostData 2 where
  φΩ := fun _ => 0
  φQ := fun _ _ => 0
  βΩ := 1
  βQ := 1
  αP := 1
  αχ := 1
  αη := 1
  αC := 1
  Pstar := 0
  χstar := 0
  ηstar := 0
  Cstar := 0

theorem c0_admissible : c0.Admissible M0 := by
  refine ⟨MemLp.zero' (p := 2), MemLp.zero' (p := 2), ?_⟩
  norm_num [c0]

theorem terminal_S0 : S0.terminal = fun _ => 0 := by
  funext x
  simp [StateSolution.terminal, S0, StateSolution.ofConst]

example : cost M0 c0 S0.terminal S0.φ u0 = 9 / 8 := by
  rw [terminal_S0]
  simp [cost, penalty, c0, u0, S0, StateSolution.ofConst]
  norm_num

/-- The trivial linearized solution around `S0` for the zero increment. -/
noncomputable def L0 : LinearizedSolution S0 0 :=
  LinearizedSolution.zero volume_Ω_ne_top volume_cyl_ne_top S0

/-- The trivial adjoint solution for `S0` and the zero targets of `c0`. -/
noncomputable def adj0 : AdjointSolution c0 S0 :=
  AdjointSolution.zero volume_Ω_ne_top volume_cyl_ne_top c0 S0
    (ae_of_all _ fun _ => by simp [c0, S0, StateSolution.ofConst])
    (ae_of_all _ fun x => by simp [c0, terminal_S0])

example : viLhs c0 S0 adj0 (0, 0, 0, 0) = -9 / 4 := by
  simp [viLhs, c0, u0, adj0, AdjointSolution.zero]
  norm_num

example : (0, 0, 0, 0) ∈ Uad M0 := zero_mem_Uad assumptions_M0

/-- The full admissible box contains a control with positive active transport whenever its
active-transport upper bound is positive. This checks admissibility, not optimality. -/
theorem exists_mem_Uad_activeTransport_pos {d : ℕ} {M : ModelData d}
    (hM : Assumptions M) (hηmax : 0 < M.ηmax) :
    ∃ u ∈ Uad M, 0 < u.2.2.1 := by
  obtain ⟨hP, hχ, _, hC⟩ := zero_mem_Uad hM
  exact ⟨(0, 0, M.ηmax, 0), ⟨hP, hχ, ⟨hηmax.le, le_rfl⟩, hC⟩, hηmax⟩

example : 0 < epsZero M0 2 := epsZero_pos M0 two_pos

/-- The norm of the state space vanishes at zero; this exercises each component norm
(`h1L2Norm`, `linfH1Norm`, `linfL2Norm`, `l2H1Norm`). -/
theorem xNorm_zero : xNorm M0.Ω M0.T 0 0 0 = 0 := by
  have hP := isForwardPrimitive_const (T := M0.T) volume_Ω_ne_top volume_cyl_ne_top 0
  have hD : ∀ i : Fin 2, IsWeakSpacePartial M0.Ω M0.T i (fun _ _ => (0 : ℝ)) (fun _ _ => 0) :=
    fun i => isWeakSpacePartial_const volume_cyl_ne_top i 0
  have h1 : h1L2Norm M0.Ω M0.T 0 ≤ 0 :=
    iInf₂_le_of_le (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) (iInf_le_of_le hP (by simp))
  have h2 : linfL2Norm M0.Ω M0.T 0 ≤ 0 :=
    iInf_le_of_le (by simp only [Pi.zero_apply]; exact aestronglyMeasurable_const)
      (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
  have h3 : linfH1Norm M0.Ω M0.T 0 ≤ 0 :=
    iInf₂_le_of_le (fun _ _ _ => (0 : ℝ)) hD
      (essSup_le_of_ae_le 0 (ae_of_all _ fun t => by simp [sliceNorm]))
  have h4 : l2H1Norm M0.Ω M0.T 0 ≤ 0 :=
    iInf₂_le_of_le (fun _ _ _ => (0 : ℝ)) hD (by simp)
  simp [xNorm, nonpos_iff_eq_zero.mp h1, nonpos_iff_eq_zero.mp h2, nonpos_iff_eq_zero.mp h3,
    nonpos_iff_eq_zero.mp h4]

/-- The norm of the state space is finite on constant triples. -/
theorem xNorm_const_lt_top (a b c : ℝ) :
    xNorm M0.Ω M0.T (fun _ _ => a) (fun _ _ => b) (fun _ _ => c) < ⊤ := by
  have : IsFiniteMeasure (volume.restrict M0.Ω) := isFiniteMeasure_restrict.mpr volume_Ω_ne_top
  have : IsFiniteMeasure (volume.restrict (cyl M0.Ω M0.T)) :=
    isFiniteMeasure_restrict.mpr volume_cyl_ne_top
  have hQ : ∀ k : ℝ, eLpNorm (fun _ : ℝ × E 2 => k) 2 (volume.restrict (cyl M0.Ω M0.T)) < ⊤ :=
    fun k => (memLp_const k).eLpNorm_lt_top
  have hΩ : ∀ k : ℝ, eLpNorm (fun _ : E 2 => k) 2 (volume.restrict M0.Ω) < ⊤ :=
    fun k => (memLp_const k).eLpNorm_lt_top
  have hD : ∀ (k : ℝ) (i : Fin 2),
      IsWeakSpacePartial M0.Ω M0.T i (fun _ _ => k) (fun _ _ => 0) :=
    fun k i => isWeakSpacePartial_const volume_cyl_ne_top i k
  have h1 : ∀ k : ℝ, h1L2Norm M0.Ω M0.T (fun _ _ => k) < ⊤ := fun k =>
    lt_of_le_of_lt (iInf₂_le_of_le (fun _ => k) (fun _ _ => (0 : ℝ))
      (iInf_le_of_le (isForwardPrimitive_const volume_Ω_ne_top volume_cyl_ne_top k) le_rfl))
      (ENNReal.add_lt_top.mpr ⟨hQ k, hQ 0⟩)
  have h2 : ∀ k : ℝ, linfL2Norm M0.Ω M0.T (fun _ _ => k) < ⊤ := fun k =>
    lt_of_le_of_lt (iInf_le_of_le aestronglyMeasurable_const
      (essSup_le_of_ae_le (eLpNorm (fun _ : E 2 => k) 2 (volume.restrict M0.Ω))
        (ae_of_all _ fun t => le_rfl))) (hΩ k)
  have h3 : ∀ k : ℝ, linfH1Norm M0.Ω M0.T (fun _ _ => k) < ⊤ := fun k =>
    lt_of_le_of_lt (iInf₂_le_of_le (fun _ _ _ => (0 : ℝ)) (hD k)
      (essSup_le_of_ae_le (eLpNorm (fun _ : E 2 => k) 2 (volume.restrict M0.Ω))
        (ae_of_all _ fun t => by simp [sliceNorm]))) (hΩ k)
  have h4 : ∀ k : ℝ, l2H1Norm M0.Ω M0.T (fun _ _ => k) < ⊤ := fun k =>
    lt_of_le_of_lt (iInf₂_le_of_le (fun _ _ _ => (0 : ℝ)) (hD k) (by simp)) (hQ k)
  simp only [xNorm, ENNReal.add_lt_top]
  exact ⟨⟨⟨⟨⟨h1 a, h3 a⟩, h2 b⟩, h4 b⟩, h2 c⟩, h4 c⟩

example : xNorm M0.Ω M0.T S0.φ S0.μ S0.σ < ⊤ :=
  xNorm_const_lt_top 0 _ 1

/-- The constant kernel `J ≡ 1` is admissible (with `J̃ ≡ 1`, `R₀ = 1` and `C_d = 1`). -/
theorem isAdmissibleKernel_one : IsAdmissibleKernel (fun _ : E 2 => (1 : ℝ)) := by
  refine ⟨contDiffOn_const, fun _ => 1, antitoneOn_const, fun _ _ => rfl,
    ⟨1, one_pos, Or.inl ?_, Or.inl ?_⟩, 1, one_pos, fun x _ => ?_⟩
  · simp only [deriv_const']
    exact monotoneOn_const
  · simp only [deriv_const, zero_div]
    exact monotoneOn_const
  · rw [iteratedFDeriv_const_of_ne (by norm_num : (3 : ℕ) ≠ 0)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- A witness that is not locally integrable on `Q` is never a weak spatial derivative, whatever
the integral identity gives. -/
theorem not_isWeakSpacePartial_inv :
    ¬ IsWeakSpacePartial M0.Ω M0.T 0 (fun _ _ => 0) (fun t _ => (t - 1 / 2)⁻¹) := by
  rintro ⟨-, hg, -⟩
  set K : Set (ℝ × E 2) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Metric.closedBall 0 (1 / 2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 _)
  have hKQ : K ⊆ cyl M0.Ω M0.T := by
    rintro ⟨t, x⟩ ⟨⟨ht1, ht2⟩, hx⟩
    refine ⟨⟨by linarith, ?_⟩, ?_⟩
    · change t < 1
      linarith
    · change x ∈ Metric.ball (0 : E 2) 1
      exact Metric.closedBall_subset_ball (by norm_num) hx
  have hI : IntegrableOn (fun p : ℝ × E 2 => (p.1 - 1 / 2)⁻¹) K :=
    hg.integrableOn_compact_subset hKQ hK
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  have h1 := hI.integral_prod_left
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
  have hpos : 0 < volume.real (Metric.closedBall (0 : E 2) (1 / 2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by norm_num)).ne'
      measure_closedBall_lt_top.ne
  have h2 : IntegrableOn (fun t : ℝ => (t - 1 / 2)⁻¹) (Icc (1 / 4) (3 / 4)) := by
    have := h1.div_const (volume.real (Metric.closedBall (0 : E 2) (1 / 2)))
    have hne := hpos.ne'
    refine this.congr (ae_of_all _ fun t => ?_)
    field_simp
  have h3 : IntervalIntegrable (fun t : ℝ => (t - 1 / 2)⁻¹) volume (1 / 4) (3 / 4) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr h2
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h | h
  · norm_num at h
  · exact h (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num)

end DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardIdentification
