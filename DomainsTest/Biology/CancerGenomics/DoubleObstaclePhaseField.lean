/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DoubleObstaclePhaseField
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Tests for the double-obstacle phase-field tumor control model

* A concrete problem on the unit ball satisfying every hypothesis of `Problem.Assumptions`
  (with `P = h = F₂ = 0` and zero initial data).
* Joint non-vacuity of the optimality hypotheses: with `b₁ = b₂ = 0`, the zero control with the
  zero state is optimal, and the zero adjoint quadruple with the zero subgradient solves the
  limit adjoint system and the variational inequality. This joint witness is degenerate (all
  fields vanish); it shows the predicates are satisfiable together, not that they are
  satisfiable with nonzero solutions.
* Junk rejection: a time-derivative witness `t⁻¹`, which is not in `L²(Q)`, is rejected by
  `IsWeakTimeDeriv`, whatever the integral identity says.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.DoubleObstaclePhaseField

open MeasureTheory Set Filter
open Domains.Biology.CancerGenomics.DoubleObstaclePhaseField
open MathlibExt.Analysis.Optimization.DirectionalSparsity

/-- The open unit ball of `ℝ³`, written as the sublevel set `{‖x‖² - 1 < 0}`. -/
def unitBall : Set Space := {x | ‖x‖ ^ 2 - 1 < 0}

theorem unitBall_eq : unitBall = Metric.ball 0 1 := by
  ext x
  simp only [unitBall, mem_ofPred_eq, Metric.mem_ball, dist_zero_right, sub_neg]
  exact sq_lt_one_iff₀ (norm_nonneg x)

/-- A concrete problem: the unit ball, `T = α = β = χ = 1`, `P = h = F₂ = 0`, zero initial data and
targets, control bounds `[-1, 1]`, `b₀ = κ = 1` and `b₁ = b₂ = 0`. -/
noncomputable def zeroProblem : Problem where
  Ω := unitBall
  T := 1
  α := 1
  β := 1
  χ := 1
  P := fun _ => 0
  h := fun _ => 0
  F₂ := fun _ => 0
  μ₀ := 0
  φ₀ := 0
  σ₀ := 0
  uLo := fun _ => -1
  uHi := fun _ => 1
  b₀ := 1
  b₁ := 0
  b₂ := 0
  κ := 1
  φQ := 0
  φΩ := 0

private theorem memH1On_zero : MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On
    unitBall (0 : Space → ℝ) :=
  ⟨MemLp.zero, fun _ => ⟨0, MemLp.zero, fun _ _ => by simp⟩⟩

/-- The concrete problem satisfies every hypothesis of the model. -/
theorem zeroProblem_assumptions : zeroProblem.Assumptions where
  isOpen := isOpen_lt (by fun_prop) continuous_const
  isBounded := by
    change Bornology.IsBounded unitBall
    rw [unitBall_eq]; exact Metric.isBounded_ball
  isConnected := by
    change IsConnected unitBall
    rw [unitBall_eq]; exact (convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos)
  smoothBoundary := by
    refine ⟨fun x => ‖x‖ ^ 2 - 1, contDiff_norm_sq ℝ |>.sub contDiff_const, rfl, fun x hx => ?_⟩
    have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).fderiv
    rw [hd]
    intro h0
    have h1 := congrArg (fun L => L x) h0
    simp only [smul_apply, coe_innerSL_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id, id_eq, nsmul_eq_mul, Nat.cast_ofNat,
      zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true,
      pow_eq_zero_iff, norm_eq_zero, false_or] at h1
    rw [h1] at hx
    simp at hx
  T_pos := one_pos
  α_pos := one_pos
  β_pos := one_pos
  χ_pos := one_pos
  F₂_contDiff := contDiff_const
  F₂_deriv_lipschitz := ⟨0, by
    rw [show deriv zeroProblem.F₂ = fun _ => (0 : ℝ) from deriv_const' 0]
    exact LipschitzWith.const 0⟩
  P_contDiff := contDiff_const
  P_bounded := fun k _ => ⟨0, fun y => by simp [zeroProblem]⟩
  P_nonneg := fun _ => le_rfl
  h_contDiff := contDiff_const
  h_bounded := fun k _ => ⟨0, fun y => by simp [zeroProblem]⟩
  h_nonneg := fun _ => le_rfl
  uLo_lt_uHi := fun _ => by norm_num [zeroProblem]
  b₀_pos := one_pos
  b₁_nonneg := le_rfl
  b₂_nonneg := le_rfl
  κ_nonneg := zero_le_one
  φΩ_memLp := MemLp.zero
  φQ_memLp := MemLp.zero
  μ₀_mem := ⟨memH1On_zero, MemLp.zero⟩
  σ₀_mem := ⟨memH1On_zero, MemLp.zero⟩
  φ₀_mem := ⟨MemLp.zero, 0, 0, fun _ => ⟨MemLp.zero, fun _ _ => by simp [zeroProblem]⟩,
    fun _ _ => ⟨MemLp.zero, fun _ _ => by simp⟩, fun _ _ _ => by simp⟩
  φ₀_separated := ⟨1 / 2, by norm_num, ae_of_all _ fun x => by simp [zeroProblem]⟩

/-- The zero state. -/
def zeroState : State := ⟨0, 0, 0, 0⟩

private theorem memLinftyL2_zero : MemLinftyL2 1 unitBall 0 :=
  ⟨aestronglyMeasurable_const, 0, by simp, ae_of_all _ fun t => by simp⟩

private theorem isWeakSpaceDeriv_zero (i : Fin 3) : IsWeakSpaceDeriv 1 unitBall i 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ _ => by simp⟩

private theorem isL2ContinuousOn_zero : IsL2ContinuousOn 1 unitBall 0 :=
  fun _ _ => ⟨MemLp.zero', by simpa using tendsto_const_nhds⟩

/-- The zero state is a weak state of the concrete problem for the zero control. -/
theorem zeroProblem_isWeakState : zeroProblem.IsWeakState 0 zeroState := by
  refine ⟨0, 0, 0, 0, 0, ⟨MemLp.zero, MemLp.zero, fun _ _ => by simp [zeroState]⟩,
    memLinftyL2_zero, fun _ => memLinftyL2_zero, ⟨fun i => isWeakSpaceDeriv_zero i,
      fun _ j => isWeakSpaceDeriv_zero j, fun _ _ => by simp⟩, memLinftyL2_zero,
    fun i => isWeakSpaceDeriv_zero i, memLinftyL2_zero, fun i => isWeakSpaceDeriv_zero i,
    MemLp.zero, isL2ContinuousOn_zero, isL2ContinuousOn_zero, isL2ContinuousOn_zero,
    fun _ _ => by simp [zeroState, zeroProblem], ae_of_all _ fun z => ?_,
    fun _ _ => by simp [zeroState, zeroProblem], ae_of_all _ fun x => by
      simp [zeroState, zeroProblem]⟩
  refine ⟨by simp [zeroState, zeroProblem], ⟨by norm_num [zeroState], fun y _ => by
    simp [zeroState]⟩⟩

private theorem timeL1L2Norm_nonneg (v : ℝ × Space → ℝ) :
    0 ≤ timeL1L2Norm (volume.restrict (Ioo 0 zeroProblem.T)) (volume.restrict zeroProblem.Ω) v :=
  integral_nonneg fun _ => sliceNorm_nonneg _ _ _

private theorem sparsity_zero : zeroProblem.sparsity 0 = 0 := by
  simp [Problem.sparsity, timeL1L2Norm, sliceNorm]

private theorem sparsity_nonneg (v : Fin 2 → ℝ × Space → ℝ) : 0 ≤ zeroProblem.sparsity v :=
  add_nonneg (timeL1L2Norm_nonneg _) (timeL1L2Norm_nonneg _)

/-- With `b₁ = b₂ = 0`, the zero control with the zero state is optimal for the concrete
problem. -/
theorem zeroProblem_isOptimalControl : zeroProblem.IsOptimalControl 0 zeroState := by
  refine ⟨fun i => ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by
    simp [zeroProblem]⟩, zeroProblem_isWeakState, fun v S' _ _ => ?_⟩
  have h0 : zeroProblem.cost zeroState.φ 0 = 0 := by
    rw [Problem.cost, sparsity_zero]
    simp [zeroProblem, zeroState]
  rw [h0]
  have hint : 0 ≤ ∫ z, (v 0 z ^ 2 + v 1 z ^ 2) ∂cylinder zeroProblem.T zeroProblem.Ω :=
    integral_nonneg fun _ => by positivity
  have hs := sparsity_nonneg v
  simp only [Problem.cost]
  simp only [zeroProblem] at hint hs ⊢
  nlinarith

/-- The zero adjoint quadruple solves the limit adjoint system at the zero control. -/
theorem zeroProblem_isLimitAdjoint :
    zeroProblem.IsLimitAdjoint 0 zeroState ⟨0, 0, 0, fun _ => 0⟩ := by
  refine ⟨0, 0, 0, 0, 0, 0, 0, ⟨MemLp.zero, MemLp.zero, fun _ _ => by simp⟩, memLinftyL2_zero,
    fun _ => memLinftyL2_zero, ⟨fun i => isWeakSpaceDeriv_zero i,
      fun _ j => isWeakSpaceDeriv_zero j, fun _ _ => by simp⟩, MemLp.zero,
    isL2ContinuousOn_zero, ⟨MemLp.zero, MemLp.zero, fun _ _ => by simp⟩, memLinftyL2_zero,
    fun _ => memLinftyL2_zero, ⟨fun i => isWeakSpaceDeriv_zero i,
      fun _ j => isWeakSpaceDeriv_zero j, fun _ _ => by simp⟩, MemLp.zero,
    isL2ContinuousOn_zero, memLinftyL2_zero, fun i => isWeakSpaceDeriv_zero i,
    ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp [zeroState, zeroProblem],
    fun _ _ => by simp [zeroState, zeroProblem], fun _ _ => by simp [zeroState, zeroProblem],
    ae_of_all _ fun _ => by simp⟩

/-- The zero subgradient lies in `∂g(0)`. -/
theorem zeroProblem_isSparsitySubgradient : zeroProblem.IsSparsitySubgradient 0 0 :=
  ⟨fun _ => MemLp.zero, fun v _ => by simpa [sparsity_zero] using sparsity_nonneg v⟩

/-- The zero control, zero adjoint and zero subgradient satisfy the variational inequality. -/
theorem zeroProblem_satisfiesVI : zeroProblem.SatisfiesVI 0 zeroState.φ 0 0 0 :=
  fun _ _ => by simp [zeroProblem]

/-- All hypotheses of `ae_sliceNorm_eq_zero_iff_of_variationalInequality` hold at the zero
witness, together with optimality and the limit adjoint system. -/
example : ∀ᵐ t ∂(volume.restrict (Ioo 0 zeroProblem.T)),
    (sliceNorm (volume.restrict zeroProblem.Ω) ((0 : Fin 2 → ℝ × Space → ℝ) 0) t = 0 ↔
      sliceNorm (volume.restrict zeroProblem.Ω)
        (fun z => zeroProblem.h (zeroState.φ z) * (0 : ℝ × Space → ℝ) z) t ≤ zeroProblem.κ) ∧
    (sliceNorm (volume.restrict zeroProblem.Ω) ((0 : Fin 2 → ℝ × Space → ℝ) 1) t = 0 ↔
      sliceNorm (volume.restrict zeroProblem.Ω) (0 : ℝ × Space → ℝ) t ≤ zeroProblem.κ) :=
  ae_sliceNorm_eq_zero_iff_of_variationalInequality zeroProblem
    zeroProblem_assumptions.isBounded one_pos zero_le_one
    (fun _ => ⟨by norm_num [zeroProblem], by norm_num [zeroProblem]⟩)
    zeroProblem_isOptimalControl.1 (by simp [zeroProblem]) MemLp.zero
    zeroProblem_isSparsitySubgradient zeroProblem_satisfiesVI

/-- The function `(t, x) ↦ t⁻¹` is not in `L²` of the cylinder `(0, 1) × B(0, 1)`. -/
theorem not_memLp_inv_time :
    ¬ MemLp (fun z : ℝ × Space => z.1 ^ (-1 : ℝ)) 2 (cylinder 1 unitBall) := by
  intro h
  have hi := h.integrable_sq.integral_prod_left
  simp only [integral_const, smul_eq_mul] at hi
  have hfin : volume unitBall < ⊤ := by
    rw [unitBall_eq]; exact measure_ball_lt_top
  have hpos : 0 < volume.real unitBall := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by rw [unitBall_eq]; exact (Metric.measure_ball_pos _ _ one_pos).ne')
      hfin.ne
  have hI : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioo 0 1) := by
    have := hi.const_mul (volume.real unitBall)⁻¹
    refine IntegrableOn.congr_fun this (fun t ht => ?_) measurableSet_Ioo
    simp only [Measure.real, Measure.restrict_apply_univ] at *
    have ht0 : 0 < t := ht.1
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    field_simp
    norm_num
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 hI
  norm_num at this

/-- A time-derivative witness outside `L²(Q)` is rejected by `IsWeakTimeDeriv`. -/
theorem not_isWeakTimeDeriv_inv_time (u : ℝ × Space → ℝ) :
    ¬ IsWeakTimeDeriv 1 unitBall u (fun z => z.1 ^ (-1 : ℝ)) :=
  fun h => not_memLp_inv_time h.2.1

end DomainsTest.Biology.CancerGenomics.DoubleObstaclePhaseField

end
