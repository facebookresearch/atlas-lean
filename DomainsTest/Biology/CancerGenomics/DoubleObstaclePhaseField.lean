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
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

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
* Concrete values: the coordinate functions have time and spatial derivatives `1`; a nonzero
  smooth bump is an interior, a Neumann and a `𝒬` test function; `qNorm` of a constant `c` is
  `2 |c| (meas Q)^{1/2}`, positive for `c ≠ 0`; `∂I_{[-1,1]}(1) = [0, ∞)`, `∂I_{[-1,1]}(r) ⊆ {0}`
  for `|r| < 1`, and `∂I_{[-1,1]}(2) = ∅`.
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

/-! ### Concrete values of the operators, test functions, `qNorm` and `∂I_{[-1,1]}` -/

/-- The time coordinate has time derivative `1`. -/
theorem timeDeriv_fst (z : ℝ × Space) : timeDeriv (fun w : ℝ × Space => w.1) z = 1 := by
  have h : (fun w : ℝ × Space => w.1) = ⇑(ContinuousLinearMap.fst ℝ ℝ Space) := rfl
  rw [timeDeriv, h, ContinuousLinearMap.fderiv]
  rfl

/-- The `i`-th space coordinate has `i`-th spatial derivative `1`. -/
theorem spaceDeriv_coord (i : Fin 3) (z : ℝ × Space) :
    spaceDeriv i (fun w : ℝ × Space => w.2 i) z = 1 := by
  have h : (fun w : ℝ × Space => w.2 i) =
      ⇑((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space)) := by
    funext w; simp
  rw [spaceDeriv, h, ContinuousLinearMap.fderiv]
  simp

/-- A smooth bump centered at `(1/2, 0)` with radii `1/8` and `1/4`. -/
noncomputable def bump : ContDiffBump ((1 / 2 : ℝ), (0 : Space)) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

theorem bump_tsupport_subset : tsupport bump ⊆ Ioo 0 1 ×ˢ unitBall := by
  have hr : bump.rOut = 1 / 4 := rfl
  rw [bump.tsupport_eq, hr]
  intro z hz
  rw [Metric.mem_closedBall, Prod.dist_eq] at hz
  have h1 := (le_max_left _ _).trans hz
  have h2 := (le_max_right _ _).trans hz
  rw [Real.dist_eq] at h1
  rw [dist_zero_right] at h2
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  simp only [unitBall, mem_ofPred_eq]
  nlinarith [norm_nonneg z.2]

/-- The bump is a nonzero interior test function on `(0, 1) × B(0, 1)`. -/
theorem bump_isInteriorTest : IsInteriorTest 1 unitBall bump :=
  ⟨bump.contDiff, bump.hasCompactSupport, bump_tsupport_subset⟩

/-- The bump is a Neumann test function for `T = 1`. -/
theorem bump_isNeumannTest : IsNeumannTest 1 bump :=
  ⟨bump.contDiff, bump.hasCompactSupport,
    bump_tsupport_subset.trans (prod_mono le_rfl (subset_univ _))⟩

/-- The bump is a test function for `𝒬`. -/
theorem bump_isQTest : Problem.IsQTest bump := by
  refine ⟨bump.contDiff, bump.hasCompactSupport, fun t ht x => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := (bump_tsupport_subset hmem).1.1
  simp only at this
  linarith

/-- The bump is nonzero: it equals `1` at its center. -/
theorem bump_center : bump ((1 / 2 : ℝ), (0 : Space)) = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

/-- `qNorm` of a constant `c` is `2 |c| (meas Q)^{1/2}`. -/
theorem qNorm_const (c : ℝ) : zeroProblem.qNorm (fun _ => c) =
    2 * |c| * √((cylinder 1 unitBall).real univ) := by
  have h1 : timeDeriv (fun _ : ℝ × Space => c) = fun _ => 0 := by
    funext z; simp [timeDeriv]
  have h2 : ∀ i, spaceDeriv i (fun _ : ℝ × Space => c) = fun _ => 0 := fun i => by
    funext z; simp [spaceDeriv]
  have e : ∀ m : ℝ, 0 ≤ m → √(m * c ^ 2) + √(m * c ^ 2) = 2 * |c| * √m := fun m hm => by
    rw [Real.sqrt_mul hm, Real.sqrt_sq_eq_abs]; ring
  simp only [Problem.qNorm, h1, h2]
  simp only [zeroProblem, integral_const, smul_eq_mul]
  simpa using e _ measureReal_nonneg

/-- `qNorm` is positive on a nonzero constant. -/
theorem qNorm_const_pos {c : ℝ} (hc : c ≠ 0) : 0 < zeroProblem.qNorm (fun _ => c) := by
  rw [qNorm_const]
  have hball : 0 < volume unitBall := by
    rw [unitBall_eq]; exact Metric.measure_ball_pos _ _ one_pos
  have hfin : volume unitBall < ⊤ := by
    rw [unitBall_eq]; exact measure_ball_lt_top
  have hm : 0 < (cylinder 1 unitBall).real univ := by
    rw [measureReal_def, cylinder, ← univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
    refine ENNReal.toReal_pos ?_ ?_
    · simpa using hball.ne'
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have := abs_pos.2 hc
  positivity

/-- At `r = 1`, `s ∈ ∂I_{[-1,1]}(1)` exactly when `s ≥ 0`. -/
theorem memObstacleSubdiff_one_iff (s : ℝ) : MemObstacleSubdiff 1 s ↔ 0 ≤ s := by
  constructor
  · rintro ⟨-, h⟩
    have := h (-1) ⟨le_rfl, by norm_num⟩
    linarith
  · intro hs
    refine ⟨⟨by norm_num, le_rfl⟩, fun y hy => ?_⟩
    nlinarith [hy.2]

/-- For `|r| < 1`, the only element of `∂I_{[-1,1]}(r)` is `0`. -/
theorem eq_zero_of_memObstacleSubdiff {r s : ℝ} (hr : |r| < 1) (h : MemObstacleSubdiff r s) :
    s = 0 := by
  obtain ⟨-, h⟩ := h
  have h1 := h 1 ⟨by norm_num, le_rfl⟩
  have h2 := h (-1) ⟨le_rfl, by norm_num⟩
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  rcases lt_trichotomy s 0 with hs | hs | hs
  · nlinarith
  · exact hs
  · nlinarith

/-- `∂I_{[-1,1]}(2)` is empty. -/
theorem not_memObstacleSubdiff_two (s : ℝ) : ¬ MemObstacleSubdiff 2 s := fun h => by
  have := h.1.2
  norm_num at this

end DomainsTest.Biology.CancerGenomics.DoubleObstaclePhaseField

end
