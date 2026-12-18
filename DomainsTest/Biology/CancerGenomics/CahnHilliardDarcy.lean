/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcy
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
Tests for the Cahn–Hilliard–Darcy tumour model: the unit disc as a smooth domain, the
Flory–Huggins potential and its derivatives, a constant viscosity, the mean constraint on two
constant controls (one satisfies it, one does not), and non-vacuity witnesses for the state-system
hypotheses of
`WantedExt.Biology.CancerGenomics.CahnHilliardDarcyControlWanted.optimalDistributedControl`: an
admissible source and initial datum, a strong solution of the state system (the pure-mixture state
`φ ≡ 0` with `S = R = 0`), and an adjoint state.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcy

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.CancerGenomics.CahnHilliardDarcy

/-! ### The unit disc -/

theorem unitDisc_set : {x : E 2 | ‖x‖ ^ 2 - 1 < 0} = Metric.ball 0 1 := by
  ext x
  simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, sub_neg]
  exact sq_lt_one_iff₀ (norm_nonneg x)

/-- The unit disc `{x ∈ ℝ² | ‖x‖ < 1}`, with defining function `‖x‖² - 1`. -/
noncomputable def unitDisc : SmoothDomain where
  ρ x := ‖x‖ ^ 2 - 1
  smooth := (contDiff_norm_sq ℝ).sub contDiff_const
  regular x hx h := by
    have hx' : ‖x‖ ^ 2 = 1 := by linarith
    rw [fderiv_sub_const, fderiv_norm_sq_apply] at h
    have h' : (2 • innerSL ℝ x) x = (0 : E 2 →L[ℝ] ℝ) x := by rw [h]
    rw [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hx'] at h'
    norm_num at h'
  bounded := by
    rw [unitDisc_set]
    exact Metric.isBounded_ball
  connected := by
    rw [unitDisc_set]
    exact (convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos)

example : unitDisc.carrier = Metric.ball 0 1 := unitDisc_set

example : 0 < (volume unitDisc.carrier).toReal :=
  ENNReal.toReal_pos unitDisc.volume_carrier_pos.ne' unitDisc.volume_carrier_lt_top.ne

/-! ### The Flory–Huggins potential and the viscosity -/

example : IsSingularPotential (floryHuggins 1) 1 2 :=
  isSingularPotential_floryHuggins one_pos (by norm_num)

theorem floryHuggins_deriv_zero : deriv (floryHuggins 1) 0 = 0 := by
  rw [(floryHuggins_derivs 1 (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).1]
  simp

example : iteratedDeriv 2 (floryHuggins 1) 0 = 1 := by
  rw [(floryHuggins_derivs 1 (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)).2.1]
  norm_num

example : iteratedDeriv 2 (floryHuggins 1) (1 / 2) = 4 / 3 ∧
    iteratedDeriv 3 (floryHuggins 1) (1 / 2) = 16 / 9 ∧
    iteratedDeriv 4 (floryHuggins 1) (1 / 2) = 224 / 27 := by
  obtain ⟨-, h2, h3, h4⟩ := floryHuggins_derivs 1 (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)
  rw [h2, h3, h4]
  norm_num

example : (∀ s, potential (floryHuggins 1) 2 (-s) = potential (floryHuggins 1) 2 s) ∧
    iteratedDeriv 2 (floryHuggins 1) 0 - 2 < 0 := by
  obtain ⟨h1, -, h3, -⟩ := potential_floryHuggins_symmetric_curvature (Θ := 1) (Θ₀ := 2) one_pos
    (by norm_num)
  exact ⟨h1, h3⟩

theorem isViscosity_one : IsViscosity (fun _ => 1) 1 1 := by
  refine ⟨contDiff_const, one_pos, fun s => ?_⟩
  simp [iteratedDeriv_succ]

example : ¬ ∀ s : ℝ, 1 ≤ s ∧ s ≤ 2 ∧ 1 ≤ deriv (fun s : ℝ => s) s :=
  not_literal_viscosity_bounds differentiable_id one_pos

/-! ### The model with the unit disc, `T = 1`, Flory–Huggins potential and unit viscosity -/

/-- The model on the unit disc over `(0, 1)` with `F = floryHuggins 1`, `Θ₀ = 2` and `ν ≡ 1`. -/
noncomputable def M₀ : Model := ⟨unitDisc, 1, floryHuggins 1, 2, fun _ => 1⟩

instance : IsFiniteMeasure (volume.restrict M₀.Ω.carrier) :=
  isFiniteMeasure_restrict.2 M₀.Ω.volume_carrier_lt_top.ne

theorem l2_zero (μ : Measure (ℝ × E 2)) : MemLp (Function.uncurry (0 : ℝ → E 2 → ℝ)) 2 μ :=
  (MemLp.zero : MemLp (0 : ℝ × E 2 → ℝ) 2 μ)

theorem spatialMean_const (c : ℝ) : spatialMean M₀.Ω.carrier (fun _ => c) = c := by
  have h := ENNReal.toReal_pos M₀.Ω.volume_carrier_pos.ne' M₀.Ω.volume_carrier_lt_top.ne
  simp only [spatialMean, setIntegral_const, smul_eq_mul, Measure.real]
  field_simp

example : M₀.IsSource 0 :=
  ⟨memLqSobolev_zero 2 1 2 _ _, ae_of_all _ fun _ => by simp, memH1TimeSobolev_zero 0 _ _⟩

theorem isInitialDatum_zero : M₀.IsInitialDatum 0 := by
  refine ⟨memSobolevOn_zero 2 2 _, hasZeroNormalDerivOn_zero _, ?_, ae_of_all _ fun _ => by simp,
    0, isWeakLaplacianOn_zero _, ?_⟩
  · simp [spatialMean]
  · have : (fun x : E 2 => -(0 : E 2 → ℝ) x + deriv M₀.F ((0 : E 2 → ℝ) x)) = 0 := by
      funext x
      simp [M₀, floryHuggins_deriv_zero]
    rw [this]
    exact memSobolevOn_zero 1 2 _

/-! ### The mean constraint (3.3) on constant controls -/

example : M₀.MeanConstraint 0 (fun _ _ => 1 / 2) (1 / 4) := by
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  have h0 : spatialMean M₀.Ω.carrier 0 = 0 := by simp [spatialMean]
  simp only [spatialMean_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [h0, zero_add, abs_of_nonneg (by linarith [ht'.1])]
  linarith [ht'.2]

example : ¬ M₀.MeanConstraint 0 (fun _ _ => 1) (1 / 4) := by
  intro h
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  simp only [spatialMean_const] at h1
  simp [spatialMean] at h1
  norm_num at h1

/-! ### Non-vacuity of the control problem's hypotheses -/

/-- The pure-mixture state `u = P = φ = μ = 0`. -/
def zeroState : State := ⟨0, 0, 0, 0⟩

/-- The zero adjoint state. -/
def zeroAdjoint : Adjoint := ⟨0, 0, 0, 0⟩

/-- With `S = R = 0` and `φ₀ = 0`, the zero state is a strong solution: `μ = Ψ'(0) = F'(0) = 0`. -/
theorem isStrongSolution_zero : M₀.IsStrongSolution 0 0 0 zeroState := by
  refine ⟨fun i => memLqSobolev_zero _ _ _ _ _, memLqSobolev_zero _ _ _ _ _,
    ae_of_all _ fun _ => by simp [zeroState], memCSobolev_zero _ _ _,
    memLqSobolev_zero _ _ _ _ _, memH1TimeSobolev_zero _ _ _, memCSobolev_zero _ _ _,
    memLqSobolev_zero _ _ _ _ _, by simp [zeroState, dualTimeDerivNorm_zero], ?_,
    ae_of_all _ fun _ => by simp [zeroState], 0, 0, 0, 0, 0, 0, 0,
    fun i => ⟨l2_zero _, l2_zero _, l2_zero _, fun j => l2_zero _⟩, l2_zero _, l2_zero _,
    l2_zero _, ae_of_all _ fun t => ⟨fun i => ⟨isWeakDerivOn_zero _ _, isWeakDerivOn_zero _ _,
      isWeakDerivOn_zero _ _, fun j => isWeakDerivOn_zero _ _⟩, isWeakLaplacianOn_zero _,
      isWeakLaplacianOn_zero _⟩, isWeakTimeDerivOn_zero _ _, ae_of_all _ fun q => ?_,
    ae_of_all _ fun t => ⟨hasZeroNormalComponentOn_zero _, hasZeroNormalDerivOn_zero _,
      hasZeroNormalDerivOn_zero _⟩, ae_of_all _ fun x => rfl⟩
  · intro p _ _
    exact memLqSobolev_top_const (g := fun _ => iteratedDeriv 2 M₀.F 0 - M₀.Θ₀)
      (memSobolevOn_zero_order (memLp_const _) (locallyIntegrableOn_const _))
  · simp [zeroState, M₀, floryHuggins_deriv_zero]

/-- With `φ* = 0`, `α₁ = 0` and target `φ_Q = 0`, the zero adjoint state solves the adjoint system
for every `α₂`. -/
theorem isAdjointState_zero (α₂ : ℝ) : M₀.IsAdjointState 0 α₂ 0 0 zeroState zeroAdjoint := by
  refine ⟨memCSobolev_zero _ _ _, memLqSobolev_zero _ _ _ _ _,
    by simp [zeroAdjoint, dualTimeDerivNorm_zero], memLqSobolev_zero _ _ _ _ _,
    fun i => memLqSobolev_zero _ _ _ _ _, memLqSobolev_zero _ _ _ _ _,
    ae_of_all _ fun _ => by simp [zeroAdjoint], 0, 0, 0, 0, 0, 0, 0, 0, 0,
    fun i => ⟨l2_zero _, l2_zero _, l2_zero _, l2_zero _, l2_zero _,
      fun j => l2_zero _⟩, l2_zero _, l2_zero _, l2_zero _,
    ae_of_all _ fun t => ⟨fun i => ⟨isWeakDerivOn_zero _ _, isWeakDerivOn_zero _ _,
      isWeakDerivOn_zero _ _, isWeakDerivOn_zero _ _, isWeakDerivOn_zero _ _,
      fun j => isWeakDerivOn_zero _ _⟩, isWeakLaplacianOn_zero _, isWeakLaplacianOn_zero _,
      isWeakLaplacianOn_zero _⟩, ae_of_all _ fun q => ?_,
    ae_of_all _ fun t => ⟨hasZeroNormalDerivOn_zero _, hasZeroNormalComponentOn_zero _,
      hasZeroNormalDerivOn_zero _⟩, ae_of_all _ fun x => by simp [zeroAdjoint, zeroState],
    fun ψ _ => by simp [zeroAdjoint, zeroState]⟩
  simp [zeroAdjoint, zeroState]

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcy
