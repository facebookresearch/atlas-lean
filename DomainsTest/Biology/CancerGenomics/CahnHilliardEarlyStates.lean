/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith

/-!
# Tests for the Cahn–Hilliard–reaction–diffusion tumour model

* A concrete model (`witness`): the unit disc in `ℝ²`, `T = 1`, `χ = 1`, the convex quartic
  potential `F(y) = y⁴/4 + y²/2`, `P ≡ 1`, `h ≡ 1` and `c ≡ 0`. It satisfies the standing
  hypotheses A1–A6 and the extra hypotheses of each deferred theorem
  (`F ∈ C⁴`, `P, h ∈ C¹`, `q = 1`, `χ² < 2`; `s = 4`, `P, h ∈ W^{2,∞}`).
* The constant state `(φ, μ, σ) = (1, 1, 1)` is a strong (hence weak) solution of that model
  with initial data `(1, 1)`, which are admissible and lie in `W × H¹(Ω)`. It is a spatially
  homogeneous equilibrium, so its gradients vanish.
* At that constant state, the zero triple solves the linearised system with zero increments
  (`linCoeff` vanishes there, and the zero function lies in `L²(0, T; W)`), and it solves the
  adjoint system whenever the final data vanish (zero weights, or measurements equal to the
  final state).
* The `L²` requirement of `IsL2WeakDerivOn` rejects the non-`L²` constant `1` on `ℝ¹`, although
  the integral identity holds for it.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardEarlyStates

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

/-- The concrete model data. -/
noncomputable def witness : Data 2 where
  Ω := Metric.ball 0 1
  T := 1
  χ := 1
  F := fun y => y ^ 4 / 4 + y ^ 2 / 2
  P := fun _ => 1
  h := fun _ => 1
  c := fun _ _ => 0

theorem deriv_witness_F : deriv witness.F = fun y => y ^ 3 + y := by
  funext y
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) ((4 : ℕ) * y ^ (4 - 1) / 4) y :=
    HasDerivAt.div_const (hasDerivAt_pow 4 y) 4
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 : ℕ) * y ^ (2 - 1) / 2) y :=
    HasDerivAt.div_const (hasDerivAt_pow 2 y) 2
  rw [show witness.F = fun y => y ^ 4 / 4 + y ^ 2 / 2 from rfl,
    HasDerivAt.deriv (HasDerivAt.fun_add h4 h2)]
  push_cast
  ring

theorem deriv_deriv_witness_F : deriv (deriv witness.F) = fun y => 3 * y ^ 2 + 1 := by
  rw [deriv_witness_F]
  funext y
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3 + x) ((3 : ℕ) * y ^ (3 - 1) + 1) y :=
    HasDerivAt.add (hasDerivAt_pow 3 y) (hasDerivAt_id' y)
  rw [HasDerivAt.deriv h3]
  push_cast
  ring

theorem contDiff_witness_F (k : ℕ) : ContDiff ℝ k witness.F := by
  change ContDiff ℝ k fun y : ℝ => y ^ 4 / 4 + y ^ 2 / 2
  fun_prop

theorem volume_ball_lt_top : volume (Metric.ball (0 : E 2) 1) < ⊤ := measure_ball_lt_top

theorem hasC2Boundary_ball : HasC2Boundary (Metric.ball (0 : E 2) 1) := by
  refine ⟨fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  · intro x hx h0
    have hd : HasFDerivAt (fun x : E 2 => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv] at h0
    have h1 : (2 • innerSL ℝ x) x = (0 : E 2 →L[ℝ] ℝ) x := by rw [h0]
    rw [show (2 • innerSL ℝ x) x = 2 * ‖x‖ ^ 2 by simp] at h1
    have : ‖x‖ ^ 2 = 1 := by linarith
    rw [this] at h1
    norm_num at h1

theorem splitConvexA4_witness : SplitConvexA4 witness.F 4 := by
  refine ⟨witness.F, fun _ => 0, contDiff_witness_F 2, contDiff_const, by funext y; simp, 3, 1, 0,
    by norm_num, by norm_num, le_rfl, fun y => ?_⟩
  have hp : |y| ^ ((4 : ℝ) - 2) = y ^ 2 := by
    rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two, sq_abs]
  rw [deriv_deriv_witness_F, hp]
  refine ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y], by simp⟩

theorem growthA5_witness : GrowthA5 witness.P 1 :=
  ⟨1, one_pos, fun y => ⟨zero_le_one, by
    have := Real.rpow_nonneg (abs_nonneg y) 1
    change (1 : ℝ) ≤ 1 * (1 + |y| ^ (1 : ℝ))
    linarith⟩⟩

theorem isW2Infty_one : IsW2Infty fun _ : ℝ => (1 : ℝ) := by
  have hd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
  refine ⟨contDiff_const, ⟨1, by simp⟩, ⟨0, by simp [hd]⟩, ⟨0, ?_⟩⟩
  rw [hd]
  exact LipschitzWith.const 0

/-- **Non-vacuity of the standing hypotheses.** The concrete model satisfies A1–A6. -/
theorem standingAssumptions_witness : StandingAssumptions witness where
  dim := Or.inl rfl
  T_pos := by norm_num [witness]
  χ_nonneg := by norm_num [witness]
  isOpen := Metric.isOpen_ball
  isBounded := Metric.isBounded_ball
  c2Boundary := hasC2Boundary_ball
  F_contDiff := contDiff_witness_F 2
  F_lower := ⟨2, 9 / 4, by norm_num [witness], by norm_num, fun y => by
    change 2 * y ^ 2 - 9 / 4 ≤ y ^ 4 / 4 + y ^ 2 / 2
    nlinarith [sq_nonneg (y ^ 2 - 3)]⟩
  F_deriv := ⟨4, 2, by norm_num, by norm_num, fun y => by
    rw [deriv_witness_F]
    change |y ^ 3 + y| ≤ 4 * (y ^ 4 / 4 + y ^ 2 / 2) + 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y - 1), sq_nonneg (y + 1),
      sq_nonneg y, sq_nonneg (y ^ 2 + y), sq_nonneg (y ^ 2 - y)]⟩
  F_split := ⟨4, ⟨by norm_num, by norm_num⟩, splitConvexA4_witness⟩
  P_continuous := continuous_const
  P_growth := ⟨1, ⟨le_rfl, by norm_num⟩, growthA5_witness⟩
  h_continuous := continuous_const
  h_bounded := ⟨1, fun y => by simp [witness]⟩
  c_memLp := memLp_top_const 0

/-- **Non-vacuity of the extra hypotheses.** The concrete model also satisfies the extra
hypotheses of backward uniqueness (`F ∈ C⁴`, `P, h ∈ C¹`, `GrowthA5 P q` with `q ∈ [1, 2]`,
`χ² < 2`) and of the optimality system (`F ∈ C³`, `SplitConvexA4 F s` with `s ∈ [2, 4]`,
`P, h ∈ W^{2,∞}`). -/
theorem extra_hypotheses_witness :
    (ContDiff ℝ 4 witness.F ∧ ContDiff ℝ 1 witness.P ∧ ContDiff ℝ 1 witness.h ∧
      (∃ q ∈ Icc (1 : ℝ) 2, GrowthA5 witness.P q) ∧ witness.χ ^ 2 < 2) ∧
    (ContDiff ℝ 3 witness.F ∧ (∃ s ∈ Icc (2 : ℝ) 4, SplitConvexA4 witness.F s) ∧
      IsW2Infty witness.P ∧ IsW2Infty witness.h) :=
  ⟨⟨contDiff_witness_F 4, contDiff_const, contDiff_const,
      ⟨1, ⟨le_rfl, by norm_num⟩, growthA5_witness⟩, by norm_num [witness]⟩,
    ⟨contDiff_witness_F 3, ⟨4, ⟨by norm_num, le_rfl⟩, splitConvexA4_witness⟩, isW2Infty_one,
      isW2Infty_one⟩⟩

/-- **A strong solution of the concrete model.** The constant state `(1, 1, 1)` is a strong
solution with initial data `(1, 1)`. -/
theorem isStrongSolution_witness :
    IsStrongSolution witness (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => 1) :=
  isStrongSolution_const witness volume_ball_lt_top (by norm_num [witness])
    (by simp [proliferation, witness]) (by rw [deriv_witness_F]; norm_num [witness])
    (fun t x => by simp [witness])

/-- **A weak solution from admissible data.** The initial data `(1, 1)` are admissible, and the
constant state `(1, 1, 1)` is a weak solution with these data. -/
theorem admissible_weakSolution_witness :
    IsAdmissible witness.Ω (fun _ => 1) (fun _ _ => 0) (fun _ => 1) ∧
      IsWeakSolution witness (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1)
        (fun _ _ => 1) :=
  ⟨isAdmissible_const volume_ball_lt_top ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
    isStrongSolution_witness.1⟩

/-- **Regular initial data.** The initial data `(1, 1)` lie in `W × H¹(Ω)`. -/
theorem regular_data_witness :
    MemNeumannH2 witness.Ω (fun _ => 1) (fun _ _ => 0) (fun _ => 0) ∧
      IsWeakGradient witness.Ω (fun _ => 1) (fun _ _ => 0) :=
  ⟨memNeumannH2_const volume_ball_lt_top 1, isWeakGradient_const volume_ball_lt_top 1⟩

/-- **The Tikhonov functional at the witness.** With measurements `φm = σm = 1`, weights
`l₁ = l₂ = a₁ = a₂ = 1` and the witness data, the functional equals `|Ω| (F(1) + 1/2)`. -/
theorem tikhonovCost_witness :
    tikhonovCost witness.Ω witness.F 1 1 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
      volume.real witness.Ω * (witness.F 1 + 1 / 2) := by
  simp only [tikhonovCost, ginzburgLandau_const, sub_self]
  simp [witness]
  ring

/-- **The constant state in `L²(0, T; W)`.** The constant `1` with the zero gradient and the
zero Laplacian lies in `L²(0, T; W)` for the concrete model. -/
theorem isL2W_witness :
    IsL2W witness.Ω witness.T (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ => 0) :=
  isL2W_const volume_ball_lt_top witness.T 1

/-- **The linearisation coefficient at the constant state.** For the concrete model and the
reference values `(1, 1, 1)`, `linCoeff = P'(1) (1 + χ (1 - 1) - 1) = 0`. -/
theorem linCoeff_witness : linCoeff witness 1 1 1 = 0 := by
  simp [linCoeff, witness]

/-- **The zero linearised solution at the constant state.** For the concrete model, the
reference state `(1, 1, 1)` and zero increments, the zero triple solves the linearised system,
with zero gradients and the zero Laplacian. -/
theorem isLinearizedSolution_witness_zero :
    IsLinearizedSolution witness (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0)
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have hfin : volume witness.Ω < ⊤ := volume_ball_lt_top
  obtain ⟨-, hρ, hc⟩ := const_mem_spaces hfin witness.T 1 0
  refine ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, hc, hc, ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ => rfl, isL2W_const hfin witness.T 0, hρ.1, hρ,
    ae_of_all _ fun _ => by simp, fun _ _ => ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩⟩

/-- **A zero adjoint solution at the constant state.** For the concrete model and the reference
state `(1, 1, 1)`, the zero triple solves the adjoint system, with zero gradients and the zero
Laplacian, whenever `l₁ (1 - φm x) = 0` and `l₂ (1 - σm x) = 0` for every `x`. -/
theorem isAdjointSolution_witness_zero {l₁ l₂ : ℝ} {φm σm : E 2 → ℝ}
    (hφ : ∀ x, l₁ * (1 - φm x) = 0) (hσ : ∀ x, l₂ * (1 - σm x) = 0) :
    IsAdjointSolution witness l₁ l₂ φm σm (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have hfin : volume witness.Ω < ⊤ := volume_ball_lt_top
  obtain ⟨-, hr, hc⟩ := const_mem_spaces hfin witness.T 1 0
  refine ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, hc, hc,
    ae_of_all _ fun x => (hφ x).symm, ae_of_all _ fun x => (hσ x).symm,
    isL2W_const hfin witness.T 0, hr.1, hr, ae_of_all _ fun _ => by simp,
    fun _ _ => ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩⟩

/-- **The zero adjoint solution for zero weights.** With `l₁ = l₂ = 0`, the zero triple solves
the adjoint system of the concrete model at `(1, 1, 1)` for all measurements `φm, σm`. -/
theorem isAdjointSolution_witness_zero_weights (φm σm : E 2 → ℝ) :
    IsAdjointSolution witness 0 0 φm σm (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  isAdjointSolution_witness_zero (fun _ => zero_mul _) (fun _ => zero_mul _)

/-- **The zero adjoint solution for exact measurements.** With measurements `φm = σm = 1` equal
to the final state, the zero triple solves the adjoint system of the concrete model at
`(1, 1, 1)` for all weights `l₁, l₂`. -/
theorem isAdjointSolution_witness_exact (l₁ l₂ : ℝ) :
    IsAdjointSolution witness l₁ l₂ (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1)
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  isAdjointSolution_witness_zero (fun _ => by simp) (fun _ => by simp)

/-- **Integral identity for the constant `1` on `ℝ¹`.** On `ℝ¹`, the constant `1`
and the function `0` satisfy `∫ 1 · ∂₀ψ = -∫ 0 · ψ` for every test function `ψ`. -/
theorem identity_one_univ (ψ : E 1 → ℝ) (hψ : IsTestFunctionOn univ ψ) :
    ∫ x in univ, (1 : ℝ) * mixedDeriv (Pi.single 0 1) ψ x =
      (-1) ^ (∑ i, (Pi.single 0 1 : Fin 1 → ℕ) i) * ∫ x in univ, (0 : ℝ) * ψ x := by
  have := setIntegral_partialDeriv_eq_zero 0 hψ
  simpa [mixedDeriv_single] using this

/-- **`IsL2WeakDerivOn` rejects a non-`L²` constant function.** The constant `1` on `ℝ¹` is
not in `L²`, so it has no weak derivative in the sense of `IsL2WeakDerivOn`, although
`identity_one_univ` holds. -/
theorem not_isL2WeakDerivOn_one_univ :
    ¬ IsL2WeakDerivOn (univ : Set (E 1)) (Pi.single 0 1) (fun _ => (1 : ℝ)) (fun _ => 0) := by
  rintro ⟨h, -, -⟩
  rw [Measure.restrict_univ, memLp_const_iff (by norm_num) (by norm_num)] at h
  have htop : volume (univ : Set (E 1)) = ⊤ := measure_univ_of_isAddLeftInvariant volume
  rcases h with h | h
  · norm_num at h
  · exact (lt_irrefl _ (htop ▸ h))

end DomainsTest.Biology.CancerGenomics.CahnHilliardEarlyStates
