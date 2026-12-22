/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ReactionDiffusionSICA

/-!
# Tests for the reaction–diffusion SICA model

Concrete checks of `Domains.Biology.Epidemiology.ReactionDiffusionSICA`: the reaction terms,
their Jacobian at the disease-free point and the treatment derivative, admissible treatments on
the unit disc, the projection formula at interior, lower and upper values, and non-vacuity of the
domain hypothesis and of the solution notions.

Source: H. Zine, A. El Adraoui, D. F. M. Torres, "Mathematical analysis, forecasting and optimal
control of HIV/AIDS spatiotemporal transmission with a reaction diffusion SICA model", AIMS
Mathematics 7 (2022), 16519–16535, <https://doi.org/10.3934/math.2022904>; arXiv version
<https://doi.org/10.48550/arXiv.2207.02527>, system (3.2), (4.2), Theorem 3 and (6.2).
-/

@[expose] public section

open MeasureTheory Set Function Matrix
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.Epidemiology.ReactionDiffusionSICA

namespace DomainsTest.Biology.Epidemiology.ReactionDiffusionSICA

/-- Unit parameters: every diffusion coefficient and rate equals `1`. -/
private def unitParams : Params :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

/-- Unit parameters satisfy the hypotheses: positive diffusion, nonnegative rates. -/
example : unitParams.Hypotheses := by
  constructor <;> simp [unitParams]

/-- The reaction terms at `z = (1, 1, 1, 1)` with unit parameters and no treatment:
`Φ = 3`, so `g = (1 - 3 - 1, 3 - 1 + 1 + 1, 1 - 1, 1 - 1)`. -/
example : unitParams.reaction 0 ![1, 1, 1, 1] = ![-3, 4, 0, 0] := by
  ext i
  fin_cases i <;> simp [Params.reaction, Params.force, unitParams] <;> norm_num

/-- At the disease-free point `z = (S, 0, 0, 0)` the force of infection vanishes and the Jacobian
keeps only the `β S` couplings. -/
example (P : Params) (u S : ℝ) :
    P.jacobian u ![S, 0, 0, 0] =
      !![-P.μ, -P.β * S + u, -P.β * P.ηC * S, -P.β * P.ηA * S;
        0, P.β * S - P.ξ₃ - u, P.β * P.ηC * S + P.ω, P.β * P.ηA * S + P.γ;
        0, P.φ, -P.ξ₂, 0;
        0, P.ρ, 0, -P.ξ₁] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Params.jacobian, Params.force]

/-- The treatment derivative moves `I` into `S` at the rate `I`. -/
example : controlDeriv ![5, 2, 7, 1] = ![2, -2, 0, 0] := by
  ext i
  fin_cases i <;> simp [controlDeriv]

/-- The expansion of the reaction terms along a direction with no infected component is exact to
first order: the quadratic remainder vanishes when `Φ(w) = 0`. -/
example (P : Params) (u : ℝ) (z : Fin 4 → ℝ) (s : ℝ) :
    P.reaction u (z + ![s, 0, 0, 0]) = P.reaction u z + P.jacobian u z *ᵥ ![s, 0, 0, 0] := by
  rw [reaction_add]
  ext i
  fin_cases i <;> simp [Params.force]

/-- The zero treatment is admissible. -/
example (T : ℝ) (Ω : Set (E 2)) : (0 : ℝ → E 2 → ℝ) ∈ admissibleControls T Ω :=
  ⟨MemLp.zero, ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩⟩

/-- Full treatment `u ≡ 1` is admissible on the unit disc, which has finite measure. -/
example (T : ℝ) : (fun _ _ => (1 : ℝ)) ∈ admissibleControls T (Metric.ball (0 : E 2) 1) := by
  have hfin : volume (cylinder T (Metric.ball (0 : E 2) 1)) < ∞ :=
    ((Metric.isBounded_Ioo 0 T).prod Metric.isBounded_ball).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (cylinder T (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 hfin.ne
  exact ⟨memLp_const 1, ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- Half treatment is admissible on the unit disc, as a convex combination of `0` and `1`. -/
example (T : ℝ) :
    (fun _ _ => (1 / 2 : ℝ)) ∈ admissibleControls T (Metric.ball (0 : E 2) 1) := by
  have hfin : volume (cylinder T (Metric.ball (0 : E 2) 1)) < ∞ :=
    ((Metric.isBounded_Ioo 0 T).prod Metric.isBounded_ball).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (cylinder T (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have h0 : (0 : ℝ → E 2 → ℝ) ∈ admissibleControls T (Metric.ball (0 : E 2) 1) :=
    ⟨MemLp.zero, ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have h1 : (fun _ _ => (1 : ℝ)) ∈ admissibleControls T (Metric.ball (0 : E 2) 1) :=
    ⟨memLp_const 1, ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have h := convex_admissibleControls T (Metric.ball (0 : E 2) 1) h0 h1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  funext t x
  norm_num

/-- An interior value: with `b = 2` and `h = -1`, the projection of `1/2` is `1/2`. -/
example : (1 / 2 : ℝ) = min 1 (max 0 (-(-1) / 2)) := by norm_num

/-- The projection formula at an interior value satisfies the variational inequality. -/
example : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (2 * (1 / 2) + -1) * (v - 1 / 2) :=
  ((variationalInequality_iff (b := 2) (h := -1) (u := 1 / 2) (by norm_num)).2
    (by norm_num)).2

/-- A large negative switching value gives the upper bound `u = 1`. -/
example : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (1 * 1 + -5) * (v - 1) :=
  (variationalInequality_iff (b := 1) (h := -5) (u := 1) one_pos).2 (by norm_num)

/-- A positive switching value gives the lower bound `u = 0`. -/
example : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (3 * 0 + 2) * (v - 0) :=
  (variationalInequality_iff (b := 3) (h := 2) (u := 0) (by norm_num)).2 (by norm_num)

/-- The unit disc satisfies the domain hypothesis for every Hölder exponent. -/
example : IsC2AlphaDomain (1 / 2) (Metric.ball (0 : E 2) 1) := isC2AlphaDomain_ball _

/-- Without recruitment, the zero state solves the SICA system for full treatment. -/
example (T : ℝ) :
    IsState { unitParams with Λ := 0 } (Metric.ball 0 1) T (fun _ _ => 1) 0 0 :=
  isState_zero _ rfl _ T _

/-- The zero direction has the zero linearized state, and the zero weight the zero adjoint. -/
example (T : ℝ) (u : ℝ → E 2 → ℝ) (z : Fin 4 → ℝ → E 2 → ℝ) :
    IsLinearizedState unitParams (Metric.ball 0 1) T u z 0 0 ∧
      IsAdjointState unitParams (Metric.ball 0 1) T 0 u z 0 :=
  ⟨isLinearizedState_zero _ _ T u z, isAdjointState_zero _ _ T u z⟩

end DomainsTest.Biology.Epidemiology.ReactionDiffusionSICA
