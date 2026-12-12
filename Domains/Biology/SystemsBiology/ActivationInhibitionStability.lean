/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.StrictLyapunovMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Fixed and perturbed constant inputs in an activation–inhibition system

Coordinates are `(y,x)` and inputs `(u_y,u_x)`, as in equation (34) of Ponsiglione et al.
The trace and determinant conditions concern one fixed input. Changing it can move the
zero of the field, even with smooth monotone feedback and a strict quadratic certificate.
-/

@[expose] public section

open Filter Matrix MathlibExt.Analysis.ODE
open scoped Topology

namespace Biology.ActivationInhibition

local notation "State" => (Fin 2 → ℝ)

/-- **Activation–inhibition field at a fixed production rate.** For real clearance parameters
`α,β`, feedback functions `f,g` of the state `z=(y,x)`, and input `u=(u_y,u_x)`, the vector
field is `(-αy+u_y+f(z), -βx+u_x+g(z))`. The formula extends to the real plane; positive
clearance rates, nonnegative states and inputs, and the monotonicities are model restrictions,
not needed to define the field.

Sources: Ponsiglione et al., *Bioengineering* 10 (2023), 835, §2.1, (1), Assumption 1,
https://doi.org/10.3390/bioengineering10070835. -/
noncomputable def field (α β : ℝ) (f g : State → ℝ) (u z : State) : State :=
  ![-α * z 0 + u 0 + f z, -β * z 1 + u 1 + g z]

/-- **Feedback Jacobian in `(y,x)` order.** Given real clearance rates `α,β` and derivative rows
`F,G` of the two feedback functions at a point, the rows of the field Jacobian are
`(-α+F_y,F_x)` and `(G_y,-β+G_x)`, where the subscripts mean evaluation on the corresponding
coordinate unit vector.

Sources: Ponsiglione et al., *Bioengineering* 10 (2023), 835, §2.6, (34),
https://doi.org/10.3390/bioengineering10070835. -/
noncomputable def jacobian (α β : ℝ) (F G : State →L[ℝ] ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-α + F ![1, 0], F ![0, 1]; G ![1, 0], -β + G ![0, 1]]

/-- The fixed-input field vanishes at `(y,x)` exactly when `αy=u_y+f(y,x)` and
`βx=u_x+g(y,x)`, for any real clearance parameters, feedback functions, input, and state.
Here `f,g` take the state in `(y,x)` order.

Sources: Ponsiglione et al., *Bioengineering* 10 (2023), 835, §2.6, Theorem 1(i), (30),
https://doi.org/10.3390/bioengineering10070835. -/
theorem field_eq_zero_iff {α β : ℝ} {f g : State → ℝ} {u z : State} :
    field α β f g u z = 0 ↔ α * z 0 = u 0 + f z ∧ β * z 1 = u 1 + g z := by
  constructor
  · intro h
    have hy := congrFun h 0
    have hx := congrFun h 1
    simp [field] at hy hx
    constructor <;> linarith
  · rintro ⟨hy, hx⟩
    funext i
    fin_cases i <;> simp [field] <;> linarith

private theorem row_apply (L : State →L[ℝ] ℝ) (v : State) :
    L v = v 0 * L ![1, 0] + v 1 * L ![0, 1] := by
  have hv : v 0 • (![1, 0] : State) + v 1 • (![0, 1] : State) = v := by
    funext i
    fin_cases i <;> simp
  simpa only [map_add, map_smul, smul_eq_mul] using (congrArg L hv).symm

private theorem field_derivative {α β : ℝ} {f g : State → ℝ} {u z : State}
    {F G : State →L[ℝ] ℝ} (hf : HasFDerivAt f F z) (hg : HasFDerivAt g G z) :
    HasFDerivAt (field α β f g u)
      (LinearMap.toContinuousLinearMap (jacobian α β F G).toLin') z := by
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · apply ((((hasFDerivAt_apply 0 z).const_smul (-α)).add_const (u 0)).add hf).congr_fderiv
    ext v
    change -α * v 0 + F v = ((jacobian α β F G) *ᵥ v) 0
    rw [row_apply F v]
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · apply ((((hasFDerivAt_apply 1 z).const_smul (-β)).add_const (u 1)).add hg).congr_fderiv
    ext v
    change -β * v 1 + G v = ((jacobian α β F G) *ᵥ v) 1
    rw [row_apply G v]
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- **Fixed-input trace–determinant stability.** Suppose the two balance equations hold at `z`
for one fixed input `u`, and the two feedback functions have Fréchet derivatives `F,G` there.
If `α+β-G_x-F_y>0` and `(α-F_y)(β-G_x)-F_x G_y>0`, every nearby forward solution converges
exponentially to `z`: the sup-norm error is bounded by `C exp(-a t)` times the initial error,
with uniform positive radius, `C`, and `a`. If the field is also `C¹` at `z`, every initial
state in a possibly smaller neighborhood has a forward solution. The proof on the real plane
needs neither monotonicity nor sign restrictions once the two strict inequalities are given.

Sources: Ponsiglione et al., *Bioengineering* 10 (2023), 835, §2.6, Theorem 1(ii), (30)–(38),
https://doi.org/10.3390/bioengineering10070835, for the fixed-input trace–determinant criterion.
Existence for all forward times is derived here from
`LinearizedStability.exists_solution_and_decay_of_contDiffAt`. Unlike (25b), the input is fixed. -/
theorem fixedInput_stability {α β : ℝ} {f g : State → ℝ} {u z : State} {F G : State →L[ℝ] ℝ}
    (hy : α * z 0 = u 0 + f z) (hx : β * z 1 = u 1 + g z)
    (hf : HasFDerivAt f F z) (hg : HasFDerivAt g G z)
    (htr : 0 < α + β - G ![0, 1] - F ![1, 0])
    (hdet : 0 < (α - F ![1, 0]) * (β - G ![0, 1]) - F ![0, 1] * G ![1, 0]) :
    IsLocallyExponentiallyStable (field α β f g u) z ∧
      (ContDiffAt ℝ 1 (field α β f g u) z → ∃ δ > 0, ∀ w : State, ‖w - z‖ < δ →
        ∃ x : ℝ → State, x 0 = w ∧ IsForwardSolution (field α β f g u) x) := by
  have hz := field_eq_zero_iff.2 ⟨hy, hx⟩
  have hd := field_derivative (α := α) (β := β) (u := u) hf hg
  have hA : (jacobian α β F G).IsHurwitz := by
    apply (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos _).2
    constructor
    · simp [jacobian, Matrix.trace, Fin.sum_univ_two]
      linarith
    · simp [jacobian, Matrix.det_fin_two]
      nlinarith only [hdet]
  refine ⟨LinearizedStability.globalSolution_decay_of_hasFDerivAt hz hd hA, fun hC => ?_⟩
  obtain ⟨δ, _, _, hδ, _, _, h⟩ :=
    LinearizedStability.exists_solution_and_decay_of_contDiffAt hz hd hA hC
  exact ⟨δ, hδ, fun w hw => (h w hw).1⟩

/-- **Prescribed exponential rate at fixed input.** Suppose the two balances hold at `z` for
one fixed `u`, the activation and inhibition have derivative rows `F,G` there, and `A` is their
field Jacobian in `(y,x)` order. If `ρ>0`, `P` is positive definite, and
`AᵀP+PA+2ρP` is negative definite, every forward solution starting sufficiently near `z`
satisfies `‖x(t)-z‖ ≤ C exp(-ρt) ‖x(0)-z‖` at all nonnegative times, in the sup norm with a
uniform `C>0`. This rate estimate does not assume that such a solution stays near `z`.

Sources: Ponsiglione et al., *Bioengineering* 10 (2023), 835, §2.6, Theorem 1(iii), (34)–(46),
https://doi.org/10.3390/bioengineering10070835; the fixed-input nonlinear estimate is derived
here without assuming decay uniformly to the original equilibrium for other inputs. -/
theorem fixedInput_decay_of_certificate {α β ρ : ℝ} {f g : State → ℝ} {u z : State}
    {F G : State →L[ℝ] ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hy : α * z 0 = u 0 + f z) (hx : β * z 1 = u 1 + g z)
    (hf : HasFDerivAt f F z) (hg : HasFDerivAt g G z) (hρ : 0 < ρ) (hP : P.PosDef)
    (hQ : (-((jacobian α β F G)ᵀ * P + P * jacobian α β F G + (2 * ρ) • P)).PosDef) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ → State, IsForwardSolution (field α β f g u) x → ‖x 0 - z‖ < δ →
      ∀ t ≥ 0, ‖x t - z‖ ≤ C * Real.exp (-(ρ * t)) * ‖x 0 - z‖ :=
  decay_of_strict_lyapunov_matrix (field_eq_zero_iff.2 ⟨hy, hx⟩) (field_derivative hf hg) hρ hP hQ

/-- **Perturbed constant inputs need not converge to the nominal equilibrium.** For unit
clearances, activation `f=x` and inhibition `g=-y`, the nominal `(x,y)=(1,2)` is stationary at
`(u_x,u_y)=(3,1)`. Given any positive state and input radii, any real prefactor `k` and any
rate `ρ>0`, there is `ε>0` so that `(1+ε,2+ε)` and `(3+2ε,1)` are within the respective radii.
The constant trajectory at this displaced state solves the perturbed equation, and at some
`t≥0` its distance from the nominal state exceeds `k exp(-ρt)`. All vectors below are written
in the paper's matrix order `(y,x)` or `(u_y,u_x)`; distances are sup norms.

Sources: counterexample derived here to the simultaneous quantifiers in Ponsiglione et al.,
*Bioengineering* 10 (2023), 835, §2.6, Definition 1, (25a)–(26), applied to model (1),
https://doi.org/10.3390/bioengineering10070835. -/
theorem perturbedInput_counterexample {dz du ρ : ℝ} (k : ℝ) (hz : 0 < dz) (hu : 0 < du)
    (hρ : 0 < ρ) :
    field 1 1 (fun z => z 1) (fun z => -z 0) ![1, 3] ![2, 1] = 0 ∧
    ∃ ε > 0, ‖(![2 + ε, 1 + ε] : State) - ![2, 1]‖ ≤ dz ∧
      ‖(![1, 3 + 2 * ε] : State) - ![1, 3]‖ ≤ du ∧
      IsForwardSolution (field 1 1 (fun z => z 1) (fun z => -z 0) ![1, 3 + 2 * ε])
        (fun _ => ![2 + ε, 1 + ε]) ∧
      ∃ t ≥ 0, k * Real.exp (-(ρ * t)) < ‖(![2 + ε, 1 + ε] : State) - ![2, 1]‖ := by
  refine ⟨field_eq_zero_iff.2 (by norm_num), ?_⟩
  let ε := min dz (du / 2)
  have hε : 0 < ε := lt_min hz (half_pos hu)
  have hεz : ε ≤ dz := min_le_left ..
  have hεu : 2 * ε ≤ du := by linarith [min_le_right dz (du / 2)]
  let w : State := ![2 + ε, 1 + ε]
  let u : State := ![1, 3 + 2 * ε]
  have hw : field 1 1 (fun z => z 1) (fun z => -z 0) u w = 0 := by
    apply field_eq_zero_iff.2
    constructor <;> simp [w, u] <;> ring
  have hd : ε ≤ ‖w - (![2, 1] : State)‖ := by
    calc ε = ‖(w - (![2, 1] : State)) 0‖ := by
           change ε = |(2 + ε) - 2|
           rw [add_sub_cancel_left, abs_of_pos hε]
      _ ≤ _ := norm_le_pi_norm (w - (![2, 1] : State)) 0
  refine ⟨ε, hε, (pi_norm_le_iff_of_nonneg hz.le).2 ?_, (pi_norm_le_iff_of_nonneg hu.le).2 ?_,
    fun t _ => ?_, ?_⟩
  · intro i
    fin_cases i <;> simpa [Real.norm_eq_abs, abs_of_pos hε] using hεz
  · intro i
    fin_cases i
    · simpa using hu.le
    · simpa [Real.norm_eq_abs, abs_of_pos hε] using hεu
  · change HasDerivAt (fun _ : ℝ => w) (field 1 1 _ _ u w) t
    rw [hw]
    exact hasDerivAt_const t w
  · have hlim : Tendsto (fun t : ℝ => k * Real.exp (-(ρ * t))) atTop (𝓝 0) := by
      simpa [neg_mul] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ))).const_mul k
    obtain ⟨t, ht, he⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim (gt_mem_nhds hε))).exists
    exact ⟨t, ht, he.trans_le hd⟩

end Biology.ActivationInhibition
