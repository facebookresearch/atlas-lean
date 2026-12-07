/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal SIR intervention under a hospital-capacity constraint
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Biology.SIRHospitalCapacity

/-- Parameters of a normalized SIR intervention: the tuple `(γ, σs, σf, T, τ, K, x₀, y₀)` of
the recovery rate `γ` per unit time, the strict and free reproduction numbers `σs` and `σf`,
the horizon `T`, the strict-measure allowance `τ`, the hospital capacity `K`, and the initial
susceptible and infected fractions `x₀` and `y₀`. -/
structure Parameters where
  γ : ℝ
  σs : ℝ
  σf : ℝ
  T : ℝ
  τ : ℝ
  K : ℝ
  x₀ : ℝ
  y₀ : ℝ

/-- A control, its susceptible and infected fractions, and its final susceptible fraction.
The relations among these data are imposed by `Admissible`. -/
structure Intervention where
  σ : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  finalSusceptible : ℝ

/-- Integral formulation of the controlled normalized SIR equations: `x` and `y` are
continuous on `[0, T]`, `-γ σ x y` and `γ σ x y - γ y` are integrable on `[0, T]`, and for
`t ∈ [0, T]`, `x(t) = x₀ - ∫₀ᵗ γ σ x y` and `y(t) = y₀ + ∫₀ᵗ (γ σ x y - γ y)`. Integrable
right-hand sides allow switching controls and determine absolutely continuous state
trajectories. -/
def ControlledTrajectory (p : Parameters) (σ x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 p.T) ∧ ContinuousOn y (Icc 0 p.T) ∧
    IntervalIntegrable (fun t => -p.γ * σ t * x t * y t) volume 0 p.T ∧
    IntervalIntegrable (fun t => p.γ * σ t * x t * y t - p.γ * y t) volume 0 p.T ∧
    ∀ t ∈ Icc 0 p.T,
      x t = p.x₀ + ∫ r in (0 : ℝ)..t, -p.γ * σ r * x r * y r ∧
      y t = p.y₀ + ∫ r in (0 : ℝ)..t, p.γ * σ r * x r * y r - p.γ * y r

/-- `z` is the free final size from `(x, y)`: the limit of `S(t)` as `t → ∞` for a solution
of `S' = -γ σf S I`, `I' = γ σf S I - γ I`, `R' = γ I` on `[0, ∞)` with `S(0) = x`,
`I(0) = y` and `R(0) = 1 - x - y`. -/
def FreeFinalSize (p : Parameters) (x y z : ℝ) : Prop :=
  ∃ S I R : ℝ → ℝ,
    MathlibExt.Biology.Epidemiology.SIR.IsSolution (p.γ * p.σf) p.γ 1 S I R ∧
      S 0 = x ∧ I 0 = y ∧ R 0 = 1 - x - y ∧ Tendsto S atTop (𝓝 z)

/-- An intervention is admissible, with or without the constraint `y ≤ K` on `[0, T]`, when
its control `σ` is integrable on `[0, T]` with `σs ≤ σ ≤ σf` almost everywhere there,
`(σ, x, y)` solves the controlled SIR equations on `[0, T]` in integral form, `0 < x(t)`,
`0 < y(t)` and `x(t) + y(t) ≤ 1` for `t ∈ [0, T]`, the budget
`∫₀ᵀ σ ≥ σs τ + σf (T - τ)` holds, `y ≤ K` on `[0, T]` when the constraint is imposed, and
its final susceptible fraction is the free final size from `(x(T), y(T))`. -/
def Admissible (p : Parameters) (hospital : Bool) (a : Intervention) : Prop :=
  IntervalIntegrable a.σ volume 0 p.T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 p.T), p.σs ≤ a.σ t ∧ a.σ t ≤ p.σf) ∧
    ControlledTrajectory p a.σ a.x a.y ∧
    (∀ t ∈ Icc 0 p.T, 0 < a.x t ∧ 0 < a.y t ∧ a.x t + a.y t ≤ 1) ∧
    p.σs * p.τ + p.σf * (p.T - p.τ) ≤ ∫ t in (0 : ℝ)..p.T, a.σ t ∧
    (hospital = true → ∀ t ∈ Icc 0 p.T, a.y t ≤ p.K) ∧
    FreeFinalSize p (a.x p.T) (a.y p.T) a.finalSusceptible

/-- An admissible intervention, with or without the hospital constraint, whose final
susceptible fraction is at least that of every admissible intervention. -/
def Optimal (p : Parameters) (hospital : Bool) (a : Intervention) : Prop :=
  Admissible p hospital a ∧
    ∀ b : Intervention, Admissible p hospital b → b.finalSusceptible ≤ a.finalSusceptible

/-- Equality of controls modulo null sets on the intervention horizon. -/
def SameControl (p : Parameters) (a b : Intervention) : Prop :=
  a.σ =ᵐ[volume.restrict (Icc 0 p.T)] b.σ

/-- A contact or exit point of `y` at the capacity `K`: a time `s ∈ (0, T)` with
`y(s) = K` that is either an isolated point of the contact set `{t ∈ [0, T] : y(t) = K}` or
the right end of an interval `[a, s]`, `0 ≤ a < s`, on which `y = K`. -/
def ContactOrExit (p : Parameters) (y : ℝ → ℝ) (s : ℝ) : Prop :=
  s ∈ Ioo 0 p.T ∧ y s = p.K ∧
    ((∃ ε > 0, ∀ t ∈ Icc 0 p.T, |t - s| < ε → y t = p.K → t = s) ∨
      ∃ a ∈ Ico 0 s, ∀ t ∈ Icc a s, y t = p.K)

/-- The free–boundary–strict–free control: `σf` for `t ≤ t₁`, `1 / x(t)` for
`t₁ < t ≤ t₂`, `σs` for `t₂ < t ≤ t₂ + μ`, and `σf` afterwards. -/
noncomputable def fourPhaseControl (p : Parameters) (x : ℝ → ℝ) (t₁ t₂ μ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ t₁ then p.σf
  else if t ≤ t₂ then 1 / x t
  else if t ≤ t₂ + μ then p.σs
  else p.σf

/-- The strict-intervention length allowed by the budget after a boundary arc that starts at
`t₁` with susceptible fraction `x_b`:
`F(t) = τ + σf (t - t₁) / (σs - σf) + ln(1 - γ K (t - t₁) / x_b) / (γ K (σs - σf))`,
the source's (29). -/
noncomputable def boundaryBudget (p : Parameters) (t₁ xb t : ℝ) : ℝ :=
  p.τ + p.σf * (t - t₁) / (p.σs - p.σf) +
    Real.log (1 - p.γ * p.K * (t - t₁) / xb) / (p.γ * p.K * (p.σs - p.σf))

/-- A crossing time `t_c` of `t + F(t)` with the terminal time `T` on `[t₁, t_f]`:
`t_c ∈ [t₁, t_f]`, `t + F(t) < T` on `[t₁, t_c)` and `t + F(t) > T` on `(t_c, t_f]`,
`t_c + F(t_c) = T` when `t₁ < t_c < t_f`, `t_c = t₁` when `t + F(t) > T` on all of
`(t₁, t_f]`, and `t_c = t_f` when `t + F(t) < T` on all of `[t₁, t_f)`. -/
def BudgetCrossing (T t₁ tf tc : ℝ) (F : ℝ → ℝ) : Prop :=
  tc ∈ Icc t₁ tf ∧
    (∀ t ∈ Ico t₁ tc, t + F t < T) ∧
    (∀ t ∈ Ioc tc tf, T < t + F t) ∧
    (t₁ < tc ∧ tc < tf → tc + F tc = T) ∧
    ((∀ t ∈ Ioc t₁ tf, T < t + F t) → tc = t₁) ∧
    ((∀ t ∈ Ico t₁ tf, t + F t < T) → tc = tf)

/-- Optimal SIR intervention under a hospital-capacity constraint. For given unconstrained
and constrained optimizers, the constrained control is unique up to almost-everywhere
equality and has free–boundary–strict–free form. An inactive constraint recovers the
unconstrained optimizer. In the active case the boundary begins at the first uncontrolled
capacity hit, and the remaining switching time satisfies the three-case characterization.

The horizon and strict-measure allowance satisfy `0 ≤ τ < T`, with the strict upper bound
required by the source's "with τ < T given". State equations use their integral formulation;
control bounds, uniqueness, and switching formulas are interpreted almost everywhere, so
values at switching times do not affect the optimization problem.
The first zero case uses `(t₁, tc]`, including `w_b(tc) = 0`, as in the source's proof.
Candidate trajectories in `w_b(t)` depend on `t` and need not satisfy capacity after their
strict arc. Positivity and normalization in `Admissible` specify the physical SIR states.

Source: Rocío Balderrama, Mariana Inés Prieto, Constanza Sánchez de la Vega and Federico
Vazquez, *Optimal control for a SIR model with limited hospitalised patients*, Theorems 2.1
and 4.1, arXiv:2406.06770, https://doi.org/10.48550/arXiv.2406.06770;
Mathematical Biosciences 378 (2024), 109317, https://doi.org/10.1016/j.mbs.2024.109317. -/
theorem_wanted optimal_control_and_switching_times (p : Parameters)
    (hγ : 0 < p.γ) (hσs : 0 ≤ p.σs) (hσsf : p.σs < p.σf) (hσs₁ : p.σs < 1)
    (hT : 0 < p.T) (hτ : 0 ≤ p.τ) (hτT : p.τ < p.T)
    (hx₀ : 0 < p.x₀) (hy₀ : 0 < p.y₀) (hpopulation : p.x₀ + p.y₀ ≤ 1)
    (hK : p.y₀ < p.K) (a₀ a : Intervention)
    (hoptimal₀ : Optimal p false a₀)
    (hunique₀ : ∀ b : Intervention, Optimal p false b → SameControl p b a₀)
    (hoptimal : Optimal p true a) (hterminal : a.y p.T < p.K)
    (hcontact : (∃ t ∈ Icc 0 p.T, p.K < a₀.y t) →
      ∀ s : ℝ, ContactOrExit p a.y s → 1 / p.σf < a.x s) :
    (∀ b : Intervention, Optimal p true b → SameControl p b a) ∧
    ∃ t₁ t₂ μ : ℝ,
      0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ 0 ≤ μ ∧ t₂ + μ ≤ p.T ∧
      a.σ =ᵐ[volume.restrict (Icc 0 p.T)] fourPhaseControl p a.x t₁ t₂ μ ∧
      (∀ t ∈ Ioc t₁ t₂, a.y t = p.K) ∧
      ((∀ t ∈ Icc 0 p.T, a₀.y t ≤ p.K) → t₁ = t₂ ∧ SameControl p a a₀) ∧
      ((∃ t ∈ Icc 0 p.T, p.K < a₀.y t) →
        t₁ < t₂ ∧
        ∃ S I R : ℝ → ℝ,
          MathlibExt.Biology.Epidemiology.SIR.IsSolution (p.γ * p.σf) p.γ 1 S I R ∧
          S 0 = p.x₀ ∧ I 0 = p.y₀ ∧ R 0 = 1 - p.x₀ - p.y₀ ∧
          IsLeast {t : ℝ | t ∈ Icc 0 p.T ∧ I t = p.K} t₁ ∧
          EqOn a.x S (Icc 0 t₁) ∧ EqOn a.y I (Icc 0 t₁) ∧
          (∀ t ∈ Icc t₁ t₂,
            a.y t = p.K ∧ a.x t = a.x t₁ - p.γ * p.K * (t - t₁)) ∧
          let F := boundaryBudget p t₁ (a.x t₁)
          let tm := min p.T (t₁ + (a.x t₁ - 1 / p.σf) / (p.γ * p.K))
          let G := fun t => min (F t) (p.T - t)
          ∃ tf tc : ℝ,
            IsGreatest {t : ℝ | t ∈ Icc t₁ tm ∧ 0 ≤ F t} tf ∧
            (∀ t ∈ Icc t₁ tm, 0 < 1 - p.γ * p.K * (t - t₁) / a.x t₁) ∧
            StrictMonoOn (fun t => t + F t) (Icc t₁ tf) ∧
            BudgetCrossing p.T t₁ tf tc F ∧ t₂ ∈ Icc t₁ tf ∧ μ = G t₂ ∧
            ∃ X Y : ℝ → ℝ → ℝ,
              (∀ t ∈ Icc t₁ tf,
                ControlledTrajectory p (fourPhaseControl p (X t) t₁ t (G t)) (X t) (Y t) ∧
                (∀ r ∈ Icc 0 p.T, 0 < X t r ∧ 0 < Y t r ∧ X t r + Y t r ≤ 1) ∧
                EqOn (X t) a.x (Icc 0 t₁) ∧ EqOn (Y t) a.y (Icc 0 t₁) ∧
                (∀ r ∈ Icc t₁ t,
                  Y t r = p.K ∧ X t r = a.x t₁ - p.γ * p.K * (r - t₁))) ∧
              let wb := fun t => ∫ r in t..(t + G t), (p.σf * X t r - 1) / Y t r
              (wb tc ≤ 0 →
                t₂ ∈ Ioc t₁ tc ∧ wb t₂ = 0 ∧ ∀ t ∈ Ioc t₁ tc, wb t = 0 → t = t₂) ∧
              (0 < wb tc ∧ wb tc ≤ 1 / (p.γ * p.K) → t₂ = tc) ∧
              (1 / (p.γ * p.K) < wb tc →
                t₂ ∈ Ioo tc tf ∧ wb t₂ = 1 / (p.γ * p.K) ∧
                  ∀ t ∈ Ioo tc tf, wb t = 1 / (p.γ * p.K) → t = t₂))

end WantedExt.Biology.SIRHospitalCapacity
