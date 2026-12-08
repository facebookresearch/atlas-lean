/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr

@[expose] public section

open Set MeasureTheory

namespace MathlibExt.Economics.DelegationProblemWithMoneyBurningWanted

noncomputable def twiceDifferentiableOn (g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  DifferentiableOn ℝ g S ∧ DifferentiableOn ℝ (derivWithin g S) S

structure Allocation (Γ Pi : Set ℝ) where
  action : ℝ → ℝ
  burning : ℝ → ℝ
  action_mem : ∀ γ ∈ Γ, action γ ∈ Pi

abbrev IntervalBounds (Γ : Set ℝ) :=
  {ab : ℝ × ℝ // ab.1 ∈ Γ ∧ ab.2 ∈ Γ ∧ ab.1 < ab.2}

structure DelegationData (Γ Pi : Set ℝ) where
  feasible : Set (Allocation Γ Pi)
  objective : Allocation Γ Pi → Option ℝ
  withoutBurning : Set (Allocation Γ Pi)
  intervalAllocation : IntervalBounds Γ → Allocation Γ Pi
  permittedInterval : IntervalBounds Γ → Set ℝ
  isCap : IntervalBounds Γ → Prop

def principalUtility (w : ℝ → ℝ → ℝ) (γ π t : ℝ) : ℝ := w γ π - t

def agentUtility (b : ℝ → ℝ) (γ π t : ℝ) : ℝ := γ * π + b π - t

noncomputable def expectedWelfare (Γ Pi : Set ℝ) (F : Measure ℝ)
    (w : ℝ → ℝ → ℝ) (A : Allocation Γ Pi) : Option ℝ := by
  classical
  exact if IntegrableOn (fun γ => principalUtility w γ (A.action γ) (A.burning γ)) Γ F
    then some (∫ γ in Γ, principalUtility w γ (A.action γ) (A.burning γ) ∂F)
    else none

def IsSolution (Γ Pi : Set ℝ) (P : DelegationData Γ Pi) (A : Allocation Γ Pi) : Prop :=
  A ∈ P.feasible ∧ ∃ v : ℝ, P.objective A = some v ∧
    ∀ B ∈ P.feasible, ∀ u : ℝ, P.objective B = some u → u ≤ v

/-- **Delegation problem with money burning.**
The state law `F` is a probability measure with density `f` relative to Lebesgue
measure restricted to `Γ = [γLower, γUpper]`, where `γLower < γUpper`; the density
is continuous and strictly positive on `Γ`. The real action interval `Pi` has
nonempty interior and greatest lower bound zero. No upper boundedness is assumed:
`interior Pi` denotes `(0, πbar)` with `πbar = sup Pi`, possibly `+∞`.

The principal's utility is `w γ π - t`; the agent's is `γ * π + b π - t`.
`w` is continuous on `Γ × Pi`, and its action sections are concave on `Pi` and
twice differentiable on `interior Pi`. `b` is strictly concave on `Pi` and twice
differentiable on its interior. The flexible action `πf` takes values in
`interior Pi`, maximizes the agent's action utility over `Pi` at every state, is
twice differentiable on `Γ`, and has strictly positive derivative there.
The action derivative of `w` is continuous on `Γ × interior Pi`.
Here twice differentiability means differentiability of the function and of
its first derivative, without requiring a continuous second derivative.
State derivatives at the endpoints are derivatives within `Γ`; on the open
action domain these are the ordinary derivatives.

An allocation consists of action and burning functions on `Γ`, represented by
real functions whose restrictions matter, with actions in `Pi`. The feasible set
imposes truthful reporting against every state report and pointwise nonnegative
burning. The objective is the expected principal utility, to be maximized over
that set. We use the finite-expectation convention: the objective is `some` of
the integral exactly when its integrand is integrable on `Γ` under `F` (including
a.e. measurability), and is `none` otherwise. This convention does not add a
constraint to the feasible set. `IsSolution` defines a feasible allocation with
a defined objective at least as large as every other defined feasible objective;
no maximizer or attainment is asserted. The without-burning set adds `t = 0`
at every state.

For bounds `a < c` in `Γ`, the interval allocation burns zero and uses `πf a`
when `γ ≤ a`, `πf γ` when `a < γ < c`, and `πf c` when `c ≤ γ`.
Its permitted interval is `[πf a, πf c]`, and its action maximizes the agent's
utility on that interval at each state. It is a cap exactly when `a = γLower`.

Source: M. Amador and K. Bagwell, "The theory of optimal delegation with an
application to tariff caps", Econometrica 81(4) (2013), 1541–1599,
https://doi.org/10.3982/ecta9288, Section 2 (setup, Assumption 1, Problem (P)
and constraint (1)) and Definition 1. -/
def_wanted delegationProblemWithMoneyBurning
    (γLower γUpper : ℝ) (Pi : Set ℝ) (F : Measure ℝ)
    (f : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (b πf : ℝ → ℝ)
    (hstate : γLower < γUpper)
    (hinterval : OrdConnected Pi)
    (hinterior : (interior Pi).Nonempty)
    (hinf : IsGLB Pi 0)
    (hprobability : IsProbabilityMeasure F)
    (hdensity : F = (volume.restrict (Icc γLower γUpper)).withDensity
      (fun γ => ENNReal.ofReal (f γ)))
    (hfcontinuous : ContinuousOn f (Icc γLower γUpper))
    (hfpositive : ∀ γ ∈ Icc γLower γUpper, 0 < f γ)
    (hwcontinuous : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2)
      ((Icc γLower γUpper) ×ˢ Pi))
    (hwconcave : ∀ γ ∈ Icc γLower γUpper, ConcaveOn ℝ Pi (w γ))
    (hwtwice : ∀ γ ∈ Icc γLower γUpper,
      twiceDifferentiableOn (w γ) (interior Pi))
    (hbconcave : StrictConcaveOn ℝ Pi b)
    (hbtwice : twiceDifferentiableOn b (interior Pi))
    (hflexible_mem : ∀ γ ∈ Icc γLower γUpper, πf γ ∈ interior Pi)
    (hflexible_twice : twiceDifferentiableOn πf (Icc γLower γUpper))
    (hflexible_positive : ∀ γ ∈ Icc γLower γUpper,
      0 < derivWithin πf (Icc γLower γUpper) γ)
    (hflexible_max : ∀ γ ∈ Icc γLower γUpper,
      IsMaxOn (fun π => agentUtility b γ π 0) Pi (πf γ))
    (hwderivcontinuous : ContinuousOn (fun z : ℝ × ℝ => deriv (w z.1) z.2)
      ((Icc γLower γUpper) ×ˢ interior Pi)) :
    {P : DelegationData (Icc γLower γUpper) Pi //
      (∀ A : Allocation (Icc γLower γUpper) Pi,
        A ∈ P.feasible ↔
          (∀ γ ∈ Icc γLower γUpper, ∀ report ∈ Icc γLower γUpper,
            agentUtility b γ (A.action report) (A.burning report) ≤
              agentUtility b γ (A.action γ) (A.burning γ)) ∧
          (∀ γ ∈ Icc γLower γUpper, 0 ≤ A.burning γ)) ∧
      (∀ A : Allocation (Icc γLower γUpper) Pi,
        P.objective A = expectedWelfare (Icc γLower γUpper) Pi F w A) ∧
      (∀ A : Allocation (Icc γLower γUpper) Pi,
        A ∈ P.withoutBurning ↔ A ∈ P.feasible ∧
          ∀ γ ∈ Icc γLower γUpper, A.burning γ = 0) ∧
      (∀ q : IntervalBounds (Icc γLower γUpper),
        (∀ γ ∈ Icc γLower γUpper, (P.intervalAllocation q).burning γ = 0) ∧
        (∀ γ ∈ Icc γLower γUpper, (P.intervalAllocation q).action γ =
          if γ ≤ q.val.1 then πf q.val.1
          else if γ < q.val.2 then πf γ else πf q.val.2) ∧
        P.permittedInterval q = Icc (πf q.val.1) (πf q.val.2) ∧
        (∀ γ ∈ Icc γLower γUpper,
          (P.intervalAllocation q).action γ ∈ P.permittedInterval q ∧
          IsMaxOn (fun π => agentUtility b γ π 0) (P.permittedInterval q)
            ((P.intervalAllocation q).action γ)) ∧
        (P.isCap q ↔ q.val.1 = γLower))}

end MathlibExt.Economics.DelegationProblemWithMoneyBurningWanted
