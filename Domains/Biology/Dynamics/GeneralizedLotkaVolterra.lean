/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Ring

/-!
# Generalized Lotka–Volterra systems and permanence

The intrinsic growth rates and interactions are arbitrary real coefficients. On a finite time
segment each species coordinate equals its initial value times a positive integrating factor;
thus the coordinate faces and the open positive orthant are invariant under the local flow, in both
time directions, without a global existence assumption. Permanence, in contrast,
requires both forward global existence from positive states and eventual bounds uniform in the
species and the starting state.

## Reference

* J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University
  Press (1998), §§5.1 and 13.1, [doi:10.1017/CBO9781139173179](https://doi.org/10.1017/CBO9781139173179).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Domains.Biology.Dynamics.GeneralizedLotkaVolterra

open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)

variable {ι : Type*} [Fintype ι]

/-- The closed coordinate face for `I` consists of states with all densities nonnegative and each
coordinate in `I` equal to zero. The empty choice is the full nonnegative orthant.
Source: Hofbauer and Sigmund (1998), §5.1. -/
def coordinateFace (I : Set ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i ∈ I, x i = 0}

/-- The open positive orthant: every species density is strictly positive.
Source: Hofbauer and Sigmund (1998), §§5.1 and 13.1. -/
def positiveOrthant : Set (ι → ℝ) := {x | ∀ i, 0 < x i}

/-- A GLV trajectory on `s`, for a finite species set with intrinsic growth rates `r`
and interaction matrix `A`, satisfies the autonomous integral-curve equation
$\dot x_i = x_i(r_i + \sum_j A_{ij}x_j)$ on `s`. This predicate does not assume sign restrictions on
the curve: invariance gives them from the initial state. Source: Hofbauer and Sigmund (1998), §5.1.
-/
def IsTrajectoryOn (r : ι → ℝ) (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  IsIntegralCurveOn x (fun _ => lvField r A) s

/-- A global forward GLV trajectory solves the ODE at every nonnegative time, using the
right derivative at zero. Source: Hofbauer and Sigmund (1998), §§5.1 and 13.1. -/
def IsForwardTrajectory (r : ι → ℝ) (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) : Prop :=
  IsTrajectoryOn r A x (Ici 0)

/-- A GLV system on a nonempty finite species set is permanent if every strictly positive initial
state has a global forward trajectory and every forward trajectory segment from that state extends
to a global one. There are real numbers `δ` and `M` with `0 < δ ≤ M` such that for each positive
initial state there is a time `T ≥ 0` after which every global trajectory from that state has all
coordinates in `[δ, M]`. Only `T` may vary with the initial state. The explicit global-existence
clauses prevent finite-time escape from making the bounds vacuously true.
Source: Hofbauer and Sigmund (1998), §13.1; extension and coordinate bounds spell out the global
forward and compact interior conditions. -/
def IsPermanent (r : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  Nonempty ι ∧ ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
    ∀ x₀ ∈ positiveOrthant,
      (∃ x, IsForwardTrajectory r A x ∧ x 0 = x₀) ∧
      (∀ b ≥ (0 : ℝ), ∀ x, IsTrajectoryOn r A x (Icc 0 b) → x 0 = x₀ →
        ∃ y, IsForwardTrajectory r A y ∧ EqOn y x (Icc 0 b)) ∧
      ∃ T ≥ (0 : ℝ), ∀ x, IsForwardTrajectory r A x → x 0 = x₀ →
        ∀ t ≥ T, ∀ i, δ ≤ x t i ∧ x t i ≤ M

private theorem exists_pos_mul_of_hasDerivWithinAt_mul {u c : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt u (u t * c t) (Icc a b) t) :
    ∃ k > (0 : ℝ), u b = u a * k := by
  let C : ℝ → ℝ := IccExtend hab (fun t : Icc a b => c t)
  have hC : Continuous C :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hc)
  have heq (t : ℝ) (ht : t ∈ Icc a b) : C t = c t := by
    exact IccExtend_of_mem hab _ ht
  let F : ℝ → ℝ := fun t => ∫ s in a..t, C s
  have hF (t : ℝ) : HasDerivAt F (C t) t :=
    intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
      hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have hG (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun t => u t * Real.exp (-F t)) 0 (Icc a b) t := by
    convert (h t ht).mul ((hF t).neg.exp.hasDerivWithinAt) using 1
    rw [heq t ht]
    ring
  have hK : u b * Real.exp (-F b) = u a * Real.exp (-F a) := by
    apply constant_of_derivWithin_zero (f := fun t => u t * Real.exp (-F t))
    · exact fun t ht => (hG t ht).differentiableWithinAt
    · intro t ht
      exact (hG t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t (Ico_subset_Icc_self ht))
    · exact ⟨hab, le_rfl⟩
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [hFa, neg_zero, Real.exp_zero, mul_one] at hK
  refine ⟨Real.exp (F b), Real.exp_pos _, ?_⟩
  calc
    u b = (u b * Real.exp (-F b)) * Real.exp (F b) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = u a * Real.exp (F b) := by rw [hK]

/-- On any closed time segment of a GLV trajectory, the final density of a species is its initial
one times a strictly positive real factor. Derived here from the equation in Hofbauer and Sigmund
(1998), §5.1; the result does not assume positive or globally defined trajectories. -/
theorem coordinate_eq_mul_pos {r : ι → ℝ} {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : IsTrajectoryOn r A x (Icc a b)) (i : ι) :
    ∃ k > (0 : ℝ), x b i = x a i * k := by
  let c : ℝ → ℝ := fun t => r i + ∑ j, A i j * x t j
  have hcont : ContinuousOn x (Icc a b) := IsIntegralCurveOn.continuousOn hx
  have hc : ContinuousOn c (Icc a b) := by
    have h₁ (j : ι) : ContinuousOn (fun t => x t j) (Icc a b) :=
      (continuous_apply j).comp_continuousOn hcont
    dsimp [c]
    fun_prop
  exact exists_pos_mul_of_hasDerivWithinAt_mul hab hc fun t ht =>
    (hasDerivWithinAt_pi.mp (hx t ht)) i

/-- Every coordinate face of the nonnegative orthant, including the whole orthant for `I = ∅`, is
invariant under the local GLV flow, in both time directions: along a GLV trajectory on a closed
time segment `[a, b]`, the state at time `a` lies in the face if and only if the state at time `b`
does. Source: Hofbauer and Sigmund (1998), §5.1. The proof from the coordinate integrating factor
is derived here. -/
theorem mem_coordinateFace_iff {r : ι → ℝ} {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : IsTrajectoryOn r A x (Icc a b)) {I : Set ι} :
    x a ∈ coordinateFace I ↔ x b ∈ coordinateFace I := by
  constructor
  · intro h₀
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · obtain ⟨k, hk, h⟩ := coordinate_eq_mul_pos hab hx i
      rw [h]
      exact mul_nonneg (h₀.1 i) hk.le
    · obtain ⟨k, _, h⟩ := coordinate_eq_mul_pos hab hx i
      rw [h, h₀.2 i hi, zero_mul]
  · intro h₁
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · obtain ⟨k, hk, h⟩ := coordinate_eq_mul_pos hab hx i
      have hb := h₁.1 i
      rw [h] at hb
      exact nonneg_of_mul_nonneg_left hb hk
    · obtain ⟨k, hk, h⟩ := coordinate_eq_mul_pos hab hx i
      have hb := h₁.2 i hi
      rw [h] at hb
      exact (mul_eq_zero.mp hb).resolve_right hk.ne'

/-- The forward half of `mem_coordinateFace_iff`: a GLV trajectory segment that starts in a
coordinate face, or in the whole nonnegative orthant for `I = ∅`, stays in it. Source: Hofbauer
and Sigmund (1998), §5.1. The proof from the coordinate integrating factor is derived here. -/
theorem mem_coordinateFace {r : ι → ℝ} {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : IsTrajectoryOn r A x (Icc a b)) {I : Set ι}
    (h₀ : x a ∈ coordinateFace I) : x b ∈ coordinateFace I :=
  (mem_coordinateFace_iff hab hx).mp h₀

/-- The open positive orthant is invariant under the local GLV flow, in both time directions:
along a GLV trajectory on a closed time segment `[a, b]`, the state at time `a` is strictly
positive if and only if the state at time `b` is. Source: Hofbauer and Sigmund (1998), §5.1. The
proof from the integrating factor is derived here. -/
theorem mem_positiveOrthant_iff {r : ι → ℝ} {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : IsTrajectoryOn r A x (Icc a b)) :
    x a ∈ positiveOrthant ↔ x b ∈ positiveOrthant := by
  refine ⟨fun h₀ i => ?_, fun h₁ i => ?_⟩
  · obtain ⟨k, hk, h⟩ := coordinate_eq_mul_pos hab hx i
    rw [h]
    exact mul_pos (h₀ i) hk
  · obtain ⟨k, hk, h⟩ := coordinate_eq_mul_pos hab hx i
    have hb := h₁ i
    rw [h] at hb
    exact pos_of_mul_pos_left hb hk.le

/-- The forward half of `mem_positiveOrthant_iff`: a GLV trajectory segment that starts in the
open positive orthant stays in it. Source: Hofbauer and Sigmund (1998), §5.1. The proof from the
integrating factor is derived here. -/
theorem mem_positiveOrthant {r : ι → ℝ} {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : IsTrajectoryOn r A x (Icc a b))
    (h₀ : x a ∈ positiveOrthant) : x b ∈ positiveOrthant :=
  (mem_positiveOrthant_iff hab hx).mp h₀

end Domains.Biology.Dynamics.GeneralizedLotkaVolterra
