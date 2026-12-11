/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A stabilizing constant need not attain the minimum power cost

Consider the scalar positive bilinear system `x' = -u x + d` with state weight zero and
control weight one. Its output is `(0, u)`. Although every positive constant control is
stabilizing, halving it gives another stabilizing constant with strictly smaller cost.
The argument does not need to solve for the state: the zero state weight removes that term
from the output energy for every disturbance and every state trajectory.
-/

@[expose] public section

open Filter

namespace PositiveBilinearTherapy

/-- **Worst-case output power with zero state weight.**
For a real constant control `u`, scalar state weight zero, and control weight one, the
supremum of the long-run mean output energy is `u²`. The disturbance index type `δ` must be
nonempty. The state paths `x d : ℝ → ℝ` need no regularity: after multiplication by the
zero state weight, the integrand is constant. In particular this applies to the nonempty
class of admissible disturbances, which contains the zero disturbance.

Sources: N. K. Dhingra, M. Colombino, M. R. Jovanović, A. Rantzer and R. S. Smith,
“On the optimal control problem for a class of monotone bilinear systems”,
arXiv:1611.09984v1, equations (1), (2b) and (3); the zero-weight specialization is derived here. -/
theorem zeroStateWeight_gain_eq {δ : Type*} [Nonempty δ] (x : δ → ℝ → ℝ) (u : ℝ) :
    (⨆ d : δ, limsup (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, 0 * (x d t) ^ 2 + u ^ 2) / T) atTop) =
      u ^ 2 := by
  simp only [zero_mul, zero_add, ciSup_const, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  refine (limsup_congr (v := fun _ : ℝ ↦ u ^ 2) ?_).trans (limsup_const _)
  exact (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (div_eq_iff hT.ne').2 (mul_comm _ _)

private theorem scalar_hurwitz_iff (u : ℝ) :
    ((-u) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitz ↔ 0 < u := by
  constructor
  · intro h
    have hmem : ((-u : ℝ) : ℂ) ∈ spectrum ℂ
        (((-u) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)) := by
      rw [Matrix.spectrum_smul_one]
      exact Set.mem_singleton _
    simpa only [Complex.ofReal_re, neg_lt_zero] using h _ hmem
  · exact fun h ↦ Matrix.isHurwitz_smul_one (neg_lt_zero.mpr h)

/-- **A feasible constant need not be an optimal constant.**
In the scalar model `A = 0`, `D(u) = -u`, `B = 1`, `Q = 0`, `R = 1`, the closed-loop
matrix is `-u I`. Let `δ` be any nonempty disturbance index type, with any real state
trajectory `x u d` for each constant control `u` and disturbance `d`. The criterion is the
supremum over `d` of the limsup of the mean output energy on `[0,T]`. Some constant makes
the closed-loop matrix Hurwitz, but no such constant minimizes this criterion even among
Hurwitz constants: every feasible `u` has the strictly cheaper feasible competitor `u / 2`.

Sources: N. K. Dhingra, M. Colombino, M. R. Jovanović, A. Rantzer and R. S. Smith,
“On the optimal control problem for a class of monotone bilinear systems”,
arXiv:1611.09984v1, Assumption 1, Problem 1 and Theorem 3. The nonattainment example for
the stated hypotheses is derived here, not asserted by the source. -/
theorem exists_stabilizing_not_exists_minimizing_constant {δ : Type*} [Nonempty δ]
    (x : ℝ → δ → ℝ → ℝ) :
    let stable := fun u : ℝ ↦ ((-u) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitz
    let gain := fun u : ℝ ↦ ⨆ d : δ,
      limsup (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, 0 * (x u d t) ^ 2 + u ^ 2) / T) atTop
    (∃ u, stable u) ∧ ¬ ∃ u, stable u ∧ ∀ v, stable v → gain u ≤ gain v := by
  dsimp only
  refine ⟨⟨1, (scalar_hurwitz_iff 1).2 zero_lt_one⟩, ?_⟩
  rintro ⟨u, hstable, hmin⟩
  have hu := (scalar_hurwitz_iff u).1 hstable
  have h := hmin (u / 2) ((scalar_hurwitz_iff _).2 (half_pos hu))
  simp only [zeroStateWeight_gain_eq] at h
  nlinarith [sq_pos_of_pos hu]

end PositiveBilinearTherapy
