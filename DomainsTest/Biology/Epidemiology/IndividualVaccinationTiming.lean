/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.IndividualVaccinationCapacity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Boundary checks for the individual timing problem -/

public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
open Domains.Biology.Epidemiology.IndividualVaccinationTiming

namespace DomainsTest.Biology.Epidemiology.IndividualVaccinationTiming

private noncomputable def risk : Risk where
  F t := (1 - Real.exp (-(t : ℝ))) / 2
  q := 1 / 2
  initial := by norm_num
  continuous := by fun_prop
  increasing := by
    intro x y h
    have hh : (x : ℝ) < y := h
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hh)]
  limit := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun x : ℝ≥0 ↦ x) atTop atTop))
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hh).div_const 2
  below_one := by norm_num

/-- Constant susceptible pool and unit capacity for a nondepleting bounded-law test. -/
def constantPool : CapacityInputs where
  u := 1
  positive := zero_lt_one
  S _ := 1
  continuous := continuous_const
  decreasing := antitone_const
  initial := zero_lt_one
  nonneg _ := zero_le_one
  diverges := by simp

-- In the same model, changing only the cost crosses the threshold in both directions.
example : cost risk 2 2 0 < cost risk 2 2 (Measure.dirac 0) := by
  apply never_unique risk (by norm_num) (by norm_num [risk]) (by simp [Admissible])
  exact Measure.dirac_ne_zero

example : cost risk 2 (1 / 2) (Measure.dirac 0) < cost risk 2 (1 / 2) 0 := by
  apply immediate_unique risk (by norm_num) (by norm_num [risk]) (by simp [Admissible])
  exact Ne.symm Measure.dirac_ne_zero

-- At exact equality, a strictly fractional atom is optimal, not a policy at a later time.
example : ∀ ν, Admissible ν → cost risk 2 1 ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0) ≤ cost risk 2 1 ν := by
  have hm : Admissible ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 0) := by norm_num [Admissible]
  exact (unbounded_optima risk (by norm_num) hm).2
    (Or.inr (Or.inr ⟨by norm_num [risk], _, by norm_num, rfl⟩))

example : cost risk 2 1 0 < cost risk 2 1 (Measure.dirac 1) := by
  simp [cost, excess, risk]

example : ¬ BoundedLaw 1 (fun _ ↦ 1) (Measure.dirac 0) := by
  intro h
  simpa using h.2.1

-- At the bounded equality threshold the only minimizer is never, not an arbitrary mixture.
example (μ : Measure ℝ≥0) (hm : BoundedLaw 1 (fun _ ↦ 1) μ) :
    cost risk 2 1 μ = cost risk 2 1 0 ↔ μ = 0 :=
  bounded_tie_unique risk constantPool.toCapacity (by norm_num) (by norm_num [risk]) hm

-- At t = 0 a Dirac law jumps from zero to one, and mass larger than one is inadmissible.
example : scheduledBy (Measure.dirac 0) (-1) = 0 ∧ scheduledBy (Measure.dirac 0) 0 = 1 := by
  norm_num [scheduledBy, Measure.real]

example : ¬ Admissible ((2 : ℝ≥0∞) • Measure.dirac 0) := by
  rw [admissible_immediate_iff]; norm_num

-- A genuine bounded optimizer exists for strictly favorable costs for a constant susceptible pool.
example : ∃ θ : ℝ≥0, 0 < θ ∧ BoundedLaw 1 (fun _ ↦ 1) (stopped constantPool.toCapacity θ) ∧
    ∀ μ, BoundedLaw 1 (fun _ ↦ 1) μ →
      cost risk 2 (1 / 2) (stopped constantPool.toCapacity θ) ≤ cost risk 2 (1 / 2) μ := by
  obtain ⟨θ, hp, -, hb, hmin, -, -⟩ := bounded_optimum_from_pool risk constantPool
    (i := 2) (v := 1 / 2) (by norm_num) (by norm_num) (by norm_num [risk])
  exact ⟨θ, hp, hb, hmin⟩

-- A clock with finite depletion at one: the right derivative switches there, and the
-- residual-capacity survival is exactly the positive part of `1 - t` on nonnegative time.
private noncomputable def depleting : Capacity where
  u := 1
  positive := zero_lt_one
  S t := max (1 - t) 0
  initial_pos := by norm_num
  earlier := by
    intro x y _ hxy hy
    exact hy.trans_le (max_le_max_right 0 (sub_le_sub_left hxy 1))
  nonneg _ _ := le_max_right _ _
  survival t := max (1 - t) 0
  initial := by norm_num
  continuous := by fun_prop
  decreasing := fun _ _ _ _ h ↦ max_le_max_right 0 (sub_le_sub_left h 1)
  remaining _ _ := le_max_right _ _
  live _ _ := Iff.rfl
  ode := by
    intro x _ hx
    have hp : 0 < 1 - x := (lt_max_iff.mp hx).resolve_right (lt_irrefl _)
    have dd : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have he : (fun y : ℝ ↦ max (1 - y) 0) =ᶠ[𝓝 x] fun y ↦ 1 - y := by
      filter_upwards [Iio_mem_nhds (show x < 1 by linarith)] with y hy
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hy))
    rw [max_eq_left hp.le, neg_mul, div_mul_cancel₀ _ hp.ne']
    exact (dd.congr_of_eventuallyEq he).hasDerivWithinAt

-- Either endpoint order is possible, including equality with depletion. Test both the
-- total and the *left* limit, which rules out a spurious terminal atom.
example : (stopped depleting (1 / 2)).real univ < 1 :=
  ((stopped_endpoints depleting (1 / 2)).1 (by norm_num [depleting])).2

example : Tendsto (scheduledBy (stopped depleting 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) ∧
    (stopped depleting 1).real univ = 1 :=
  (stopped_endpoints depleting 1).2 1 le_rfl (by norm_num [depleting])

example : (stopped depleting 2).real univ = 1 :=
  ((stopped_endpoints depleting 2).2 1 (by norm_num) (by norm_num [depleting])).2

end DomainsTest.Biology.Epidemiology.IndividualVaccinationTiming
