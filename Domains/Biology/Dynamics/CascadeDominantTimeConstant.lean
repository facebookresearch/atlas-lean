/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Dominant time constant of a linear cascade

The impulse response of a cascade of first-order low-pass stages with distinct time constants is
a sum of decaying exponentials; at long times the stage with the longest time constant dominates
(`tendsto_cascadeResponse_div`).

Source: S. Nikonov, N. Engheta and E. N. Pugh Jr., "Kinetics of recovery of the dark-adapted
salamander rod photoresponse", Journal of General Physiology 111(1) (1998), 7–37, Theorem 2,
Theorem 3 and Appendix I, https://doi.org/10.1085/jgp.111.1.7.
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.LinearCascade

open Filter Finset
open scoped Topology

/-- **Dominant time constant of a linear cascade.** Consider a cascade of `n + 1` first-order
low-pass stages with rates `a i = 1 / τ i > 0`, distinct and listed in decreasing order (so that
the time constants `τ i` increase and the last stage has the longest one), and an overall gain
`C ≠ 0`. Its impulse response is
`e*(t) = C ∑ i, e^{-a i t} / ∏_{j ≠ i} (a j - a i)`. With
`C' = C / ∏_{j ≠ last} (a j - a last)`, the ratio `e*(t) / (C' e^{-a last t})` tends to `1` as
`t → ∞`: for every `δ > 0` there is a time after which `e*(t) = C' e^{-t / τ last} (1 + ε(t))`
with `|ε(t)| < δ`.

Source: S. Nikonov, N. Engheta and E. N. Pugh Jr., "Kinetics of recovery of the dark-adapted
salamander rod photoresponse", Journal of General Physiology 111(1) (1998), 7–37, Theorem 2,
Theorem 3 and Appendix I (Eqs. A2.1–A2.4), https://doi.org/10.1085/jgp.111.1.7. -/
public theorem tendsto_cascadeResponse_div {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : StrictAnti a)
    (C : ℝ) (hC : C ≠ 0) :
    Tendsto (fun t : ℝ =>
      (C * ∑ i, Real.exp (-a i * t) / ∏ j ∈ univ.erase i, (a j - a i)) /
        (C / (∏ j ∈ univ.erase (Fin.last n), (a j - a (Fin.last n))) *
          Real.exp (-a (Fin.last n) * t))) atTop (𝓝 1) := by
  set l := Fin.last n
  have hP : ∀ i, ∏ j ∈ univ.erase i, (a j - a i) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    exact sub_ne_zero.mpr fun h => hji (ha.injective h)
  have hlt : ∀ i, i ≠ l → a l < a i := fun i hi =>
    ha (lt_of_le_of_ne (Fin.le_last i) hi)
  -- Rewrite the ratio as a finite sum of exponentials in the rate gaps.
  have heq : (fun t : ℝ =>
      (C * ∑ i, Real.exp (-a i * t) / ∏ j ∈ univ.erase i, (a j - a i)) /
        (C / (∏ j ∈ univ.erase l, (a j - a l)) * Real.exp (-a l * t))) =
      fun t => ∑ i, (∏ j ∈ univ.erase l, (a j - a l)) / (∏ j ∈ univ.erase i, (a j - a i)) *
        Real.exp (-(a i - a l) * t) := by
    funext t
    have hPl := hP l
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPi := hP i
    have hexp : Real.exp (-(a i - a l) * t) = Real.exp (-a i * t) / Real.exp (-a l * t) := by
      rw [← Real.exp_sub]
      ring_nf
    rw [hexp]
    field_simp
  rw [heq]
  have hlim : Tendsto (fun t : ℝ => ∑ i, (∏ j ∈ univ.erase l, (a j - a l)) /
      (∏ j ∈ univ.erase i, (a j - a i)) * Real.exp (-(a i - a l) * t)) atTop
      (𝓝 (∑ i, if i = l then (1 : ℝ) else 0)) := by
    apply tendsto_finsetSum
    intro i _
    by_cases hi : i = l
    · subst hi
      simp only [ite_true, sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one]
      rw [div_self (hP _)]
      exact tendsto_const_nhds
    · simp only [hi, ite_false]
      have hgap : 0 < a i - a l := sub_pos.mpr (hlt i hi)
      have h0 : Tendsto (fun t : ℝ => Real.exp (-(a i - a l) * t)) atTop (𝓝 0) := by
        have : Tendsto (fun t : ℝ => -(a i - a l) * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        exact Real.tendsto_exp_atBot.comp this
      simpa using h0.const_mul ((∏ j ∈ univ.erase l, (a j - a l)) /
        (∏ j ∈ univ.erase i, (a j - a i)))
  simpa using hlim

end MathlibExt.Biology.Dynamics.LinearCascade
