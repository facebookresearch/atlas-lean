/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Scalar Newton–Schulz examples outside the positive convergence interval

See *The Polar Express*, arXiv:2505.16932v5, §1.2, equation (2) and the paragraph after it
(printed p. 3), for the cubic and convergence on $[-1,1]$. The outside-interval examples
below are deductions from the cubic, not claims quoted from that source.
-/

namespace Matrix

open Filter Function Set
open scoped Topology

private lemma tendsto_polarNewtonSchulzScalar_of_mem_Ioc {a : ℝ} (ha : a ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) a) atTop (𝓝 1) := by
  let u (k : ℕ) := (polarNewtonSchulzScalar^[k]) a
  have hstep (k : ℕ) : u (k + 1) = polarNewtonSchulzScalar (u k) :=
    iterate_succ_apply' _ _ _
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 3)
  have hmem (k : ℕ) : u k ∈ Ioc 0 1 := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [hstep]
      exact polarNewtonSchulzScalar_mem_Ioc ih.1 (ih.2.trans_lt hsqrt)
  have hmono : Monotone u := monotone_nat_of_le_succ fun k => by
    rw [hstep]
    rcases (hmem k).2.lt_or_eq with hk | hk
    · exact (lt_polarNewtonSchulzScalar (hmem k).1 hk).le
    · rw [hk, polarNewtonSchulzScalar_one]
  have hbdd : BddAbove (range u) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem k).2⟩
  let L := ⨆ k, u k
  have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hshift : Tendsto (fun k => polarNewtonSchulzScalar (u k)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, hstep] using hlim.comp (tendsto_add_atTop_nat 1)
  have hcont : Continuous polarNewtonSchulzScalar := by
    unfold polarNewtonSchulzScalar
    fun_prop
  have hfixed : polarNewtonSchulzScalar L = L :=
    tendsto_nhds_unique ((hcont.tendsto L).comp hlim) hshift
  have hLpos : 0 < L := ha.1.trans_le (le_ciSup hbdd 0)
  have hLle : L ≤ 1 := ciSup_le fun k => (hmem k).2
  have hL : L = 1 := hLle.eq_of_not_lt fun hlt =>
    (ne_of_gt (lt_polarNewtonSchulzScalar hLpos hlt)) hfixed
  exact hL ▸ hlim

/-- The interval $(0,\sqrt 3)$ is sufficient, not necessary, for the scalar cubic iteration
to converge to $1$. An initial $x>\sqrt 3$ with $x^3-3x-4=0$ maps to $-2$ and then to $1$.
In contrast, $9/5$ maps to $-27/125$ and converges to $-1$, by oddness and the positive basin.
Both examples follow from the scalar Newton–Schulz formula. -/
public theorem polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ)) := by
  constructor
  · let g (x : ℝ) := x ^ 3 - 3 * x - 4
    have hg : Continuous g := by dsimp [g]; fun_prop
    obtain ⟨x, hx, hroot⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 3)
      hg.continuousOn (show (0 : ℝ) ∈ Ioo (g 2) (g 3) by norm_num [g])
    have hsqrt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hfirst : polarNewtonSchulzScalar x = -2 := by
      unfold polarNewtonSchulzScalar
      dsimp [g] at hroot
      linarith
    refine ⟨x, hsqrt.trans hx.1, hroot, hfirst, ?_⟩
    rw [iterate_succ_apply' _ 1, iterate_one, hfirst]
    norm_num [polarNewtonSchulzScalar]
  · let a : ℝ := 27 / 125
    have ha : a ∈ Ioc 0 1 := by norm_num [a]
    have hfirst : polarNewtonSchulzScalar (9 / 5) = -a := by
      norm_num [polarNewtonSchulzScalar, a]
    have hneg (k : ℕ) :
        (polarNewtonSchulzScalar^[k]) (-a) = -((polarNewtonSchulzScalar^[k]) a) := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [iterate_succ_apply', ih, polarNewtonSchulzScalar_neg]
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [iterate_succ_apply, hfirst, hneg] using
      (tendsto_polarNewtonSchulzScalar_of_mem_Ioc ha).neg

end Matrix
