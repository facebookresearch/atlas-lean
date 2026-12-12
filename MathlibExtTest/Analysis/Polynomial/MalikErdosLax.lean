/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.MalikErdosLax
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.NormNum

namespace MalikErdosLaxTest
open Polynomial Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma circle_eval (p : ℂ[X]) (x : AddCircle (2 * π)) :
    p.toAddCircle x = p.eval (x.toCircle : ℂ) := by simp [toAddCircle, aeval_continuousMap_apply]

-- Radius two and two distinct roots: for X²+4 the derivative norm is 2, while
-- the upper bound is 10/3. The maximum of |p| is attained at 1.
example : let p : ℂ[X] := X ^ 2 + C 4
    (∀ w ∈ p.roots, 2 ≤ ‖w‖) ∧ ‖p.toAddCircle‖ = 5 ∧ ‖p.derivative.toAddCircle‖ = 2 ∧
      ‖p.derivative.toAddCircle‖ < (p.natDegree : ℝ) / (1 + 2) * ‖p.toAddCircle‖ := by
  let p : ℂ[X] := X ^ 2 + C 4
  have roots (w : ℂ) (hw : w ∈ p.roots) : 2 ≤ ‖w‖ := by
    have eq := (isRoot_of_mem_roots hw).eq_zero
    have e : w ^ 2 = -4 := eq_neg_of_add_eq_zero_left (by simpa [p] using eq)
    have sq := congrArg norm e; rw [norm_pow, norm_neg] at sq; norm_num at sq
    nlinarith [norm_nonneg w]
  have point (x : AddCircle (2 * π)) : ‖p.derivative.toAddCircle x‖ = 2 := by
    rw [circle_eval]; norm_num [p, derivative_pow, norm_mul]
  have der : ‖p.derivative.toAddCircle‖ = 2 := by
    apply le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr (fun x ↦ (point x).le))
    simpa only [point] using p.derivative.toAddCircle.norm_coe_le_norm 0
  have normp : ‖p.toAddCircle‖ = 5 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by norm_num)).mpr; intro x; rw [circle_eval]
      change ‖p.eval _‖ ≤ 5; simp only [p, eval_add, eval_pow, eval_X, eval_C]
      calc
        _ ≤ ‖(x.toCircle : ℂ) ^ 2‖ + ‖(4 : ℂ)‖ := norm_add_le ..
        _ = 5 := by norm_num [norm_pow]
    · have atOne := p.toAddCircle.norm_coe_le_norm 0
      rw [circle_eval] at atOne
      have val : ‖p.eval ((0 : AddCircle (2 * π)).toCircle : ℂ)‖ = 5 := by norm_num [p]
      rwa [val] at atOne
  refine ⟨roots, normp, der, ?_⟩
  change ‖p.derivative.toAddCircle‖ < (p.natDegree : ℝ) / _ * ‖p.toAddCircle‖
  rw [der, normp]; norm_num [p, natDegree_X_pow_add_C]

-- A repeated boundary root attains the Erdős–Lax constant; an interior root need not obey it.
example : let p : ℂ[X] := (X + 1) ^ 3
    ‖p.toAddCircle‖ = 8 ∧ ‖p.derivative.toAddCircle‖ = 12 := by
  obtain ⟨_, _, h, e⟩ := malik_erdos_lax_sharp 3 (by decide) (ρ := 1) le_rfl
  rw [h] at e; constructor <;> norm_num at * <;> assumption

example : (1 : ℝ) / 2 * ‖(X : ℂ[X]).toAddCircle‖ < ‖(X : ℂ[X]).derivative.toAddCircle‖ := by
  have one : ‖(X : ℂ[X]).toAddCircle‖ = 1 := by
    apply le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr (fun x ↦ by simp [circle_eval]))
    simpa [circle_eval] using (X : ℂ[X]).toAddCircle.norm_coe_le_norm 0
  rw [one]; norm_num

end MalikErdosLaxTest
