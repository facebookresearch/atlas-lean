/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory intervalIntegral

private lemma diamond_fold (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (-1:ℝ)..1, f (1 - |x|)) = 2 * ∫ t in (0:ℝ)..1, f t := by
  have cont : Continuous (fun x : ℝ => f (1-|x|)) := hf.comp (continuous_const.sub continuous_abs)
  rw [← integral_add_adjacent_intervals (b := 0)
    (cont.intervalIntegrable ..) (cont.intervalIntegrable ..)]
  have left : (∫ x in (-1:ℝ)..0, f (1-|x|)) = ∫ x in (0:ℝ)..1, f x := by
    calc
      _ = ∫ x in (-1:ℝ)..0, f (x+1) := by
        apply integral_congr; intro x hx; rw [Set.uIcc_of_le (by norm_num)] at hx
        change f (1-|x|) = f (x+1)
        rw [abs_of_nonpos hx.2]; congr 1; ring
      _ = _ := by rw [integral_comp_add_right]; norm_num
  have right : (∫ x in (0:ℝ)..1, f (1-|x|)) = ∫ x in (0:ℝ)..1, f x := by
    calc
      _ = ∫ x in (0:ℝ)..1, f (1-x) := by
        apply integral_congr; intro x hx; rw [Set.uIcc_of_le (by norm_num)] at hx
        change f (1-|x|) = f (1-x)
        rw [abs_of_nonneg hx.1]
      _ = _ := by rw [integral_comp_sub_left]; norm_num
  rw [left,right]; ring

private lemma triangle_primitive : (∫ t in (0:ℝ)..1, negMulLog t) = 1/4 := by
  let F := fun x : ℝ => x^2/4 - x*(x*log x)/2
  have hc : Continuous F := ((continuous_id.pow 2).div_const 4).sub
    ((continuous_id.mul continuous_mul_log).div_const 2)
  have hd x (hx : x ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt F (negMulLog x) x := by
    have ne := hx.1.ne'; dsimp only [F]; unfold negMulLog
    convert ((((hasDerivAt_id x).pow 2).div_const 4).sub
      (((hasDerivAt_id x).mul ((hasDerivAt_id x).mul (hasDerivAt_log ne))).div_const 2)) using 1
    · funext z; dsimp
    · dsimp; field_simp [ne]; ring
  rw [integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc.continuousOn hd
    (continuous_negMulLog.intervalIntegrable ..)]; norm_num [F]

/-- **The two coordinates of a point uniform on the unit diamond share 1 − log 2 nats.**
The joint density on $|x|+|y|\le1$ is one half. Integrating a vertical slice gives the
marginal density $1-|x|$ for $|x|\le1$; by symmetry the other marginal is the same.
Each marginal has differential entropy one half nat and the joint entropy is $\log 2$.
The difference of the marginal entropy sum and the joint entropy is strictly positive.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.16(a), p. 177, asks for information between coordinates in
several planar norm balls. The slice and entropy integrals here settle the diamond case only.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem diamond_marginal_information :
    let m := fun x : ℝ => ∫ _y in (-(1 - |x|))..(1 - |x|), (1/2 : ℝ)
    let H := ∫ x in (-1:ℝ)..1, negMulLog (m x)
    let J := ∫ x in (-1:ℝ)..1, ∫ _y in (-(1 - |x|))..(1 - |x|), negMulLog (1/2)
    (∀ x ∈ Set.Icc (-1:ℝ) 1, m x = 1 - |x|) ∧ (∫ x in (-1:ℝ)..1, m x) = 1 ∧
      H = 1/2 ∧ J = log 2 ∧ 2 * H - J = 1 - log 2 ∧ 0 < 2 * H - J := by
  intro m H J
  have marg x : m x = 1-|x| := by simp [m]; ring
  have mass : (∫ x in (-1:ℝ)..1, m x) = 1 := by
    simp_rw [marg]; have h := diamond_fold id continuous_id
    simpa [id,integral_id] using h
  have ent : H = 1/2 := by
    dsimp only [H]; simp_rw [marg]
    rw [diamond_fold negMulLog continuous_negMulLog,triangle_primitive]; norm_num
  have j : J = log 2 := by
    have slice x : (∫ _y in (-(1-|x|))..(1-|x|), negMulLog (1/2)) = m x * log 2 := by
      rw [marg,intervalIntegral.integral_const]; simp [smul_eq_mul,negMulLog]; ring
    dsimp only [J]; simp_rw [slice]; rw [intervalIntegral.integral_mul_const,mass,one_mul]
  refine ⟨fun x _ => marg x,mass,ent,j,by rw [ent,j]; ring,?_⟩
  rw [ent,j]; linarith [log_lt_sub_one_of_pos (by norm_num : 0 < (2:ℝ)) (by norm_num)]

end InformationTheory
