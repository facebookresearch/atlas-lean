/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter
open scoped Topology BigOperators

/-- **Critical relaxation of the three-input equality tree.**
Independent bit leaves have success chance $p$ strictly between one third and two thirds.
Each gate returns true exactly when all three inputs agree. If $p_j$ is the root's
success chance at depth $j$, its even-depth subsequence decreases to one third. At
depth $2j$ the scaled squared deviation $j(3p_{2j}-1)^2$ tends to one quarter. Thus the
neutral fixed point has polynomial, not geometric, attraction in this interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.27(d), p. 88, asks about iterating the three-input equality
gate. The bias dynamics and convergence rate are proved here. -/
theorem recursive_equality_bias (p : ℝ) (hp : p ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    let f := fun z : ℝ => z^3+(1-z)^3
    let x := fun j => f^[2*j] p
    StrictAnti x ∧ Tendsto x atTop (𝓝 (1/3)) ∧
      Tendsto (fun j : ℕ => (j:ℝ)*(3*x j-1)^2) atTop (𝓝 (1/4)) := by
  intro f x
  let y := fun j => 3*x j-1
  have next j : y (j+1)=y j*(1-(y j)^2*(2-y j)) := by
    dsimp only [y,x]; rw [show 2*(j+1)=2+(2*j) by omega,Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]; dsimp only [f]; ring
  have step' t (h : t∈Set.Ioo (0:ℝ) 1) : 0<t*(1-t^2*(2-t)) ∧ t*(1-t^2*(2-t))<t := by
    have factor : 1-t^2*(2-t)=(1-t)*(1+t-t^2) := by ring
    have u : 0<1+t-t^2 := by nlinarith only [mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)]
    exact ⟨factor ▸ mul_pos h.1 (mul_pos (sub_pos.mpr h.2) u),by
      nlinarith only [mul_pos (pow_pos h.1 3) (by linarith only [h.2] : 0<2-t)]⟩
  have bounds j : y j∈Set.Ioo (0:ℝ) 1 := by
    induction j with
    | zero => change 0 < 3*p-1 ∧ 3*p-1<1; constructor <;> linarith only [hp.1,hp.2]
    | succ j ih => rw [next]; exact ⟨(step' _ ih).1,(step' _ ih).2.trans ih.2⟩
  have down : StrictAnti y := strictAnti_nat_of_succ_lt (fun j => next j ▸ (step' _ (bounds j)).2)
  let a := ⨅ j,y j
  have lower : BddBelow (Set.range y) := ⟨0,fun t ⟨j,e⟩ => e ▸ (bounds j).1.le⟩
  have lim : Tendsto y atTop (𝓝 a) := tendsto_atTop_ciInf down.antitone lower
  have aa : a=a*(1-a^2*(2-a)) := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr lim)
    simpa only [next] using (lim.mul (tendsto_const_nhds.sub ((lim.pow 2).mul
      (tendsto_const_nhds.sub lim))))
  have small : a<1 := (ciInf_le lower 0).trans_lt (bounds 0).2
  have z : a=0 := by
    have e : a^3*(2-a)=0 := by linarith only [aa]
    exact pow_eq_zero_iff (by decide) |>.mp ((mul_eq_zero.mp e).resolve_right (by linarith))
  rw [z] at lim
  let v := fun j => 1/(y j)^2
  let g := fun t : ℝ => (2-t)*(2-t^2*(2-t))/(1-t^2*(2-t))^2
  have inc j : v (j+1)-v j=g (y j) := by
    have nn := (bounds j).1.ne'
    have nz : 1-y j^2*(2-y j)≠0 := fun h => (bounds (j+1)).1.ne' (by rw [next,h,mul_zero])
    dsimp only [v,g]; rw [next]; field_simp [nn,nz]; ring
  have cg : ContinuousAt g 0 := by dsimp only [g]; fun_prop (disch := norm_num)
  have incLim : Tendsto (fun j => v (j+1)-v j) atTop (𝓝 4) := by
    simp_rw [inc]; rw [show (4:ℝ)=g 0 by norm_num [g]]; exact cg.tendsto.comp lim
  have avg := incLim.cesaro
  simp only [sum_range_sub] at avg
  have nlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*v n) atTop (𝓝 4) := by
    have zero := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    convert avg.add (zero.mul_const (v 0)) using 1 <;> first | (funext n; simp; ring) | norm_num
  refine ⟨fun i j lt => by have h := down lt; dsimp only [y] at h; linarith,?_,?_⟩
  · have h := (lim.add_const 1).div_const 3
    convert h using 1 <;> first | (funext j; dsimp only [y]; ring) | norm_num
  · have h := nlim.inv₀ (by norm_num)
    simpa only [mul_inv_rev,inv_inv,v,one_div,y,mul_comm] using h

end MathlibExt.Probability
