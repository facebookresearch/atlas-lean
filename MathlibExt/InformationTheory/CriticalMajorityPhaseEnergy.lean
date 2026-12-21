/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

namespace InformationTheory
open Filter Topology Set Finset

/-- **Critical alternating noisy majorities have a fixed total asymptotic squared signal.**
Let $F(z)=z(1-z^2/3)$, $Y(z)=kF(z)$ and $H(z)=F(Y(z))/k$, with $2/3\le k\le3/2$. Start from any
$u\in(0,1]$, let $x_n=H^n(u)$ and $y_n=Y(x_n)$. Then $n x_n^2$ tends to $3/(2(1+k^2))$ and
$n y_n^2$ tends to $3k^2/(2(1+k^2))$, so $n(x_n^2+y_n^2)$ tends to $3/2$ whatever $k$ is.

Read as a process: if each layer takes the majority of three independent signs of equal mean and
applies an independent symmetric output error, with small-signal multipliers alternating between
$k$ and $1/k$, then $x_n$ and $y_n$ are the sign means after $n$ two-layer rounds and one layer
later, and the limits say that the imbalance moves signal between the two phases; that
identification with the process is not proved here, and the theorem concerns the maps above.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §17.2, p. 345, uses majority decoding for binary repetitions.
Proved here: the exact critical two-phase constants and their invariant sum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem critical_majority_phase_energy (k u : ℝ) (gain : k ∈ Icc (2 / 3 : ℝ) (3 / 2))
    (start : u ∈ Ioc (0 : ℝ) 1) :
    let F:=fun z : ℝ=>z*(1-z^2/3); let Y:=fun z=>k*F z; let H:=fun z=>F (Y z)/k
    let x:=fun n : ℕ=>H^[n] u; let y:=fun n=>Y (x n)
    Tendsto (fun n : ℕ=>(n:ℝ)*(x n)^2) atTop (𝓝 (3/(2*(1+k^2)))) ∧
      Tendsto (fun n : ℕ=>(n:ℝ)*(y n)^2) atTop (𝓝 (3*k^2/(2*(1+k^2)))) ∧
      Tendsto (fun n : ℕ=>(n:ℝ)*((x n)^2+(y n)^2)) atTop (𝓝 (3/2)) := by
  intro F Y H x y; obtain ⟨kl,ku⟩:=gain; have kp : 0<k := by linarith
  have layer z (h : z∈Ioc (0:ℝ) 1) : 0<F z ∧ F z<z ∧ F z≤2/3 := by
    have sq:=pow_le_pow_left₀ h.1.le h.2 2; dsimp only [F]
    exact ⟨mul_pos h.1 (by nlinarith only [sq]),by nlinarith only [pow_pos h.1 3],
      by nlinarith only [mul_nonneg (sq_nonneg (z-1)) (show 0≤z+2 by linarith [h.1])]⟩
  have phys z (h : z∈Ioc (0:ℝ) 1) : Y z∈Ioc (0:ℝ) 1 := by
    have l:=layer z h; refine ⟨mul_pos kp l.1,?_⟩
    change k*F z≤1; nlinarith only [mul_le_mul ku l.2.2 l.1.le (by norm_num)]
  have step n : x (n+1)=H (x n) := Function.iterate_succ_apply' _ _ _
  have contract z (h : z∈Ioc (0:ℝ) 1) : 0<H z ∧ H z<z := by
    have l:=layer (Y z) (phys z h); have a:=l.2.1; change F (Y z)<k*F z at a
    exact ⟨div_pos l.1 kp,(div_lt_iff₀ kp).mpr
      (by nlinarith only [a,mul_lt_mul_of_pos_left (layer z h).2.1 kp])⟩
  have box n : x n∈Ioc (0:ℝ) 1 := by
    induction n with
    | zero => exact start
    | succ n ih => rw [step]; exact ⟨(contract _ ih).1,((contract _ ih).2.le.trans ih.2)⟩
  have anti : Antitone x := antitone_nat_of_succ_le fun n=>by
    rw [step]; exact (contract _ (box n)).2.le
  let l:=⨅ n,x n; have lower : BddBelow (Set.range x)  := ⟨0,fun z ⟨n,e⟩=>e ▸ (box n).1.le⟩
  have lim : Tendsto x atTop (𝓝 l) := tendsto_atTop_ciInf anti lower
  have l0 : l=0 := by
    have cont : Continuous H := by dsimp only [H,F,Y]; fun_prop
    have one:=cont.continuousAt.tendsto.comp lim
    have actual : Tendsto (fun n=>H (x n)) atTop (𝓝 l) := by
      simpa only [Function.comp_def,←step] using lim.comp (tendsto_add_atTop_nat 1)
    have fixed : H l=l := tendsto_nhds_unique one actual
    have nn : 0≤l := le_ciInf fun n=>(box n).1.le
    by_contra ne; have hi : l≤1 := (ciInf_le lower 0).trans (box 0).2
    exact (contract l ⟨lt_of_le_of_ne nn (Ne.symm ne),hi⟩).2.ne fixed
  rw [l0] at lim
  have ly : Tendsto y atTop (𝓝 0) := by
    have cont : Continuous Y := by dsimp only [Y,F]; fun_prop
    have h:=cont.continuousAt.tendsto.comp lim; simpa [y,Y,F,Function.comp_def] using h
  let J:=fun z : ℝ=>(2/3-z^2/9)/(1-z^2/3)^2
  have delta z (h : z∈Ioc (0:ℝ) 1) : 1/(F z)^2-1/z^2=J z := by
    have sq:=pow_le_pow_left₀ h.1.le h.2 2
    have pos : 0<1-z^2/3 := by nlinarith only [sq]
    let v:=1-z^2/3; have nz : v≠0:=pos.ne'
    change 1/(z*v)^2-1/z^2=(2/3-z^2/9)/v^2
    field_simp [h.1.ne',nz]; dsimp only [v]; ring
  let U:=fun n=>1/(x n)^2
  have diff n : U (n+1)-U n=J (x n)+k^2*J (y n) := by
    have d:=delta (x n) (box n); have e:=delta (y n) (phys _ (box n))
    have ry : k^2/(y n)^2=1/(F (x n))^2 := by dsimp only [y,Y]; field_simp
    dsimp only [U]; rw [step]; change 1/(F (y n)/k)^2-_= _
    rw [div_pow,div_div_eq_mul_div]; linear_combination d+k^2*e+ry
  have ct : ContinuousAt J 0 := by dsimp [J]; fun_prop (disch := norm_num)
  have ld : Tendsto (fun n=>U (n+1)-U n) atTop (𝓝 (2/3+k^2*(2/3))) := by
    simp_rw [diff]; have h:=(ct.tendsto.comp lim).add ((ct.tendsto.comp ly).const_mul (k^2))
    simpa [J,Function.comp_def] using h
  have avg:=ld.cesaro; simp_rw [sum_range_sub] at avg
  have inv : Tendsto (fun n : ℕ=>U n/(n:ℝ)) atTop (𝓝 (2/3+k^2*(2/3))) := by
    have h:=avg.add (tendsto_const_div_atTop_nhds_zero_nat (U 0)); rw [add_zero] at h
    convert h using 1; funext n; ring
  have even : Tendsto (fun n : ℕ=>(n:ℝ)*(x n)^2) atTop (𝓝 (3/(2*(1+k^2)))) := by
    have h:=inv.inv₀ (by positivity); convert h using 1
    · funext n; simp [U,div_eq_mul_inv,mul_comm]
    · field_simp
  have ratio : Tendsto (fun n=>(1-(x n)^2/3)^2) atTop (𝓝 1) := by
    have ct : Continuous (fun z : ℝ=>(1-z^2/3)^2) := by fun_prop
    simpa [Function.comp_def] using ct.continuousAt.tendsto.comp lim
  have odd : Tendsto (fun n : ℕ=>(n:ℝ)*(y n)^2) atTop (𝓝 (3*k^2/(2*(1+k^2)))) := by
    have h:=(even.mul ratio).const_mul (k^2); convert h using 1
    · funext n; dsimp only [y,Y,F]; ring
    · ring
  refine ⟨even,odd,?_⟩; have h:=even.add odd; convert h using 1
  · funext n; ring
  · field_simp

end InformationTheory
