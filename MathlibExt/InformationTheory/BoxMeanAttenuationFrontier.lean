/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **A coordinate of a bounded-mean contrast stays unshrunk up to an exact noise price.**
Estimate a positive weighted sum of finitely many unknown means in $[-1,1]$ from independent
unbiased readings with variances $c/p_i$, where all precisions and $c$ are positive. Among all
signed
linear estimates, worst squared risk for weights $v$ is the squared sum of the absolute
coefficient errors plus $c\sum_i v_i^2/p_i$. Fix a target coefficient $t_j>0$ and suppose
another coordinate has strictly larger target-to-precision ratio. Some minimizer keeps
$v_j=t_j$ exactly if $c(t_j/p_j)\le\sum_i\max(0,t_i-(t_j/p_j)p_i)$. This includes the
transition price itself; above it every optimal estimate distorts that coordinate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, asks about fixed-design regression risk.
Proved here: the coordinate activation price for a box-constrained contrast.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem box_mean_attenuation_frontier {I : Type*} [Fintype I] (t p : I → ℝ)
    (tp : ∀ i, 0 < t i) (pp : ∀ i, 0 < p i) (j : I) (c : ℝ) (cp : 0 < c)
    (other : ∃ i, t j / p j < t i / p i) :
    let r := t j/p j; let H := fun x : ℝ => ∑ i,max 0 (t i-x*p i)
    let cost := fun v : I → ℝ => (∑ i,|t i-v i|)^2+c*∑ i,(v i)^2/p i
    0<H r ∧ ((∃ v,v j=t j ∧ ∀ w,cost v≤cost w) ↔ c*r≤H r) := by
  classical
  intro r H cost
  have posH : 0<H r := by
    obtain ⟨i,hi⟩ := other; exact sum_pos' (fun k _ => le_max_left _ _)
      ⟨i,mem_univ _,(sub_pos.mpr ((lt_div_iff₀ (pp i)).mp hi)).trans_le (le_max_right _ _)⟩
  have anti : Antitone H := by
    intro a b ab; exact sum_le_sum fun i _ => max_le_max_left _
      (sub_le_sub_left (mul_le_mul_of_nonneg_right ab (pp i).le) _)
  let top := (∑ i,t i)/c
  have total : 0<∑ i,t i := sum_pos (fun i _ => tp i) ⟨j,mem_univ j⟩
  have topP : 0<top := div_pos total cp
  let G := fun z : ℝ => H z-c*z
  have g0 : 0<G 0 := by simpa [G,H,max_eq_right (tp _).le] using total
  have gtop : G top≤0 := by
    have hz : H 0=∑ i,t i := by simp [H,max_eq_right (tp _).le]
    have ct : c*top=∑ i,t i := by dsimp only [top]; field_simp
    exact sub_nonpos.mpr (ct ▸ hz ▸ anti topP.le)
  have cont : Continuous (fun z => -G z) := by dsimp only [G,H]; fun_prop
  obtain ⟨h,hi,zero⟩ := intermediate_value_Icc topP.le cont.continuousOn
    (show (0:ℝ)∈Icc (-G 0) (-G top) from ⟨by linarith only [g0],by linarith only [gtop]⟩)
  have eq : H h=c*h := by change -(H h-c*h)=0 at zero; linarith only [zero]
  have hp := lt_of_le_of_ne hi.1 (by rintro rfl; change -(G 0)=0 at zero; linarith only [zero,g0])
  let a := fun i => min (t i) (h*p i); let z := fun i => a i/(h*p i)
  have B : (∑ i,|t i-a i|)=c*h := by
    rw [←eq]; apply sum_congr rfl; intro i _
    dsimp only [a]; rcases le_total (t i) (h*p i) with l|l
    · simp [min_eq_left l,max_eq_left (sub_nonpos.mpr l)]
    · simp [min_eq_right l,max_eq_right (sub_nonneg.mpr l),
        abs_of_nonneg (sub_nonneg.mpr l)]
  have zi i : z i∈Icc (0:ℝ) 1 := ⟨div_nonneg (le_min (tp i).le (mul_pos hp (pp i)).le)
    (mul_pos hp (pp i)).le,(div_le_one (mul_pos hp (pp i))).mpr (min_le_right _ _)⟩
  have sat i : (t i-a i)*z i=|t i-a i| := by
    rcases le_total (t i) (h*p i) with l|l
    · simp [z,a,min_eq_left l]
    · simp [z,a,min_eq_right l,(mul_pos hp (pp i)).ne',abs_of_nonneg (sub_nonneg.mpr l)]
  have opt (v : I → ℝ) : cost a+c*(∑ i,(v i-a i)^2/p i)≤cost v := by
    let b := ∑ i,|t i-v i|; let k := ∑ i,(a i-v i)*z i
    have lin : c*h+k≤b := by
      rw [←B]; dsimp only [k,b]; rw [←sum_add_distrib]; apply sum_le_sum; intro i _
      rw [←sat]; calc _ = (t i-v i)*z i := by ring
                      _ ≤ |t i-v i| * z i := mul_le_mul_of_nonneg_right (le_abs_self _) (zi i).1
                      _ ≤ |t i-v i| := by
                        simpa using mul_le_mul_of_nonneg_left (zi i).2 (abs_nonneg (t i-v i))
    have energy : (∑ i,(a i)^2/p i)+(∑ i,(v i-a i)^2/p i)-(∑ i,(v i)^2/p i)=2*h*k := by
      dsimp only [k]; rw [←sum_add_distrib,←sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro i _
      dsimp only [z]; field_simp [(pp i).ne',hp.ne']; ring
    dsimp only [cost]; rw [B]; change _ ≤ b^2+_
    nlinarith only [sq_nonneg (b-c*h),mul_nonneg (mul_pos cp hp).le (sub_nonneg.mpr lin),energy,
      congrArg (fun e : ℝ => c*e) energy]
  have test : a j=t j ↔ c*r≤H r := by
    have aj : a j=t j ↔ r≤h := by dsimp only [a,r]; rw [min_eq_left_iff,div_le_iff₀ (pp j)]
    rw [aj]; constructor
    · intro l; exact (mul_le_mul_of_nonneg_left l cp.le).trans (eq ▸ anti l)
    · intro l; by_contra! hlt; have g := anti hlt.le
      nlinarith only [g,l,eq,mul_pos cp (sub_pos.mpr hlt)]
  refine ⟨posH,?_⟩; constructor
  · rintro ⟨v,hit,best⟩; have o := opt v; have le := best a
    have z₀ := single_le_sum (f:=fun i => (v i-a i)^2/p i)
      (fun i _ => div_nonneg (sq_nonneg _) (pp i).le) (mem_univ j)
    have same : (v j-a j)^2/p j=0 := by
      apply le_antisymm _ (div_nonneg (sq_nonneg _) (pp j).le)
      by_contra! p₀; linarith only [o,le,mul_pos cp (p₀.trans_le z₀)]
    have vj := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp same).resolve_right (pp j).ne'))
    exact test.mp (vj ▸ hit)
  · intro l; refine ⟨a,test.mpr l,fun v => ?_⟩
    have sn := sum_nonneg (s:=univ) (fun i _ => div_nonneg (sq_nonneg (v i-a i)) (pp i).le)
    exact (le_add_of_nonneg_right (mul_nonneg cp.le sn)).trans (opt v)

end InformationTheory
