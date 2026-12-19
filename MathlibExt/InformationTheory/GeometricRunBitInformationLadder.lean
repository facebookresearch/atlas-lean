/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Adjacent binary digits of a geometric run exchange information at a fixed odds sum.**
The number of successes before a failure has mass $(1-z)z^n$, $0<z<1$. A width-$k$ bit
alternates between $k$ counts off and $k$ on, starting off at zero; a power-of-two width
reads the corresponding binary digit. Its Fisher information in log continuation probability
is $k^2z^k/(1+z^k)^2$. The twice-as-wide bit is at least as informative exactly when
$z^k+1/z^k\le2+2\sqrt3$. Equality gives a tie. Once a doubling loses information, all
subsequent doublings lose strictly. No assumption that distinct bits are observed jointly
is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.6, p. 266, poses a run-length compression problem.
Proved here: the alternating-block probability and the switch between neighboring bit widths.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_run_bit_information_ladder (z : ℝ) (hz : z ∈ Set.Ioo 0 1) :
    let P := fun k : ℕ => ∑' n : ℕ,∑ j∈range k,(1-z)*z^(2*k*n+k+j)
    let p := fun (k : ℕ) (t : ℝ) => z^k*exp ((k:ℝ)*t)/(1+z^k*exp ((k:ℝ)*t))
    let J := fun k => (deriv (p k) 0)^2/(p k 0*(1-p k 0))
    let H := fun k : ℕ => z^k+1/z^k; let C := 2+2*sqrt 3
    (∀ k : ℕ,0<k → P k=p k 0 ∧ J k=(k:ℝ)^2*z^k/(1+z^k)^2 ∧
      (J k≤J (2*k) ↔ H k≤C) ∧ (J k=J (2*k) ↔ H k=C)) ∧
      ∀ k j : ℕ,0<k → k<j → J (2*k)≤J k → J (2*j)<J j := by
  intro P p J H C
  have zp := hz.1; have zu := hz.2
  have tail k : (∑ j∈range k,(1-z)*z^j)=1-z^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
  have mass k (kp : 0<k) : P k=p k 0 := by
    let y := z^k; have yp : 0<y := pow_pos zp _; have yu : y<1 := pow_lt_one₀ zp.le zu kp.ne'
    have row n : (∑ j∈range k,(1-z)*z^(2*k*n+k+j))=y*(1-y)*(y^2)^n := by
      rw [←tail k]; dsimp only [y]; rw [mul_sum,sum_mul]; apply sum_congr rfl; intro j _
      rw [pow_add,pow_add,pow_mul,show 2*k=k*2 by omega,pow_mul]; ring
    have y₂ : y^2<1 := by nlinarith only [mul_pos (sub_pos.mpr yu) (by linarith only [yp] : 0<1+y)]
    dsimp only [P]; simp_rw [row]; rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg _) y₂]
    dsimp only [p]; rw [mul_zero,exp_zero,mul_one]; change _=y/(1+y)
    rw [show 1-y^2=(1-y)*(1+y) by ring]; field_simp [(sub_pos.mpr yu).ne']
  have info k : J k=(k:ℝ)^2*z^k/(1+z^k)^2 := by
    let y := z^k; have yp : 0<y := pow_pos zp _; let F := fun t : ℝ => y*exp ((k:ℝ)*t)
    have df : HasDerivAt F (y*k) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul (k:ℝ)).exp.const_mul y) using 1 <;> simp [F]
    have f₀ : F 0=y := by simp [F]
    have deriv₀ : deriv (p k) 0=y*k/(1+y)^2 := by
      change deriv (F/(fun t => 1+F t)) 0=_
      rw [(df.div (df.const_add 1) (by rw [f₀]; positivity)).deriv,f₀]; ring
    dsimp only [J]; rw [deriv₀]; dsimp only [p]; rw [mul_zero,exp_zero,mul_one]
    change _= (k:ℝ)^2*y/(1+y)^2; have d : 1-y/(1+y)=1/(1+y) := by field_simp; ring
    rw [d]; field_simp; ring
  have rt := sq_sqrt (by norm_num : (0:ℝ)≤3); have rp := sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have test k (kp : 0<k) : (J k≤J (2*k) ↔ H k≤C) ∧ (J k=J (2*k) ↔ H k=C) := by
    let y := z^k; have yp : 0<y := pow_pos zp _; have kr : 0<(k:ℝ) := by exact_mod_cast kp
    have hh : 2≤H k := by change 2≤y+1/y; field_simp; nlinarith only [sq_nonneg (y-1)]
    let A := H k-2+2*sqrt 3; have ap : 0<A := by dsimp only [A]; linarith only [hh,rp]
    let B := y^3*(k:ℝ)^2/((1+y)^2*(1+y^2)^2); have bp : 0<B := by dsimp only [B]; positivity
    have gap : J (2*k)-J k=B*A*(C-H k) := by
      rw [info,info,show 2*k=k*2 by omega,pow_mul]; push_cast; change (↑k*2)^2*y^2/(1+y^2)^2-_= _
      dsimp only [B,A,C,H]
      change _=y^3*(k:ℝ)^2/((1+y)^2*(1+y^2)^2)*(y+1/y-2+2*sqrt 3)*(2+2*sqrt 3-(y+1/y))
      change (↑k*2)^2*y^2/(1+y^2)^2-(k:ℝ)^2*y/(1+y)^2=_; field_simp; ring_nf; rw [rt]; ring
    constructor
    · rw [←sub_nonneg (a:=J (2*k)) (b:=J k),gap,
        mul_nonneg_iff_of_pos_left (mul_pos bp ap),sub_nonneg]
    · rw [eq_comm (a:=J k),←sub_eq_zero,gap,mul_eq_zero,
        or_iff_right (mul_pos bp ap).ne',sub_eq_zero,eq_comm]
  refine ⟨fun k hk => ⟨mass k hk,info k,(test k hk).1,(test k hk).2⟩,?_⟩
  intro k j kp kj before; have y : 0<z^j := pow_pos zp _
  have x : z^k<1 := pow_lt_one₀ zp.le zu kp.ne'
  have xy : z^j<z^k := pow_lt_pow_right_of_lt_one₀ zp zu kj
  have h : H k<H j := by
    dsimp only [H]; field_simp
    nlinarith only [mul_pos (sub_pos.mpr xy)
      (show 0<1-z^k*z^j by
        nlinarith only [x,xy,mul_pos (pow_pos zp k) (sub_pos.mpr (xy.trans x))])]
  apply lt_of_not_ge; intro z'; have t := (test j (kp.trans kj)).1.mp z'
  have v : H k<C := h.trans_le t; have vk := (test k kp).1.mpr v.le
  exact v.ne ((test k kp).2.mp (le_antisymm vk before))

end InformationTheory
