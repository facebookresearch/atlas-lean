/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **One optional tick restores likelihood-ratio order only in a bounded clock band.**
A three-bin walk moves to either neighboring bin with equal probability, holding instead
of crossing an end. After a prescribed positive number of ticks, add one independent tick
with probability $t$. The two nonconstant modes of a single tick are $1/2$ and $-1/2$.
For mode responses $u,v$ the kernel rows are $(a,b,c),(b,e,b),(c,b,a)$ as below. The two
potentially negative ordered minors are $ae-b^2$ and $b^2-ce$; the others are nonnegative
multiples of $a-c$. Both minors must be nonnegative for the order-two kernel test.
Requiring this at just one and two base ticks suffices for *every* positive base horizon.
The exact clock band is $t^2-8t+4\le0$ and $t^2-16t+12\ge0$. Too much random delay can
therefore destroy order again, even though some strictly interior delays work at all horizons.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.31, p. 181, poses a stationary finite-chain problem.
Proved here: the two-horizon certificate and sharp uniform band for the reflected walk.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reflected_walk_order_clock_band (t : ℝ) (ti : t ∈ Icc (0 : ℝ) 1) :
    let order := fun u v : ℝ => let a := (2+3*u+v)/6; let b := (1-v)/3
      let c := (2-3*u+v)/6; let e := (1+2*v)/3; b^2≤a*e ∧ c*e≤b^2
    let ok := fun n : ℕ => order ((1/2)^n*(1-t/2)) ((-(1/2))^n*(1-3*t/2))
    ((∀ n>0,ok n) ↔ ok 1 ∧ ok 2) ∧ ((∀ n>0,ok n) ↔ t^2-8*t+4≤0 ∧ 0≤t^2-16*t+12) := by
  intro order ok; let U := 1-t/2; let V := 1-3*t/2
  have up : 0<U := by dsimp only [U]; linarith only [ti.2]
  have rule u v : order u v ↔ 0≤u+3*v+2*u*v ∧ 0≤u-3*v+2*u*v := by
    dsimp only [order]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  let band := U≥(3+U)*V ∧ U≥ -(3+U/2)*V
  have at12 : (ok 1 ∧ ok 2) ↔ band := by
    change (order ((1/2)^1*U) ((-(1/2))^1*V) ∧ order ((1/2)^2*U) ((-(1/2))^2*V)) ↔ _
    rw [rule,rule]; dsimp only [band]; constructor
    · rintro ⟨⟨a,_⟩,b,_⟩; constructor <;> linarith only [a,b]
    · rintro ⟨a,b⟩; rcases le_total 0 V with pos|neg <;> refine ⟨⟨?_,?_⟩,?_,?_⟩
      all_goals first | nlinarith only [a,b,pos,mul_nonneg up.le pos,up] |
        nlinarith only [a,b,neg,mul_nonpos_of_nonneg_of_nonpos up.le neg,up]
  have all (h : band) (n : ℕ) (nn : 0<n) : ok n := by
    let w := (1/2:ℝ)^n; have wp : 0<w := pow_pos (by norm_num) _
    have half : w≤1/2 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nn.ne'
      dsimp only [w]; rw [pow_succ]
      nlinarith only [show (1/2:ℝ)^m≤1 from pow_le_one₀ (by norm_num) (by norm_num)]
    obtain ⟨a,b⟩ := h; change order (w*U) ((-(1/2:ℝ))^n*V); rw [rule]
    rcases Nat.even_or_odd n with even|odd
    · rw [even.neg_pow]; change 0≤w*U+3*(w*V)+2*(w*U)*(w*V) ∧ _
      have n2 : 2≤n := by obtain ⟨k,h⟩ := even; omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le n2
      have small : w≤1/4 := by
        dsimp only [w]; rw [hk,pow_add]
        nlinarith only [show (1/2:ℝ)^k≤1 from pow_le_one₀ (by norm_num) (by norm_num)]
      rcases le_total 0 V with pos|neg
      · have lower : 0≤U-3*V := by nlinarith only [a,mul_nonneg up.le pos]
        have uv := mul_nonneg (mul_pos wp up).le (mul_nonneg wp.le pos)
        constructor <;> nlinarith only [mul_nonneg wp.le lower,uv,mul_nonneg wp.le pos]
      · have bound := mul_nonneg (sub_nonneg.mpr small)
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos up.le neg))
        have v : 0≤U+3*V+2*w*U*V := by nlinarith only [b,bound]
        constructor <;> nlinarith only [mul_nonneg wp.le v,mul_nonpos_of_nonneg_of_nonpos wp.le neg]
    · rw [odd.neg_pow]; change 0≤w*U+3*(-w*V)+2*(w*U)*(-w*V) ∧ _
      rcases le_total 0 V with pos|neg
      · have bound := mul_nonneg (sub_nonneg.mpr half) (mul_nonneg up.le pos)
        have v : 0≤U-3*V-2*w*U*V := by nlinarith only [a,bound]
        constructor <;> nlinarith only [mul_nonneg wp.le v,mul_nonneg wp.le pos]
      · have lower : 0≤U+3*V := by nlinarith only [b,mul_nonpos_of_nonneg_of_nonpos up.le neg]
        have uv := mul_nonneg (mul_pos wp up).le
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr wp.le) neg)
        constructor <;> nlinarith only [mul_nonneg wp.le lower,uv,
          mul_nonpos_of_nonneg_of_nonpos wp.le neg]
  have equiv : (∀ n>0,ok n) ↔ ok 1 ∧ ok 2 :=
    ⟨fun h => ⟨h 1 (by decide),h 2 (by decide)⟩,fun h => all (at12.mp h)⟩
  refine ⟨equiv,(equiv.trans at12).trans ?_⟩; dsimp only [band,U,V]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

end InformationTheory
