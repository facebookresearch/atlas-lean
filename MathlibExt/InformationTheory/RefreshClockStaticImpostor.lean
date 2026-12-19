/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Contiguous successes cannot distinguish positive refresh from a static two-type clock.**
An unobserved state has success chance $a$ or $b$, with $0<a<b<1$. Between attempts keep
its state with probability $h\in(0,1)$ and otherwise redraw from the stationary mixture.
Denote the probability of $n$ consecutive successes by $S(n)$. A strictly interior static
mixture of two distinct rates, drawn once and held for the entire run, has exactly the same
$S(n)$ at every length. Nevertheless, with one intervening unscored attempt, its two-success
probability is strictly too large. Thus even the entire contiguous record of all-success
probabilities is weaker than adding that one gapped measurement.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.32, p. 181, poses an observation problem for a hidden binary chain.
Proved here: the static clock matching all contiguous runs and the strict gapped separation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem refresh_clock_static_impostor (a b p h : ℝ) (ap : 0 < a) (ab : a < b) (bu : b < 1)
    (pi : p ∈ Ioo (0 : ℝ) 1) (hi : h ∈ Ioo (0 : ℝ) 1) :
    let E := fun v : ℝ × ℝ => p*v.1+(1-p)*v.2
    let T := fun v : ℝ × ℝ => (h*v.1+(1-h)*E v,h*v.2+(1-h)*E v)
    let A := fun v : ℝ × ℝ => (a*(T v).1,b*(T v).2)
    let S := fun n : ℕ => E (A^[n] (1,1))
    let gap := E (a*(T (T (a,b))).1,b*(T (T (a,b))).2)
    ∃ l>0,∃ u∈Ioo l 1,∃ w∈Ioo (0:ℝ) 1,(∀ n : ℕ,S n=w*l^n+(1-w)*u^n) ∧
      gap<w*l^2+(1-w)*u^2 := by
  intro E T A S gap; let m := E (a,b); let n := (1-p)*a+p*b; let tr := m+h*n; let d := h*a*b
  let P := fun t : ℝ => t^2-tr*t+d
  have cont : Continuous P := by dsimp only [P]; fun_prop
  have mu : m<1 := by dsimp only [m,E]; nlinarith only [mul_pos pi.1 (sub_pos.mpr ab),bu]
  have mp : 0<m := add_pos (mul_pos pi.1 ap) (mul_pos (sub_pos.mpr pi.2) (ap.trans ab))
  have at0 : 0<P 0 := by dsimp only [P,d]; simpa using mul_pos (mul_pos hi.1 ap) (ap.trans ab)
  have atm : P m<0 := by
    dsimp only [P,d,m,n,tr,E]; nlinarith only [mul_pos (mul_pos (mul_pos hi.1 pi.1)
      (sub_pos.mpr pi.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr ab.ne))]
  have at1 : 0<P 1 := by
    have rem : 0<n-a*b := by
      dsimp only [n]; nlinarith only [mul_pos pi.1 (sub_pos.mpr ab),mul_pos ap (sub_pos.mpr bu)]
    dsimp only [P,tr,d,m,n,E] at *; nlinarith only [mul_pos (sub_pos.mpr (ab.trans bu))
      (sub_pos.mpr bu),mul_pos (sub_pos.mpr hi.2) rem]
  obtain ⟨l,⟨lo,lm⟩,lz⟩ := intermediate_value_Icc' mp.le cont.continuousOn ⟨atm.le,at0.le⟩
  obtain ⟨u,⟨um,up⟩,uz⟩ := intermediate_value_Icc mu.le cont.continuousOn ⟨atm.le,at1.le⟩
  have lp := lt_of_le_of_ne lo (by rintro rfl; exact at0.ne' lz)
  have ml := lt_of_le_of_ne lm (by rintro rfl; exact atm.ne lz)
  have mm := lt_of_le_of_ne um (by rintro rfl; exact atm.ne uz)
  have uu := lt_of_le_of_ne up (by rintro rfl; exact at1.ne' uz)
  let w := (u-m)/(u-l); have den := sub_pos.mpr (ml.trans mm)
  have wp : 0<w := div_pos (sub_pos.mpr mm) den
  have wu : w<1 := (div_lt_one den).mpr (by linarith only [ml])
  have weight : w*(u-l)=u-m := div_mul_cancel₀ _ den.ne'
  have cycle k : S (k+2)=tr*S (k+1)-d*S k := by
    let v := A^[k] (1,1); dsimp only [S]
    simp only [Function.iterate_succ_apply']; change E (A (A v))=tr*E (A v)-d*E v
    dsimp only [A,T,E,tr,m,n,d]; ring
  have powrec (z : ℝ) (zero : P z=0) k : z^(k+2)=tr*z^(k+1)-d*z^k := by
    dsimp only [P] at zero; simp only [pow_succ]; linear_combination z^k*zero
  have law k : S k=w*l^k+(1-w)*u^k := by
    induction k using Nat.twoStepInduction with
    | zero => dsimp only [S,Function.iterate_zero_apply,E]; ring
    | one => change E (A (1,1))=_; dsimp only [A,T,E,m] at weight ⊢; linear_combination weight
    | more k ih jh => rw [cycle,ih,jh,powrec l lz,powrec u uz]; ring
  refine ⟨l,lp,u,⟨ml.trans mm,uu⟩,w,⟨wp,wu⟩,law,?_⟩
  rw [←law]; change gap<E (A (A (1,1))); dsimp only [gap,E,A,T]
  nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos hi.1 (sub_pos.mpr hi.2)) pi.1)
    (sub_pos.mpr pi.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr ab.ne))]

end InformationTheory
