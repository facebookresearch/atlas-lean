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

/-- **A travel charge selects a shorter separation for paired probes of an unknown circular arc.**
Start uniformly on the unit circle and average the two indicators that the starting point
and the point $s$ turns ahead lie in a fixed arc. The arc has unknown length $0\le p\le1/2$,
and $0\le s\le1/2$. Their joint hit mass is $(p-s)_+$, where $x_+=\max(0,x)$. Charge $c s^2$
per pair, with $c>0$, in variance units. The unique separation minimizing worst variance plus
charge is $t=\min(3/8,1/(4c))$. The worst cost there is $1/4-t/2+c t^2$. In particular a
half-turn is never optimal when travel has a positive price, however small.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a tail question for uniform observations.
Proved here: the priced minimax separation for two random-phase probes of an arc.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem priced_cyclic_arc_probe_gap (c : ℝ) (cp : 0 < c) :
    let t := min (3/8 : ℝ) (1/(4*c)); let J := fun s : ℝ => 1/4-s/2+c*s^2
    let V := fun p s : ℝ => (p+max 0 (p-s))/2-p^2+c*s^2
    t∈Ioo (0:ℝ) (1/2) ∧ V (1/2) t=J t ∧ ∀ s∈Icc (0:ℝ) (1/2),
      (∀ p∈Icc (0:ℝ) (1/2),V p s≤J t) ↔ s=t := by
  intro t J V
  let a := (3/8:ℝ); let u := 1/(4*c)
  have up : 0<u := by dsimp only [u]; positivity
  have tp : 0<t := lt_min (by norm_num) up
  have ta : t≤a := min_le_left _ _; have au : a<1/2 := by norm_num [a]
  have tu : t≤u := min_le_right _ _; have t1 := ta.trans_lt au
  have half s (s1 : s≤1/2) : V (1/2) s=J s := by
    dsimp only [V,J]; rw [max_eq_right (sub_nonneg.mpr s1)]; ring
  have upper p (pi : p∈Icc (0:ℝ) (1/2)) : V p t≤J t := by
    dsimp only [V,J]; rcases le_total p t with l|l
    · rw [max_eq_left (sub_nonpos.mpr l)]; dsimp only [a] at ta
      nlinarith only [sq_nonneg (p-1/4),ta]
    · rw [max_eq_right (sub_nonneg.mpr l)]; nlinarith only [sq_nonneg (p-1/2)]
  have price : 4*c*u=1 := by dsimp only [u]; field_simp
  have curve x : J x-J u=c*(x-u)^2 := by
    dsimp only [J]; linear_combination (x-u)/2*price
  refine ⟨⟨tp,t1⟩,half _ t1.le,?_⟩; intro s si; constructor
  · intro bound; have top := bound (1/2) (by constructor <;> norm_num)
    rw [half _ si.2] at top; rcases le_total u a with l|l
    · have eq : t=u := min_eq_right l; rw [eq] at top ⊢
      by_contra ne; nlinarith only [top,curve s,mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · have eq : t=a := min_eq_left l; rw [eq] at top ⊢
      rcases lt_trichotomy s a with less|same|more
      · have f := curve s; have g := curve a
        have pos := mul_pos (sub_pos.mpr less) (show 0<2*u-s-a by linarith only [l,less])
        nlinarith only [f,g,top,mul_pos cp pos]
      · exact same
      · have v := bound (1/4) (by constructor <;> norm_num); rw [eq] at v
        dsimp only [a] at more v; dsimp only [V,J] at v
        rw [max_eq_left (by linarith only [more])] at v
        nlinarith only [v,mul_pos cp (mul_pos (sub_pos.mpr more)
          (by linarith only [more] : 0<s+3/8))]
  · rintro rfl p pi; exact upper p pi

end InformationTheory
