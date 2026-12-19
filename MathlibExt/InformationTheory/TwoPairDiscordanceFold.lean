/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **Discordance ratios can hide any prescribed multiplicative dose difference.**
One pair of independent bits has reference odds $a,b$, another $c,d$, with $c+d>a+b$.
Multiply all odds by an unknown positive dose $t$. Each pair's discordance is recorded
with the same uncalibrated positive gain, so their ratio $F(t)$ is observable. If the second
pair's harmonic mean of the odds is at least the first pair's, no two different doses have
the same ratio. If the harmonic ordering is reversed, for *every* prescribed multiplier
$k>1$ exactly one positive dose $t$ is indistinguishable from $kt$. The model uses no
known baseline discordance and the reference pairs need not have equal baseline rates.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, poses a channel problem with binary observations.
Proved here: the arithmetic/harmonic ordering criterion for multiplicative aliases of two pairs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_pair_discordance_fold (a b c d : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) (order : a + b < c + d) :
    let F := fun t : ℝ => (a+b)*(1+c*t)*(1+d*t)/((c+d)*(1+a*t)*(1+b*t))
    (a*b/(a+b)≤c*d/(c+d) → ∀ t>0,∀ u>t,F t≠F u) ∧
      (c*d/(c+d)<a*b/(a+b) → ∀ k>1,∃! t,0<t ∧ F t=F (k*t)) := by
  intro F; let A := a+b; let B := a*b; let C := c+d; let D := c*d
  let S := C-A; let M := D-B; let E := A*D-B*C
  have sa : 0<A := add_pos ap bp; have sc : 0<C := add_pos cp dp; have sb : 0<B := mul_pos ap bp
  have sp : 0<S := sub_pos.mpr order
  have id : A*M=E+B*S := by dsimp only [M,E,S]; ring
  have same t (tp : 0<t) u (tu : t<u) : F t=F u ↔ S+M*(t+u)+E*t*u=0 := by
    have up := tp.trans tu; dsimp only [F]; rw [div_eq_div_iff (by positivity) (by positivity)]
    have eq : (a+b)*(1+c*t)*(1+d*t)*((c+d)*(1+a*u)*(1+b*u))-
        (a+b)*(1+c*u)*(1+d*u)*((c+d)*(1+a*t)*(1+b*t))=
        (a+b)*(c+d)*(t-u)*(S+M*(t+u)+E*t*u) := by dsimp only [S,M,E,A,B,C,D]; ring
    rw [←sub_eq_zero,eq,mul_eq_zero,or_iff_right]
    exact mul_ne_zero (mul_pos sa sc).ne' (sub_ne_zero.mpr tu.ne)
  constructor
  · intro rank t tp u tu eq
    have e : 0≤E := by dsimp only [E,A,B,C,D]; exact sub_nonneg.mpr (by
      have h := (div_le_div_iff₀ sa sc).mp rank; linarith only [h])
    have m : 0<M := pos_of_mul_pos_right (id ▸ add_pos_of_nonneg_of_pos e (mul_pos sb sp)) sa.le
    have z := (same _ tp _ tu).mp eq
    nlinarith only [z,sp,mul_pos m (add_pos tp (tp.trans tu)),
      mul_nonneg (mul_nonneg e tp.le) (tp.trans tu).le]
  · intro rank k large; have kp := zero_lt_one.trans large
    have en : E<0 := by
      dsimp only [E,A,B,C,D]; have h := (div_lt_div_iff₀ sc sa).mp rank
      linarith only [h]
    let h := -(E*k); let w := M*(1+k); have hp : 0<h := neg_pos.mpr (mul_neg_of_neg_of_pos en kp)
    let s := Real.sqrt (w^2+4*h*S); have sq : s^2=w^2+4*h*S := Real.sq_sqrt (by positivity)
    have sL : |w|<s := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by
      rw [sq_abs,sq]; nlinarith only [mul_pos hp sp])
    let t := (w+s)/(2*h)
    have tp : 0<t := div_pos (by linarith only [(abs_lt.mp sL).1]) (by positivity)
    have sol : S+w*t-h*t^2=0 := by dsimp only [t]; field_simp; linear_combination -sq
    have rule u (up : 0<u) : F u=F (k*u) ↔ S+w*u-h*u^2=0 := by
      rw [same u up (k*u) (by nlinarith only [mul_pos (sub_pos.mpr large) up])]
      dsimp only [h,w]; ring_nf
    refine ⟨t,⟨tp,(rule _ tp).mpr sol⟩,?_⟩; rintro u ⟨up,fit⟩
    have v := (rule _ up).mp fit; have diff : (u-t)*(S+h*u*t)=0 := by linear_combination u*sol-t*v
    exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right (by positivity))

end InformationTheory
