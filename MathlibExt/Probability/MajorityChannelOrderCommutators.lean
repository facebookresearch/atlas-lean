/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Order-of-operations readouts for majority and a bias channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan uses independent majorities to
amplify success. The noncommuting channel measurements, their independent readouts and
centered-channel exception are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MajorityChannelOrderCommutators

/-- **Calibrated differences between the two orders of majority and an affine bias channel.**
In bias coordinates the channel is $x\mapsto bx+c$. Each arm measures majority after
independent channels minus the channel after majority, with its own gain and floor.
The two arms use three and five independent votes, respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan amplifies by independent votes.
These two order discrepancies with separate sensor calibrations are defined here. -/
noncomputable def meter (b c g f j h x : ℝ) :=
  let m := fun z : ℝ ↦ (3*z-z^3)/2
  let n := fun z : ℝ ↦ (15*z-10*z^3+3*z^5)/8
  (f+g*(m (b*x+c)-(b*m x+c)),h+j*(n (b*x+c)-(b*n x+c)))

private def poly (a : Fin 6 → ℝ) (x : ℝ) :=
  a 0+a 1*x+a 2*x^2+a 3*x^3+a 4*x^4+a 5*x^5

private theorem extract (a A : Fin 6 → ℝ)
    (obs : ∀ i : Fin 6, poly a ((i.val : ℝ) / 5) = poly A ((i.val : ℝ) / 5)) : a=A := by
  have u := obs 0; have v := obs 1; have w := obs 2; have x := obs 3; have y := obs 4
  have z := obs 5; norm_num [poly] at u v w x y z
  funext i; fin_cases i
  · exact u
  · change a 1=A 1
    linear_combination -137*u/12+25*v-25*w+50*x/3-25*y/4+z
  · change a 2=A 2
    linear_combination 375*u/8-1925*v/12+2675*w/12-325*x/2+1525*y/24-125*z/12
  · change a 3=A 3
    linear_combination -2125*u/24+8875*v/24-7375*w/12+6125*x/12-5125*y/24+875*z/24
  · change a 4=A 4
    linear_combination 625*u/8-4375*v/12+8125*w/12-625*x+6875*y/24-625*z/12
  · change a 5=A 5
    linear_combination -625*u/24+3125*v/24-3125*w/12+3125*x/12-3125*y/24+625*z/24

/-- **Six common bias settings identify the channel and both independently calibrated arms.**
Use biases $0,1/5,\dots,1$, channel slopes strictly between zero and one, and
positive readout gains. Equal observations determine both affine channel parameters,
both gains and both floors. For the three-vote arm alone two different centered
channels, with slopes $1/2$ and $1/4$, can agree on every real input after rescaling.
The algebra holds without imposing physical endpoint bounds on the intercepts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition and voting, pp. 22–23. Vadhan uses majority in independent
repetition. The six-key inverse for before-versus-after channel readings and the centered cubic
alias are derived here. -/
theorem calibrate (b c g f j h B C G F J H : ℝ)
    (slopes : b ∈ Set.Ioo (0 : ℝ) 1 ∧ B ∈ Set.Ioo (0 : ℝ) 1)
    (gains : 0 < g ∧ 0 < G ∧ 0 < j ∧ 0 < J) :
    ((∀ i : Fin 6,meter b c g f j h ((i.val:ℝ)/5)=meter B C G F J H ((i.val:ℝ)/5)) ↔
      b=B ∧ c=C ∧ g=G ∧ f=F ∧ j=J ∧ h=H) ∧
      ∀ x,(meter (1/2) 0 1 0 1 0 x).1=(meter (1/4) 0 (8/5) 0 1 0 x).1 := by
  refine ⟨⟨?_,?_⟩,by intro x; dsimp [meter]; ring⟩
  · intro obs
    let v := fun b c g f : ℝ ↦ ![f+g*(c-c^3)/2,-3*g*b*c^2/2,-3*g*b^2*c/2,g*(b-b^3)/2,0,0]
    let w := fun b c j h : ℝ ↦ ![h+j*(7*c-10*c^3+3*c^5)/8,j*b*(-30*c^2+15*c^4)/8,
      j*b^2*(-30*c+30*c^3)/8,j*(10*b-10*b^3+30*b^3*c^2)/8,15*j*b^4*c/8,3*j*(b^5-b)/8]
    have expansion b c g f j h x : meter b c g f j h x=(poly (v b c g f) x,poly (w b c j h) x) := by
      apply Prod.ext <;> norm_num [meter,poly,v,w] <;> ring
    simp only [expansion,Prod.mk.injEq] at obs
    have first := extract _ _ (fun i ↦ (obs i).1); have second := extract _ _ (fun i ↦ (obs i).2)
    have p := congrFun first 3; have q := congrFun first 2; have r := congrFun first 1
    have m := congrFun second 3; have t := congrFun second 5
    norm_num [v,w] at p q r m t
    have a : g*b*(1-b^2)=G*B*(1-B^2) := by linear_combination p
    have d : g*b^2*c=G*B^2*C := by linear_combination q/3
    have e : g*b*c^2=G*B*C^2 := by linear_combination r/3
    have z : j*(b^5-b)=J*(B^5-B) := by linear_combination t/3
    have non (x : ℝ) (ok : x∈Set.Ioo (0:ℝ) 1) : 0<x*(1-x^2) :=
      mul_pos ok.1 (by nlinarith only [mul_pos (sub_pos.mpr ok.2) (show 0<1+x by linarith [ok.1])])
    have square : b^2=B^2 := by
      by_cases zero : c=0
      · have cz : C=0 := by
          rw [zero,mul_zero] at d
          exact (mul_eq_zero.mp d.symm).resolve_left
            (mul_pos gains.2.1 (sq_pos_of_pos slopes.2.1)).ne'
        rw [zero,cz] at m
        have s : j*(b*(1-b^2))=J*(B*(1-B^2)) := by linear_combination m/10
        have rel : (1+b^2)*(j*(b*(1-b^2)))=(1+B^2)*(J*(B*(1-B^2))) := by linear_combination -z
        rw [←s] at rel
        exact add_left_cancel (mul_right_cancel₀ (mul_pos gains.2.2.1 (non b slopes.1)).ne' rel)
      · let k := (g*b^2*c)^2+(g*b*(1-b^2))*(g*b*c^2)
        have clean : k=(g*b*c)^2 := by dsimp [k]; ring
        have pos : 0<k := clean ▸
          sq_pos_of_ne_zero (mul_ne_zero (mul_pos gains.1 slopes.1.1).ne' zero)
        apply mul_right_cancel₀ pos.ne'; calc
          b^2*k = (g*b^2*c)^2 := by dsimp only [k]; ring
          _ = (G*B^2*C)^2 := by rw [d]
          _ = B^2*k := by dsimp only [k]; rw [a,d,e]; ring
    obtain rfl := (pow_left_inj₀ slopes.1.1.le slopes.2.1.le (by decide : 2≠0)).mp square
    have gg : g=G := by apply mul_right_cancel₀ (non b slopes.1).ne'; linear_combination a
    subst G; obtain rfl := mul_left_cancel₀ (mul_pos gains.1 (sq_pos_of_pos slopes.1.1)).ne' d
    have nz : b^5-b≠0 := by
      have v := mul_pos (non b slopes.1) (show 0<1+b^2 by positivity)
      nlinarith only [v]
    obtain rfl := mul_right_cancel₀ nz z
    have fl := congrFun first 0; have floor := congrFun second 0; norm_num [v,w] at fl floor
    exact ⟨rfl,rfl,rfl,by linarith only [fl],rfl,by linarith only [floor]⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ _; rfl

end MathlibExt.Probability.MajorityChannelOrderCommutators
