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
# Four-tick clock with two spectral notches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan uses eigenmodes to analyze symmetric walk matrices. The
prescribed-mean clock family and its switching feasibility bound are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourTickSpectralNotchWindow

/-- **Unnormalized weights of a clock with two spectral notches.** The five entries
are coefficients of $(x+a)(x+b)(x+t(x-1)^2)$. Their total does not depend on $t$.
For a walk eigenmode with eigenvalue $z$, mixing the first five time points evaluates
the normalized polynomial at $z$, including time zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan analyzes walks using their spectral modes. The four-tick
clock with this pair of spectral zeros is defined here. -/
def weights (a b t : ℝ) : Fin 5 → ℝ := ![a*b*t,a*b+(a+b-2*a*b)*t,
  a+b+(1+a*b-2*(a+b))*t,1+(a+b-2)*t,t]

/-- **Two signed spectral zeros and a fixed mean leave one bounded clock parameter.**
Take distinct $a,b$ strictly between zero and one. Require mean time
$1+1/(1+a)+1/(1+b)$ and zero response at $-a,-b$. For the parameter set by the
four-tick probability, the five weights and all feasibility inequalities are forced.
The three-tick bin can be taken all the way to zero precisely when the square of
$a+b$ is at most $1+ab$; otherwise the two-tick bin rules out that endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan studies eigenvalues of walk matrices. The mean-constrained
notch clock and its active-bin transition are derived here. -/
theorem window (a b : ℝ) (p : Fin 5 → ℝ) (levels : 0 < a ∧ a < b ∧ b < 1) :
    let D := (1+a)*(1+b); let t := D*p 4
    let atZ := fun z : ℝ ↦ p 0+p 1*z+p 2*z^2+p 3*z^3+p 4*z^4
    let good := fun u : ℝ ↦ 0≤u ∧ (2-a-b)*u≤1 ∧ (2*(a+b)-1-a*b)*u≤a+b
    (((∀ i,0≤p i) ∧ atZ 1=1 ∧ D*(p 1+2*p 2+3*p 3+4*p 4)=a*b+2*(a+b)+3 ∧
      atZ (-a)=0 ∧ atZ (-b)=0) ↔ good t ∧ ∀ i,D*p i=weights a b t i) ∧
      (good (1/(2-a-b)) ↔ (a+b)^2≤1+a*b) := by
  intro D t atZ good; obtain ⟨pa,ab,lb⟩ := levels; have pb := pa.trans ab; have la := ab.trans lb
  have pos : 0<D := by dsimp [D]; positivity
  have mid : 0<a+b-2*a*b := by
    nlinarith only [mul_pos pa (sub_pos.mpr lb),mul_pos pb (sub_pos.mpr la)]
  constructor
  · constructor
    · rintro ⟨non,total,mean,ha,hb⟩; let e := fun i ↦ D*p i-weights a b t i
      have top : e 4=0 := by simp [e,t,weights]
      have mass : e 0+e 1+e 2+e 3=0 := by
        dsimp [e,weights,t,D,atZ] at *; linear_combination (1+a)*(1+b)*total
      have deriv : e 1+2*e 2+3*e 3=0 := by dsimp [e,weights,t]; linear_combination mean
      have root z (hz : z= -a ∨ z= -b) : e 2+(2+z)*e 3=0 := by
        have nz : (z-1)^2≠0 := by rcases hz with rfl|rfl <;> apply pow_ne_zero <;> linarith
        apply mul_right_cancel₀ nz
        have f : e 0+e 1*z+e 2*z^2+e 3*z^3=0 := by
          rcases hz with rfl|rfl <;> dsimp [atZ,e,t,weights,D] at * <;>
            first | linear_combination (1+a)*(1+b)*ha | linear_combination (1+a)*(1+b)*hb
        linear_combination f-mass-(z-1)*deriv
      have u := root (-a) (.inl rfl); have v := root (-b) (.inr rfl)
      have last : e 3=0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr ab.ne'); linear_combination u-v
      have m : e 2=0 := by rw [last,mul_zero,add_zero] at u; exact u
      have l : e 1=0 := by linarith only [deriv,last,m]
      have j : e 0=0 := by linarith only [mass,l,m,last]
      have all i : D*p i=weights a b t i := by
        apply sub_eq_zero.mp; change e i=0; fin_cases i
        · exact j
        · exact l
        · exact m
        · exact last
        · exact top
      have n i : 0≤weights a b t i := (all i) ▸ mul_nonneg pos.le (non i)
      have m2 := n 2; have m3 := n 3; have m4 := n 4; dsimp [weights] at m2 m3 m4
      exact ⟨⟨m4,by linarith,by linarith⟩,all⟩
    · rintro ⟨⟨pT,lo,hi⟩,all⟩
      have e0 := all 0; have e1 := all 1; have e2 := all 2; have e3 := all 3; have e4 := all 4
      dsimp only [weights] at e0 e1 e2 e3 e4; dsimp at e0 e1 e2 e3 e4
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro i; apply nonneg_of_mul_nonneg_right _ pos; rw [all]; fin_cases i <;> dsimp [weights]
        · positivity
        · exact add_nonneg (mul_nonneg pa.le pb.le) (mul_nonneg mid.le pT)
        · linarith
        · linarith
        · exact pT
      · apply mul_left_cancel₀ pos.ne'; dsimp [atZ]
        have norm : D=(1+a)*(1+b) := rfl
        linear_combination e0+e1+e2+e3+e4-norm
      · linear_combination e1+2*e2+3*e3+4*e4
      · apply mul_left_cancel₀ pos.ne'; dsimp [atZ]; linear_combination e0-a*e1+a^2*e2-a^3*e3+a^4*e4
      · apply mul_left_cancel₀ pos.ne'; dsimp [atZ]; linear_combination e0-b*e1+b^2*e2-b^3*e3+b^4*e4
  · have h : 0<2-a-b := by linarith
    dsimp only [good]; constructor
    · rintro ⟨_,_,k⟩; rw [one_div,←div_eq_mul_inv] at k
      have z := (div_le_iff₀ h).mp k; nlinarith only [z]
    · intro k; refine ⟨by positivity,?_,?_⟩
      · rw [one_div,mul_inv_cancel₀ h.ne']
      · rw [one_div,←div_eq_mul_inv]; apply (div_le_iff₀ h).mpr; nlinarith only [k]

end MathlibExt.Probability.FourTickSpectralNotchWindow
