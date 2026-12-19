/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Decimated return data for a four-residue walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36; §2.4.3, spectral modes, pp. 38–39. Vadhan represents walks by
transition matrices and studies spectral modes. This five-lag inverse for a directed circulant
walk is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourCycleDecimatedReturnSigns

/-- **Centered return traces on the four-cycle at lags two, four and six.**
For increment masses $(a,b,c,d)$ in cyclic order, set $r=a-b+c-d$, $x=a-c$ and
$y=b-d$. The modes other than one are $r,x+iy,x-iy$. Four times the home return
minus one sums their powers. At the even lags these are power sums of the three
squared modes, one real and two complex conjugates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36; §2.4.3, spectral modes, pp. 38–39. Vadhan discusses matrix
powers and spectral modes for walks. The real formulas here specialize the circulant four-residue
model and select three even measurement lags. -/
def evenReads (r x y : ℝ) :=
  let a := r^2; let b := x^2-y^2; let c := 2*x*y
  (a+2*b,a^2+2*(b^2-c^2),a^3+2*(b^3-3*b*c^2))

private theorem roots (a b c A B C : ℝ) (nz : c ≠ 0)
    (one : a + 2 * b = A + 2 * B)
    (two : a ^ 2 + 2 * (b ^ 2 - c ^ 2) = A ^ 2 + 2 * (B ^ 2 - C ^ 2))
    (three : a ^ 3 + 2 * (b ^ 3 - 3 * b * c ^ 2) = A ^ 3 + 2 * (B ^ 3 - 3 * B * C ^ 2)) :
    a = A ∧ b = B ∧ c ^ 2 = C ^ 2 := by
  let f := fun s t u z : ℝ ↦ 6*z^3-6*s*z^2+3*(s^2-t)*z-(s^3-3*s*t+2*u)
  have fact (l m n z : ℝ) : f (l+2*m) (l^2+2*(m^2-n^2)) (l^3+2*(m^3-3*m*n^2)) z=
      6*(z-l)*((z-m)^2+n^2) := by dsimp [f]; ring
  have h := fact a b c A; rw [one,two,three,fact] at h
  have positive : 0<(A-b)^2+c^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero nz)
  have e : a=A := by
    have zero : (A-a)*((A-b)^2+c^2)=0 := by linear_combination -h/6
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right positive.ne')).symm
  subst A; have eq : b=B := by linarith only [one]
  subst B
  exact ⟨rfl,rfl,by linear_combination -two/2⟩

/-- **Two odd returns recover the signs lost by decimating four-cycle traces.**
Assume the reference conjugate mode has both components nonzero. Adding the
one- and three-step home returns to the three even traces identifies the real
mode and the real part of the complex mode, with only reversal $y\mapsto-y$
invisible. The numerical example has positive increment masses in both fits:
its one-step trace and all three even readings agree, yet its third traces differ.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36; §2.4.3, spectral modes, pp. 38–39. Vadhan relates walk powers to
return probabilities. The cancellation at the first odd lag and its resolution at the next odd
lag are derived here. -/
theorem identify (r x y R X Y : ℝ) (live : x ≠ 0 ∧ y ≠ 0) :
    ((evenReads r x y=evenReads R X Y ∧ r+2*x=R+2*X ∧
      r^3+2*(x^3-3*x*y^2)=R^3+2*(X^3-3*X*Y^2)) ↔ r=R ∧ x=X ∧ (y=Y ∨ y= -Y)) ∧
      (let u : ℝ := 1/8; let v : ℝ := 1/8; let t := -2*u
       evenReads t u v=evenReads (-t) (-u) v ∧ t+2*u= -t+2*(-u) ∧
         t^3+2*(u^3-3*u*v^2)≠(-t)^3+2*((-u)^3-3*(-u)*v^2)) := by
  constructor
  · constructor
    · rintro ⟨ev,one,three⟩
      obtain ⟨rr,sub,prod⟩ := roots _ _ _ _ _ _
        (mul_ne_zero (mul_ne_zero (by norm_num) live.1) live.2)
        (congrArg Prod.fst ev)
        (congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) ev)
        (congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) ev)
      change r^2=R^2 at rr; change x^2-y^2=X^2-Y^2 at sub; change (2*x*y)^2=(2*X*Y)^2 at prod
      have plus : (x^2+y^2)^2=(X^2+Y^2)^2 := by linear_combination (x^2-y^2+X^2-Y^2)*sub+prod
      have eq := (pow_left_inj₀ (add_nonneg (sq_nonneg x) (sq_nonneg y))
        (add_nonneg (sq_nonneg X) (sq_nonneg Y)) (by decide : 2≠0)).mp plus
      have xx : x^2=X^2 := by linarith only [eq,sub]
      have yy : y^2=Y^2 := by linarith only [eq,sub]
      have same : x=X := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp xx with s|s
        · exact s
        · by_contra ne; have opp := sq_eq_sq_iff_eq_or_eq_neg.mp rr
          rcases opp with e|e
          · exact ne (by linarith only [one,e])
          · have z : r= -2*x := by linarith only [one,e,s]
            rw [←yy,show R= -r by linarith only [e],show X= -x by linarith only [s],z] at three
            have zero : x*(x^2+y^2)=0 := by linear_combination -three/12
            exact mul_ne_zero live.1
              (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero live.1) (sq_nonneg _)).ne' zero
      exact ⟨by linarith only [one,same],same,sq_eq_sq_iff_eq_or_eq_neg.mp yy⟩
    · rintro ⟨rfl,rfl,rfl|s⟩ <;> first | exact ⟨rfl,rfl,rfl⟩ | (rw [s]; norm_num [evenReads])
  · norm_num [evenReads]

end MathlibExt.Probability.FourCycleDecimatedReturnSigns
