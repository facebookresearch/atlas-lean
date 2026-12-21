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
# Blind strides of cubic increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by point values. The two unknown
shifts and six increment readings are the model proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlindCubicIncrementStrides

/-- **Three cubic increments with one hidden signed stride.** For real $a,b,c,h$, put
$f(x)=ax^3+bx^2+cx$. The reader subtracts the value of $f$ at each base point from its value
at the translate by $h$; the base points are zero, one, and minus one, in that order. A
vertical offset cancels in this report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by their values. This
three-increment reader is defined here. -/
def readout (a b c h : ℝ) : ℝ × ℝ × ℝ :=
  let f := fun x ↦ a*x^3+b*x^2+c*x
  (f h-f 0,f (1+h)-f 1,f (-1+h)-f (-1))

/-- **Two blind strides and an anchor identify an unnormalized cubic.** Let $a,b,c,d,h,k$ and
$A,B,C,D,H,K$ be real numbers with $a\ne0$, $h\ne0$, $k\ne0$ and $h\ne k$. The real cubic
$ax^3+bx^2+cx+d$ is observed at the two strides $h,k$, and the real candidate $Ax^3+Bx^2+Cx+D$ at
the real strides $H,K$, via three increments per stride. Equality of the two ordered readouts and of
the values at zero is equivalent to equality of the four coefficients and both signed strides,
without any a priori lower bound on the candidate's degree or strides.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines a polynomial evaluation code. The blind-stride
inverse for cubic increment observations is proved here. -/
theorem identify (a b c d h k A B C D H K : ℝ) (pa : a ≠ 0) (ph : h ≠ 0)
    (pk : k ≠ 0) (sep : h ≠ k) :
    (readout a b c h=readout A B C H ∧ readout a b c k=readout A B C K ∧ d=D) ↔
      a=A ∧ b=B ∧ c=C ∧ d=D ∧ h=H ∧ k=K := by
  have invariant (t T : ℝ) (obs : readout a b c t=readout A B C T) :
      a*t=A*T ∧ (3*a*t+2*b)*t=(3*A*T+2*B)*T ∧
        a*t^3+b*t^2+c*t=A*T^3+B*T^2+C*T := by
    simp only [readout,Prod.mk.injEq] at obs; obtain ⟨z,p,m⟩ := obs
    exact ⟨by linear_combination (p+m-2*z)/6,by linear_combination (p-m)/2,by linear_combination z⟩
  constructor
  · rintro ⟨r,s,off⟩; obtain ⟨e,f,g⟩ := invariant h H r; obtain ⟨u,v,_⟩ := invariant k K s
    have rel (t T : ℝ) (pt : t≠0) (z : a*t=A*T)
        (w : (3*a*t+2*b)*t=(3*A*T+2*B)*T) : A*(3*a*t+2*b)=a*(3*A*T+2*B) := by
      apply mul_right_cancel₀ pt; linear_combination A*w-(3*A*T+2*B)*z
    have r1 := rel h H ph e f; have r2 := rel k K pk u v
    rw [mul_assoc 3 A H,← e] at r1; rw [mul_assoc 3 A K,← u] at r2
    have eq : A=a := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (3:ℝ)≠0) pa)
        (sub_ne_zero.mpr sep)); linear_combination r1-r2
    subst A; have sh := mul_left_cancel₀ pa e; have sk := mul_left_cancel₀ pa u; subst H; subst K
    have bb : b=B := by apply mul_left_cancel₀ pa; linear_combination r1/2
    subst B; have cc : c=C := by apply mul_right_cancel₀ ph; linear_combination g
    exact ⟨rfl,rfl,cc,off,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.InformationTheory.BlindCubicIncrementStrides
