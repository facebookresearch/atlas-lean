/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourPositiveYonedaProducts

/-!
**All natural degrees of the original residue Yoneda product.**

Let $R=\mathbb Z/4$ and $k=\mathbb Z/2$. The original class family
$c_n(x)$ is $[\operatorname{coeff}(x)]$ in degree zero and the original
periodic representative in positive degree. The earned positive product and
the native degree-zero unit/zero laws give
$c_p(x)\circledast c_q(y)=c_n(xy)$ for every explicit $p+q=n$.

All original unit products are nonzero, including degree zero. The
declaration uses the original all-degree family rather than a replacement
Ext model or an expected product comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourPositiveYoneda

/-- **The original all-degree unit family is the actual self-extension power family.**

For every $n\ge0$, the original class $c_n(1)$ is the actual native
power $\sigma^n$, including the original identity in degree zero.

Source: derived here.
-/
theorem allDegreeClass_one_eq_selfPower (n : ℕ) : allDegreeClass n 1 = selfPower n := by
  cases n with
  | zero => simp only [allDegreeClass, coefficient_one, selfPower, Ext.degreeOneYonedaPower]
  | succ n => exact (selfPower_eq_positiveClass_one n).symm

/-- **The original all-degree zero coefficient always represents zero.**

For every $n\ge0$, $c_n(0)=0$ in the original native Ext group.

Source: derived here.
-/
theorem allDegreeClass_zero (n : ℕ) : allDegreeClass n 0 = 0 := by
  cases n with
  | zero => simp only [allDegreeClass, coefficient_zero, Ext.mk₀_zero]
  | succ n => exact positiveClass_zero n

/-- **The original all-degree family has its actual coefficient product.**

For all natural $p,q,n$, an explicit $p+q=n$ and original $x,y\in k$,
the native product of $c_p(x)$ and $c_q(y)$ is $c_n(xy)$.
The actual self-extension powers supply the unit case in every degree.

Source: derived here.
-/
theorem allDegreeClass_comp (p q n : ℕ) (h : p + q = n) (x y : k) :
    (allDegreeClass p x).comp (allDegreeClass q y) h = allDegreeClass n (x * y) := by
  rcases (show ∀ x : k, x = 0 ∨ x = 1 from by decide) x with rfl | rfl
  · simp only [allDegreeClass_zero, Ext.zero_comp, zero_mul]
  · rcases (show ∀ y : k, y = 0 ∨ y = 1 from by decide) y with rfl | rfl
    · simp only [allDegreeClass_zero, Ext.comp_zero, mul_zero]
    · simpa only [one_mul, allDegreeClass_one_eq_selfPower] using
        Ext.degreeOneYonedaPower_comp_of_add selfClass p q n h

/-- **Every original all-degree unit product is nonzero.**

For an explicit $p+q=n$, the native product of the original unit classes
is detected by the original nonzero degree-$n$ class.

Source: derived here.
-/
theorem allDegreeClass_unit_product_nonzero (p q n : ℕ) (h : p + q = n) :
    (allDegreeClass p 1).comp (allDegreeClass q 1) h ≠ 0 := by
  rw [allDegreeClass_comp, one_mul]
  exact allDegreeClass_one_ne_zero n

/-- **The original degree-zero unit is the left unit for all periodic classes.**

For every $n\ge0$ and original $x\in k$, $c_0(1)\circledast c_n(x)=c_n(x)$.

Source: derived here.
-/
theorem allDegreeClass_zero_left_unit (n : ℕ) (x : k) :
    (allDegreeClass 0 1).comp (allDegreeClass n x) (zero_add n) = allDegreeClass n x := by
  rw [allDegreeClass_comp, one_mul]

/-- **The original degree-zero unit is the right unit for all periodic classes.**

For every $n\ge0$ and original $x\in k$, $c_n(x)\circledast c_0(1)=c_n(x)$.

Source: derived here.
-/
theorem allDegreeClass_zero_right_unit (n : ℕ) (x : k) :
    (allDegreeClass n x).comp (allDegreeClass 0 1) (add_zero n) = allDegreeClass n x := by
  rw [allDegreeClass_comp, mul_one]

end MathlibExtTest.ZModFourPositiveYoneda
