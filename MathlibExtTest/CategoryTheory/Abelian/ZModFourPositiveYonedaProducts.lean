/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourProjectiveSelfExtension
meta import Lean.Elab.Tactic.Omega

/-!
**Positive-by-positive multiplication of the original periodic Ext classes.**

Let $R=\mathbb Z/4$, $k=\mathbb Z/2$ and let $\chi_n(x)$ be the
original class in $\operatorname{Ext}^{n+1}_R(k,k)$ computed from the
supplied multiplication-by-two periodic resolution. The constructed
self-extension class $\sigma$ has nonzero native powers in every positive
degree. The existing two-element Ext chart identifies
$\sigma^{n+1}=\chi_n(1)$, with no comparison isomorphism supplied as a premise.

Consequently the original positive classes have product
$\chi_p(x)\circledast\chi_q(y)=\chi_{p+q+1}(xy)$ for every natural
$p,q$ and every original residue coefficient $x,y\in k$.
The native degree-one square is nonzero, and products of all original unit
classes remain nonzero.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourPositiveYoneda

/-- **The actual self-extension powers are the original periodic unit classes.**

For every $n\ge0$, the earned nonzero class $\sigma^{n+1}$ has
nonzero coordinate in the original chart
$k\simeq_+\operatorname{Ext}^{n+1}_R(k,k)$; that coordinate must be
the original residue unit.

Source: derived here.
-/
theorem selfPower_eq_positiveClass_one (n : ℕ) : selfPower (n + 1) = positiveClass n 1 := by
  let e := positiveExtEquiv n
  have hnonzero : e.symm (selfPower (n + 1)) ≠ 0 := by
    intro h
    have hp0 : selfPower (n + 1) = 0 :=
      e.symm.injective (by simpa only [map_zero] using h)
    exact selfPower_positive_ne_zero n hp0
  have hone : e.symm (selfPower (n + 1)) = (1 : k) := by
    rcases (show ∀ x : k, x = 0 ∨ x = 1 from by decide) (e.symm (selfPower (n + 1))) with h | h
    · exact False.elim (hnonzero h)
    · exact h
  have hp : selfPower (n + 1) = e (1 : k) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact hone
  simpa only [e, positiveExtEquiv_apply] using hp

/-- **The original periodic unit classes have their actual positive Yoneda product.**

For all $p,q\ge0$, the original product of $\chi_p(1)$ and
$\chi_q(1)$ is $\chi_{p+q+1}(1)$, in degree $p+q+2$.

Source: derived here.
-/
theorem positiveClass_one_comp_one (p q : ℕ) :
    (positiveClass p 1).comp (positiveClass q 1)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) =
      positiveClass (p + q + 1) 1 := by
  have h : (selfPower (p + 1)).comp (selfPower (q + 1))
      (show (p + 1) + (q + 1) = p + q + 2 by omega) = selfPower (p + q + 2) :=
    Ext.degreeOneYonedaPower_comp_of_add selfClass (p + 1) (q + 1) (p + q + 2) (by omega)
  simpa only [selfPower_eq_positiveClass_one] using h

/-- **The original positive-by-positive product multiplies both residue coefficients.**

For every $x,y\in k$ and natural $p,q$, the native product is
$\chi_p(x)\circledast\chi_q(y)=\chi_{p+q+1}(xy)$.
Zero coefficients use native zero-product laws; the original units use the
earned self-extension product formula.

Source: derived here.
-/
theorem positiveClass_comp_positiveClass (p q : ℕ) (x y : k) :
    (positiveClass p x).comp (positiveClass q y)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) =
      positiveClass (p + q + 1) (x * y) := by
  rcases (show ∀ x : k, x = 0 ∨ x = 1 from by decide) x with rfl | rfl
  · simp only [positiveClass_zero, Ext.zero_comp, zero_mul]
  · rcases (show ∀ y : k, y = 0 ∨ y = 1 from by decide) y with rfl | rfl
    · simp only [positiveClass_zero, Ext.comp_zero, mul_zero]
    · simpa only [one_mul] using positiveClass_one_comp_one p q

/-- **The original native degree-one periodic class has nonzero square.**

The original square $\chi_0(1)\circledast\chi_0(1)$ is the
nonzero degree-two class $\chi_1(1)$.

Source: derived here.
-/
theorem original_degree_one_square :
    (positiveClass 0 1).comp (positiveClass 0 1) rfl = positiveClass 1 1 :=
  positiveClass_one_comp_one 0 0

/-- **The actual degree-one square is nonzero.**

For $R=\mathbb Z/4$, its original residue module $k=\mathbb Z/2$ and
$\chi_n(x)\in\operatorname{Ext}^{n+1}_R(k,k)$ from the original periodic
resolution, the native square satisfies
$\chi_0(1)\circledast\chi_0(1)=\chi_1(1)\ne0$ in degree two.

Source: derived here.
-/
theorem original_degree_one_square_nonzero :
    (positiveClass 0 1).comp (positiveClass 0 1) rfl ≠ 0 := by
  rw [original_degree_one_square]
  exact positiveClass_one_ne_zero 1

/-- **Every original positive unit product is nonzero.**

For all natural $p,q$, the native product of the two original periodic
unit classes is detected by the nonzero original class in degree $p+q+2$.

Source: derived here.
-/
theorem all_positive_unit_products_nonzero (p q : ℕ) :
    (positiveClass p 1).comp (positiveClass q 1)
      (show (p + 1) + (q + 1) = p + q + 2 by omega) ≠ 0 := by
  rw [positiveClass_one_comp_one]
  exact positiveClass_one_ne_zero (p + q + 1)

/-- **A zero first coefficient gives the actual zero positive product.**

For all $p,q$ and original $y\in k$, $\chi_p(0)\circledast\chi_q(y)=0$.

Source: derived here.
-/
theorem positive_zero_first (p q : ℕ) (y : k) :
    (positiveClass p 0).comp (positiveClass q y)
      (show (p + 1) + (q + 1) = p + q + 2 by omega) = 0 := by
  simp only [positiveClass_zero, Ext.zero_comp]

/-- **A zero second coefficient gives the actual zero positive product.**

For all $p,q$ and original $x\in k$, $\chi_p(x)\circledast\chi_q(0)=0$.

Source: derived here.
-/
theorem positive_zero_second (p q : ℕ) (x : k) :
    (positiveClass p x).comp (positiveClass q 0)
      (show (p + 1) + (q + 1) = p + q + 2 by omega) = 0 := by
  simp only [positiveClass_zero, Ext.comp_zero]

end MathlibExtTest.ZModFourPositiveYoneda
