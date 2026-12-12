/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Linear differential equations for formal power series

This module proves uniqueness for the first-order linear differential equation
`f' = a * f` over a commutative semiring with unique division by positive natural
numbers. As a consequence over a commutative algebra over the rationals, a series
with constant coefficient one and logarithmic derivative `F'` is the formal
exponential with `F` substituted into it.
-/

@[expose] public section

namespace PowerSeries

/-- **Uniqueness for a first-order linear formal differential equation.** Let $R$ be a
commutative semiring with unique division by positive natural numbers, and let $a$, $f$ and $g$
be formal power series over $R$. If $f' = af$, $g' = ag$ and $f$ and $g$ have the same constant
coefficient, then $f=g$.

Source: introduced here. -/
theorem eq_of_derivative_eq_mul_self {R : Type*} [CommSemiring R] [HasUniqueDiv R]
    {a f g : PowerSeries R} (hf : derivative f = a * f)
    (hg : derivative g = a * g) (h0 : constantCoeff f = constantCoeff g) : f = g := by
  classical
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hp : coeff n (a * f) = coeff n (a * g) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hpn := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have h := congrArg (coeff n) hf
      have h' := congrArg (coeff n) hg
      rw [coeff_derivative] at h h'
      have he : coeff (n + 1) f * (n + 1) = coeff (n + 1) g * (n + 1) :=
        h.trans (hp.trans h'.symm)
      apply nsmul_right_injective (Nat.add_one_ne_zero n)
      simpa only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using he

/-- **The exponential solution of a formal differential equation.** Let $R$ be a
commutative $\mathbb{Q}$-algebra and let $F$ and $A$ be formal power series over $R$.
If $F(0)=0$, $A(0)=1$ and $A'=F'A$, then $A=\exp(F)$, expressed as substitution into
the formal exponential series.

Source: introduced here. -/
theorem eq_subst_exp_of_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    {F A : PowerSeries R} (hF : constantCoeff F = 0) (hA : constantCoeff A = 1)
    (hd : derivative A = derivative F * A) : A = subst F (exp R) := by
  have := HasUniqueDiv.of_module_rat R
  apply eq_of_derivative_eq_mul_self (a := derivative F) hd
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' hF), derivative_exp, mul_comm]
  · rw [hA]
    symm
    exact (constantCoeff_subst_of_constantCoeff_zero hF (exp R)).trans (by simp)

end PowerSeries
