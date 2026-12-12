/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import MathlibExt.Analysis.Complex.SecondOrderDivDiff

/-!
# The entire complex sinc function

At zero the quotient of sine by its argument is interpreted as the first divided difference of
sine. Its power series is obtained from the sine series by removing one power of the argument.
-/

public section

open Set Filter Function Topology
open scoped Nat

namespace Complex

/-- **The normalized complex sinc function.**
For $z\ne 0$, $\operatorname{sinc}(z)=\sin(z)/z$; its value at $z=0$ is one.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.4,
Exercise 11.4.8, p. 168, defines this function. -/
@[expose] noncomputable def sinc (z : ℂ) : ℂ := if z = 0 then 1 else sin z / z

private theorem sinc_eq_dslope : sinc = dslope sin 0 := by
  funext z
  by_cases hz : z = 0
  · subst z; simp [sinc, dslope_same, deriv_sin]
  · simp [sinc, hz, dslope_of_ne sin hz, slope_def_field]

/-- **The complex sinc function is entire and has an even power series.**
The function is analytic throughout $\mathbb C$. At every complex argument its Maclaurin series
converges to its value, with the expansion
$$\operatorname{sinc}(z)=\sum_{n=0}^{\infty}\frac{(-1)^n z^{2n}}{(2n+1)!}.$$

Source: Analyticity and computation of the series about zero are posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.4, Exercise 11.4.8,
p. 168. The displayed coefficients are computed here. -/
theorem sinc_entire_and_maclaurin : AnalyticOnNhd ℂ sinc univ ∧ ∀ z : ℂ,
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * z ^ (2 * n) / (2 * n + 1)!) (sinc z) := by
  constructor
  · rw [sinc_eq_dslope]
    exact ((differentiableOn_dslope (c := (0 : ℂ)) univ_mem).mpr
      differentiable_sin.differentiableOn).analyticOnNhd isOpen_univ
  · intro z
    by_cases hz : z = 0
    · subst z
      rw [sinc, ite_eq_left rfl]
      refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
      cases n <;> simp
    · rw [sinc, ite_eq_right hz]
      refine ((hasSum_sin z).div_const z).congr_fun fun n => ?_
      rw [pow_succ]
      field_simp

private theorem sinc_derivative_shift (n : ℕ) :
    iteratedDeriv n sinc 0 = iteratedDeriv (n + 1) sin 0 / ((n : ℂ) + 1) := by
  have h := iterate_dslope_self (sinc_entire_and_maclaurin.1 0 (mem_univ _)) n
  have h' := iterate_dslope_self (differentiable_sin.differentiableOn.analyticOnNhd
    isOpen_univ 0 (mem_univ _)) (n + 1)
  rw [iterate_succ_apply] at h'
  rw [sinc_eq_dslope] at h
  change (swap dslope 0)^[n] (dslope sin 0) 0 = _ at h'
  have he := h.symm.trans h'
  rw [← sinc_eq_dslope] at he
  have hfac : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one] at he
  field_simp at he ⊢
  linear_combination he

/-- **Even and odd derivatives of complex sinc at zero.**
The derivative of order $2n$ at zero is $(-1)^n/(2n+1)$, and every derivative of odd order is zero.

Source: Computing the power series is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.4, Exercise 11.4.8,
p. 168. The two formulas for iterated derivatives are derived here. -/
theorem iteratedDeriv_sinc_zero (n : ℕ) :
    iteratedDeriv (2 * n) sinc 0 = (-1 : ℂ) ^ n / (2 * n + 1) ∧
      iteratedDeriv (2 * n + 1) sinc 0 = 0 := by
  constructor
  · rw [sinc_derivative_shift, iteratedDeriv_odd_sin]
    simp
  · rw [sinc_derivative_shift, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, iteratedDeriv_even_sin]
    simp

end Complex
