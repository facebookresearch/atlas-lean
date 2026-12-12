/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fin.Tuple.Sort

/-! # Recovering an exponential derivative from three values of its primitive -/

@[expose] public section

namespace Real

/-- Suppose real functions `f` and `g` have derivatives `A exp(a x)` and `B exp(b x)` at
all real `x`, with `A ≠ 0`. If `f` and `g` agree at three distinct real sample times, then
both the amplitudes and the exponents agree. The times need not be given in increasing order.

Sources: Generalization derived here from the Rolle argument in L. Marsh, E. Dufresne,
H. M. Byrne and H. A. Harrington, *Algebra, Geometry and Topology of ERK Kinetics*,
Appendix A.4, Proposition 20, https://doi.org/10.1007/s11538-022-01088-2. -/
theorem exp_derivative_parameters_eq_of_three_values {f g : ℝ → ℝ} {A B a b : ℝ}
    (hA : A ≠ 0) (hf : ∀ x, HasDerivAt f (A * exp (a * x)) x)
    (hg : ∀ x, HasDerivAt g (B * exp (b * x)) x) {t : Fin 3 → ℝ}
    (ht : Function.Injective t) (hs : ∀ i, f (t i) = g (t i)) : A = B ∧ a = b := by
  let s := t ∘ Tuple.sort t
  have hmono : StrictMono s :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
  have hzero (i : Fin 3) : f (s i) - g (s i) = 0 := sub_eq_zero.mpr (hs _)
  have rolle (i j : Fin 3) (hij : i < j) :
      ∃ x ∈ Set.Ioo (s i) (s j), A * exp (a * x) = B * exp (b * x) := by
    have hd (x : ℝ) := (hf x).sub (hg x)
    have hc : Continuous (fun x => f x - g x) := continuous_iff_continuousAt.mpr
      fun x => (hd x).continuousAt
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_zero (hmono hij) hc.continuousOn
      ((hzero i).trans (hzero j).symm) (fun x _ => hd x)
    exact ⟨x, hx, sub_eq_zero.mp he⟩
  obtain ⟨x, hx, hex⟩ := rolle 0 1 (by decide)
  obtain ⟨y, hy, hey⟩ := rolle 1 2 (by decide)
  have hxy : x ≠ y := (hx.2.trans hy.1).ne
  have normalize (z : ℝ) (h : A * exp (a * z) = B * exp (b * z)) :
      A * exp ((a - b) * z) = B := by
    rw [sub_mul, exp_sub, ← mul_div_assoc, h, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have he := exp_injective (mul_left_cancel₀ hA ((normalize x hex).trans (normalize y hey).symm))
  have hab : a = b := sub_eq_zero.mp <| by
    by_contra hn
    exact hxy (mul_left_cancel₀ hn he)
  subst b
  exact ⟨mul_right_cancel₀ (exp_ne_zero _) hex, rfl⟩

end Real
