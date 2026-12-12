/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Clearing the denominators of a polynomial after rational substitution -/

@[expose] public section

namespace MvPolynomial

/-- Over a field, substitute `n i / d i` (polynomial numerator and denominator) for each variable
of a polynomial `p`. There are polynomials `a, b` in the remaining variables, independent of
the evaluation point `x`, such that whenever every `d i` evaluates nonzero, so does `b`, and the
substitution evaluates to `a(x)/b(x)`. No finiteness of the ambient variable types is required.

Sources: Feliu and Wiuf, SIAM J. Appl. Math. 72 (2012), §9, removal of denominators,
https://doi.org/10.1137/110847305; field-general version derived here. -/
theorem exists_fraction_after_substitution {K σ τ : Type*} [Field K]
    (n d : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    ∃ a b : MvPolynomial τ K, ∀ x : τ → K, (∀ i, eval x (d i) ≠ 0) →
      eval x b ≠ 0 ∧ eval (fun i => eval x (n i) / eval x (d i)) p = eval x a / eval x b := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, e, hce⟩ := hq
    refine ⟨a * e + c * b, b * e, fun x hx => ?_⟩
    obtain ⟨hb, h₁⟩ := hab x hx
    obtain ⟨he, h₂⟩ := hce x hx
    simp only [eval_mul, eval_add, h₁, h₂]
    exact ⟨mul_ne_zero hb he, by field_simp; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hab⟩ := hp
    refine ⟨a * n i, b * d i, fun x hx => ?_⟩
    obtain ⟨hb, he⟩ := hab x hx
    simp only [eval_mul, eval_X, he]
    exact ⟨mul_ne_zero hb (hx i), div_mul_div_comm ..⟩

end MvPolynomial
