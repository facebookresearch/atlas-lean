/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Subtracting from the pricing potential at one price

Algorithm 3 (DIMINISH) of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous
pricing* (arXiv:1811.00763v1), defines a new CDF `F̄` by `Ψ(p, F̄) = Ψ(p, F) - ∆` for every price
`p ∈ (0, ū]` (lines 4 and 8), where `Ψ(p, F) = pricingPotential F p` and `0 ≤ ∆ ≤ Ψ(ū, F)`. The
proof of Lemma 38 (Appendix I) uses the solution in closed form,
`F̄(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`.

At a single price `p > 0` with `0 < F(p) ≤ 1` this file shows:

* `pricingPotential_sub_of_le`: if `∆ ≤ Ψ(p, F)`, the closed form has potential `Ψ(p, F) - ∆`.
  Only the upper bound on `∆` is assumed, so for `∆ < 0` the potential increases;
* `mem_Icc_of_le_pricingPotential`: if `0 ≤ ∆ ≤ Ψ(p, F)`, the closed form lies in `[F(p), 1]`, so
  lowering the potential does not lower the value at that price. Lemma 16.2 compares the new and
  old monopoly quantiles at the unchanged monopoly price; this bound is pointwise;
* `eq_div_exp_pricingPotential_sub`: if `∆ ≤ Ψ(p, F)`, the closed form equals
  `p / (e^{Ψ(p, F) - ∆} + p - 1)`.

`pricingPotential_sub_iff` (`JQPotentialUpdate`) is an equivalence: for `p > 1`, `∆ ≥ 0` and old
and new values both in `(0, 1]`, the potential identity holds exactly when the new value is the
closed form. What this file adds: the price may be any `p > 0`, as on `(0, ū]` in Algorithm 3;
the identity needs no assumption on the new value; and the range of the closed form is proved.
At `∆ = Ψ(p, F)` the new value is `1`. Both results are about values at one price: they do not
construct a probability law, and say nothing about left-continuity, limits at `0` and `∞`, or
regularity of `F̄`.
-/

@[expose] public section

open Real

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

variable {F F' : ℝ → ℝ} {p D : ℝ}

/-- The closed form is `p / (e^{Ψ - ∆} + p - 1)` with `Ψ = pricingPotential F p`. -/
private lemma eq_div_exp_of_eq {F F' : ℝ → ℝ} {p D : ℝ} (hp : 0 < p) (hF0 : 0 < F p)
    (hF1 : F p ≤ 1) (hD : D ≤ pricingPotential F p)
    (hF' : F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)))) :
    Real.exp (pricingPotential F p) = 1 + p * ((1 - F p) / F p) ∧
      1 ≤ Real.exp (pricingPotential F p - D) ∧
      F' p = p / (Real.exp (pricingPotential F p - D) + p - 1) := by
  have hodds : 0 ≤ p * ((1 - F p) / F p) := mul_nonneg hp.le (div_nonneg (by linarith) hF0.le)
  have hE : Real.exp (pricingPotential F p) = 1 + p * ((1 - F p) / F p) :=
    Real.exp_log (by linarith)
  have hX : 1 ≤ Real.exp (pricingPotential F p - D) := Real.one_le_exp (by linarith)
  have hden : p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)) =
      F p * (Real.exp (pricingPotential F p - D) + p - 1) := by
    rw [Real.exp_sub, hE, Real.exp_neg]
    have : Real.exp D ≠ 0 := (Real.exp_pos D).ne'
    field_simp
    ring
  refine ⟨hE, hX, ?_⟩
  rw [hF', hden, mul_comm (F p), mul_div_mul_right _ _ hF0.ne']

/-- **The updated value in terms of the potential.** Let `p > 0`, `0 < F(p) ≤ 1` and
`∆ ≤ Ψ(p, F)`, where `Ψ(p, F) = pricingPotential F p`, and let
`F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then
`F'(p) = p / (e^{Ψ(p, F) - ∆} + p - 1)`.

The decrement `∆` may be negative. In DIMINISH, Jin, Lu, Qi, Tang and Xiao subtract a buyer's
assigned nonnegative decrement from its CDF potential for `0 < p ≤ ū`; here the statement is
pointwise, for any price `p > 0` and any function `F`. It evaluates the given closed form; it does
not invert the potential, which need not be injective outside `(0, 1]`, and it does not construct
a probability law.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3, lines 4 and 8 (the potential
identity), and the proof of Lemma 38, Appendix I (its rearrangement). -/
theorem eq_div_exp_pricingPotential_sub (hp : 0 < p) (hF0 : 0 < F p) (hF1 : F p ≤ 1)
    (hD : D ≤ pricingPotential F p)
    (hF' : F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)))) :
    F' p = p / (Real.exp (pricingPotential F p - D) + p - 1) :=
  (eq_div_exp_of_eq hp hF0 hF1 hD hF').2.2

/-- **Subtracting `∆` from the potential at one price.** Let `p > 0`, `0 < F(p) ≤ 1` and
`∆ ≤ Ψ(p, F)`, and let `F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then
`Ψ(p, F') = Ψ(p, F) - ∆`. The sign of `∆` is not restricted: for `∆ < 0` the potential grows.

In DIMINISH, Jin, Lu, Qi, Tang and Xiao subtract a buyer's assigned nonnegative decrement from
its CDF potential for `0 < p ≤ ū`. Here `F` and `F'` can be arbitrary functions; the case `∆ < 0`
is a pointwise extension, not an algorithm step.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3, lines 4 and 8 (the potential
identity), and the proof of Lemma 38, Appendix I (its rearrangement). -/
theorem pricingPotential_sub_of_le (hp : 0 < p) (hF0 : 0 < F p) (hF1 : F p ≤ 1)
    (hD : D ≤ pricingPotential F p)
    (hF' : F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)))) :
    pricingPotential F' p = pricingPotential F p - D := by
  obtain ⟨-, hX, h⟩ := eq_div_exp_of_eq hp hF0 hF1 hD hF'
  have hY : 0 < Real.exp (pricingPotential F p - D) + p - 1 := by linarith
  have : 1 + p * ((1 - F' p) / F' p) = Real.exp (pricingPotential F p - D) := by
    rw [h]
    field_simp
    ring
  rw [pricingPotential, this, Real.log_exp]

/-- **The updated value lies between the original value and one.** Let `p > 0`,
`0 < F(p) ≤ 1` and `0 ≤ ∆ ≤ Ψ(p, F)`, and let
`F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then `F(p) ≤ F'(p) ≤ 1`.

The conclusion can fail outside these assumptions. At `p = 2`, `F(p) = 1/2` (potential `log 3`),
`∆ = -log 2` gives `2/7 < 1/2` and `∆ = log 6` gives `4/3 > 1`; at `p = 1/2`, `F(p) = 1`
(potential `0`), `∆ = log 4` gives `-2`.

Jin, Lu, Qi, Tang and Xiao compare the new and old monopoly quantiles (`q̄ ≤ q`) at the unchanged
monopoly price. This theorem bounds the value at any positive price satisfying its hypotheses;
it does not construct a CDF.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 and Lemma 16.2 (proof in
Appendix F). -/
theorem mem_Icc_of_le_pricingPotential (hp : 0 < p) (hF0 : 0 < F p) (hF1 : F p ≤ 1)
    (hD0 : 0 ≤ D) (hD : D ≤ pricingPotential F p)
    (hF' : F' p = p * F p / (p * Real.exp (-D) + (p - 1) * F p * (1 - Real.exp (-D)))) :
    F p ≤ F' p ∧ F' p ≤ 1 := by
  obtain ⟨hE, hX, h⟩ := eq_div_exp_of_eq hp hF0 hF1 hD hF'
  have hXE : Real.exp (pricingPotential F p - D) ≤ Real.exp (pricingPotential F p) :=
    Real.exp_le_exp.2 (by linarith)
  have hodds : 0 ≤ p * ((1 - F p) / F p) := mul_nonneg hp.le (div_nonneg (by linarith) hF0.le)
  have hFp : F p = p / (Real.exp (pricingPotential F p) + p - 1) := by
    rw [hE, eq_div_iff (by linarith)]
    field_simp
    ring
  rw [h]
  constructor
  · conv_lhs => rw [hFp]
    exact div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]
    linarith

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
