/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# A lower bound for the Euler factor `G_p(1)` in Oesterlé's construction

* `MetaMathlibExt.oesterle_eulerFactor_norm_div_ge`: for a prime `p` and `|a| ≤ 2√p`, the Euler
  factor `G_p(s) = 1 + a p^{-s} + p^{1-2s}` satisfies
  `|G_p(1)| / (1 + p^{-1}) ≥ 1 - 2√p/(p + 1)`, and `≥ 1 - ⌊2√p⌋/(p + 1)` when `a` is an integer.

`G_p(1) = (p + 1 + a)/p`, so `|G_p(1)|/(1 + p^{-1}) = |p + 1 + a|/(p + 1) ≥ 1 - |a|/(p + 1)`; an
integer `a` with `|a| ≤ 2√p` has `|a| ≤ ⌊2√p⌋`.
-/

@[expose] public section


open Complex

namespace MetaMathlibExt

-- `G_p(1) = (p + 1 + a) / p`.
private lemma eulerFactor_one (p : ℕ) (hp : p ≠ 0) (a : ℂ) :
    (fun s : ℂ => 1 + a * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) 1 = (p + 1 + a) / p := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  simp only
  rw [show (1 : ℂ) - 2 * 1 = -1 by norm_num, cpow_neg_one]
  field_simp
  ring

-- `|G_p(1)| / (1 + p⁻¹) ≥ 1 - |a| / (p + 1)`.
private lemma norm_eulerFactor_div_ge (p : ℕ) (hp : p ≠ 0) (a : ℂ) :
    1 - ‖a‖ / (p + 1) ≤
      ‖(fun s : ℂ => 1 + a * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) 1‖ / (1 + (p : ℝ)⁻¹) := by
  rw [eulerFactor_one p hp a]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h1 : (1 : ℝ) + (p : ℝ)⁻¹ = (p + 1) / p := by field_simp
  rw [h1, norm_div, Complex.norm_natCast]
  have hpp : (0 : ℝ) < p + 1 := by linarith
  rw [div_div_div_cancel_right₀ hp0.ne', le_div_iff₀ hpp]
  have : (p : ℝ) + 1 - ‖a‖ ≤ ‖(p : ℂ) + 1 + a‖ := by
    have := norm_sub_le ((p : ℂ) + 1 + a) a
    have h2 : ‖(p : ℂ) + 1 + a - a‖ = p + 1 := by
      rw [add_sub_cancel_right, show (p : ℂ) + 1 = ((p + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      push_cast; ring
    linarith
  calc (1 - ‖a‖ / (p + 1)) * (p + 1) = p + 1 - ‖a‖ := by field_simp
    _ ≤ _ := this

/-- **Bound for the Euler factor `G_p(1)` in Oesterlé's construction.** Let `p` be a prime, let
`a ∈ ℂ` with `|a| ≤ 2√p`, and let `G_p(s) = 1 + a p^{-s} + p^{1-2s}`. Then
$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{2\sqrt p}{p + 1};$$
if moreover `a` is a rational integer, then
$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}.$$

In Oesterlé's construction `G_p` is the Euler factor, at a prime `p` dividing `d` and prime to `N`,
of `G(s) = L(f ⊗ χ, s) / L(f ⊗ λ, s)` for a normalized weight-two newform `f` of level `N` with
`a = a_p(f)`, and `|a_p(f)| ≤ 2√p` is the Ramanujan–Petersson bound.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §4.1: `G_p(1) = 1 + a_p(f) + p` and
`|G_p(1)| ≥ 1 + p - ⌊2√p⌋`, in his normalization of `G_p(1)`. -/
theorem oesterle_eulerFactor_norm_div_ge (p : ℕ) (hp : p.Prime) :
    (∀ a : ℂ, ‖a‖ ≤ 2 * Real.sqrt p →
      1 - 2 * Real.sqrt p / (p + 1) ≤
        ‖(fun s : ℂ => 1 + a * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) 1‖ / (1 + (p : ℝ)⁻¹)) ∧
    (∀ a : ℤ, |(a : ℝ)| ≤ 2 * Real.sqrt p →
      1 - (⌊2 * Real.sqrt p⌋ : ℝ) / (p + 1) ≤
        ‖(fun s : ℂ => 1 + (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) 1‖ /
          (1 + (p : ℝ)⁻¹)) := by
  have hpp : (0 : ℝ) < p + 1 := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine le_trans ?_ (norm_eulerFactor_div_ge p hp.ne_zero a)
    gcongr
  · refine le_trans ?_ (norm_eulerFactor_div_ge p hp.ne_zero (a : ℂ))
    have : ‖(a : ℂ)‖ ≤ (⌊2 * Real.sqrt p⌋ : ℝ) := by
      rw [Complex.norm_intCast]
      have h := Int.le_floor.2 (show ((|a| : ℤ) : ℝ) ≤ 2 * Real.sqrt p by push_cast; exact ha)
      exact_mod_cast h
    gcongr

end MetaMathlibExt
