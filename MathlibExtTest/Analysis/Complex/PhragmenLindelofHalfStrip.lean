/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PhragmenLindelofHalfStrip

@[expose] public section

open Complex

-- The upper half-strip statement for a complex-valued function.
example {a b T M : ℝ} {f : ℂ → ℂ} (hab : a < b)
    (hd : DiffContOnCl ℂ f {w | a < w.re ∧ w.re < b ∧ T < w.im})
    (hgr : ∃ c < Real.pi / (b - a), ∃ B, ∀ w : ℂ, a < w.re → w.re < b → T < w.im →
      ‖f w‖ ≤ Real.exp (B * Real.exp (c * w.im)))
    (ha : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖f w‖ ≤ M)
    (hb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖f w‖ ≤ M)
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → T ≤ w.im → ‖f w‖ ≤ M :=
  PhragmenLindelof.upper_vertical_half_strip hab hd hgr ha hb hT

-- The lower half-strip statement for a complex-valued function.
example {a b T M : ℝ} {f : ℂ → ℂ} (hab : a < b)
    (hd : DiffContOnCl ℂ f {w | a < w.re ∧ w.re < b ∧ w.im < -T})
    (hgr : ∃ c < Real.pi / (b - a), ∃ B, ∀ w : ℂ, a < w.re → w.re < b → w.im < -T →
      ‖f w‖ ≤ Real.exp (B * Real.exp (c * -w.im)))
    (ha : ∀ w : ℂ, w.re = a → w.im ≤ -T → ‖f w‖ ≤ M)
    (hb : ∀ w : ℂ, w.re = b → w.im ≤ -T → ‖f w‖ ≤ M)
    (hT : ∀ w : ℂ, w.im = -T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w.im ≤ -T → ‖f w‖ ≤ M :=
  PhragmenLindelof.lower_vertical_half_strip hab hd hgr ha hb hT

-- The growth rate may be negative: here `c = -1` and `B = 0`, for the half-strip
-- `0 < re w < 1`, `0 < im w`, with a function bounded by `1` on the boundary.
example {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im})
    (hf : ∀ w : ℂ, ‖f w‖ ≤ 1) (w : ℂ) (h₀ : 0 ≤ w.re) (h₁ : w.re ≤ 1) (hT : 0 ≤ w.im) :
    ‖f w‖ ≤ 1 :=
  PhragmenLindelof.upper_vertical_half_strip zero_lt_one hd
    ⟨-1, by rw [sub_zero, div_one]; linarith [Real.pi_pos], 0, fun w _ _ _ => by simpa using hf w⟩
    (fun w _ _ => hf w) (fun w _ _ => hf w) (fun w _ _ _ => hf w) w h₀ h₁ hT
