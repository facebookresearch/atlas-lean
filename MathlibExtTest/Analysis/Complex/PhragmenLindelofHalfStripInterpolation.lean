/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PhragmenLindelofHalfStripInterpolation

@[expose] public section

open Complex Set Filter

-- The upper half-strip statement for a complex-valued function.
example {a b T C M α β : ℝ} {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Ioi T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖f w‖ ≤ C * Real.exp (α * w.im))
    (hb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖f w‖ ≤ C * Real.exp (β * w.im))
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∃ C', ∀ w : ℂ, a ≤ w.re → w.re ≤ b → T ≤ w.im →
      ‖f w‖ ≤ C' * Real.exp ((α + (β - α) * (w.re - a) / (b - a)) * w.im) :=
  PhragmenLindelof.exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip hd hgr ha hb hT

-- The lower half-strip statement for a complex-valued function, with top edge `im w = T`.
example {a b T C M α β : ℝ} {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Iio T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Iio T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → w.im ≤ T → ‖f w‖ ≤ C * Real.exp (α * -w.im))
    (hb : ∀ w : ℂ, w.re = b → w.im ≤ T → ‖f w‖ ≤ C * Real.exp (β * -w.im))
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∃ C', ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w.im ≤ T →
      ‖f w‖ ≤ C' * Real.exp ((α + (β - α) * (w.re - a) / (b - a)) * -w.im) :=
  PhragmenLindelof.exists_norm_le_mul_exp_interp_of_lower_vertical_half_strip hd hgr ha hb hT

-- With equal rates on the two sides, the interior rate is that common rate.
example {a b T C M α : ℝ} {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Ioi T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖f w‖ ≤ C * Real.exp (α * w.im))
    (hb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖f w‖ ≤ C * Real.exp (α * w.im))
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∃ C', ∀ w : ℂ, a ≤ w.re → w.re ≤ b → T ≤ w.im → ‖f w‖ ≤ C' * Real.exp (α * w.im) := by
  obtain ⟨C', hC'⟩ :=
    PhragmenLindelof.exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip hd hgr ha hb hT
  exact ⟨C', fun w h₁ h₂ h₃ => by simpa using hC' w h₁ h₂ h₃⟩
