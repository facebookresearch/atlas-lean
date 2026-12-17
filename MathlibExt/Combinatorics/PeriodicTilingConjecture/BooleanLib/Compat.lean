/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.BooleanLib.Basic

/-!
# An equation forcing boolean compatibility

The arithmetic core of Lemma 6.3 of R. Greenfeld and T. Tao, *A counterexample to the periodic
tiling conjecture*, Ann. of Math. 200 (2024), in normalized form.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

namespace BooleanLib

variable {M : ℕ}

/-- Twice an element of `ℤ/2^Mℤ` is even. -/
theorem par_two_mul (hM : 1 ≤ M) (d : ZMod (2 ^ M)) : par hM (2 * d) = 0 := by
  rw [map_mul, map_ofNat]
  exact zero_mul _

/-- **Forcing boolean compatibility** (Lemma 6.3, normalized). Let `M ≥ 2`, and let `s₀ = ℓ`,
`s₁ = ℓ + b`, `s₂ = ℓ + k`, `s₃ = ℓ + k'` with `b, k, k'` odd, all lying in `{0, g, 2d, 2d + g}`
with `g` odd, and `2ℓ + b + k + k' = 2d + g`. Then `b = ± k`. -/
theorem odd_step_eq_or_eq_neg (hM : 2 ≤ M) {s₀ s₁ s₂ s₃ d g : ZMod (2 ^ M)} (hg : Odd g.val)
    (hb : Odd (s₁ - s₀).val) (hk : Odd (s₂ - s₀).val) (hk' : Odd (s₃ - s₀).val)
    (h₀ : s₀ = 0 ∨ s₀ = g ∨ s₀ = 2 * d ∨ s₀ = 2 * d + g)
    (h₁ : s₁ = 0 ∨ s₁ = g ∨ s₁ = 2 * d ∨ s₁ = 2 * d + g)
    (h₂ : s₂ = 0 ∨ s₂ = g ∨ s₂ = 2 * d ∨ s₂ = 2 * d + g)
    (h₃ : s₃ = 0 ∨ s₃ = g ∨ s₃ = 2 * d ∨ s₃ = 2 * d + g)
    (hs : s₁ + s₂ + s₃ - s₀ = 2 * d + g) :
    s₁ - s₀ = s₂ - s₀ ∨ s₁ - s₀ = -(s₂ - s₀) := by
  have hM1 : 1 ≤ M := by omega
  rw [← par_eq_one_iff hM1] at hb hk hk' hg
  have h2g := two_mul_ne_zero_of_odd hM ((par_eq_one_iff hM1 g).1 hg)
  rcases h₀ with rfl | rfl | rfl | rfl <;> rcases h₁ with rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl <;> rcases h₃ with rfl | rfl | rfl | rfl <;>
    simp only [map_sub, map_add, map_zero, par_two_mul, hg] at hb hk hk' <;>
    (try (exfalso; revert hb hk hk'; decide)) <;>
    first
      | (left; rfl)
      | (right; linear_combination hs)
      | (right; linear_combination -hs)
      | (exfalso; exact h2g (by linear_combination hs))
      | (exfalso; exact h2g (by linear_combination -hs))

end BooleanLib

end MathlibExt.Combinatorics.PeriodicTiling
