/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.ShoupMultiplication

import Mathlib.Tactic.Ring

/-!
# The lazy Cooley–Tukey butterfly

Harvey's modified inverse butterfly takes two representatives in `[0, 4p)` and a twiddle `W`.
It computes representatives of `X + W * Y` and `X - W * Y` in the same redundant range.

The word base `β` need not be a power of two for this arithmetic statement. Division by `β`
extracts the high word of a double-word product, and remainder modulo `β` extracts its low word.
The low-word subtraction uses integer remainder before conversion back to a natural number.

## References

* David Harvey, *Faster arithmetic for number-theoretic transforms*,
  Journal of Symbolic Computation 60 (2014), 113–119, §4, Algorithm 4 and Theorem 3.
  <https://arxiv.org/abs/1205.2926v2>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LazyCooleyTukeyButterfly

/-- The adjusted first input, high quotient word, lazy product residue, and two output words. -/
structure Registers where
  adjustedX : ℕ
  quotient : ℕ
  residue : ℕ
  plus : ℕ
  minus : ℕ
  deriving DecidableEq

/-- Harvey's lazy Cooley–Tukey step with supplied precomputed quotient word `W'`. It first
subtracts `2p` from `X` if needed, then takes the high word of `W' * Y` and subtracts the two low
product words modulo `β`. The outputs add the lazy residue to the adjusted input or subtract it
from that input plus `2p`. -/
def butterfly (β p W W' X Y : ℕ) : Registers :=
  let x := if 2 * p ≤ X then X - 2 * p else X
  let q := W' * Y / β
  let t := (((W : ℤ) * Y % β - (q : ℤ) * p % β) % β).toNat
  ⟨x, q, t, x + t, x + 2 * p - t⟩

/-- **Correctness of the lazy Cooley–Tukey butterfly.** Let `4p < β`, `0 < W < p`, and
`W' = ⌊W * β / p⌋`. On inputs `X, Y < 4p`, the adjusted first input and lazy product residue
lie in `[0, 2p)`. The intermediate words, including the precomputed word, quotient, the two
low product words and the input plus `2p` before subtraction, fit below `β`. All three products
fit below `β²`. Both outputs lie in `[0, 4p)` and are congruent modulo `p` to the original
`X + W * Y` and `X - W * Y`, respectively, with the latter expression taken in the integers.

Source: D. Harvey, *Faster arithmetic for number-theoretic transforms*, §4, Algorithm 4 and
Theorem 3. This is a single arithmetic step; it does not assume primality or a root of unity. -/
theorem butterfly_correct {β p W W' X Y : ℕ} (hpβ : 4 * p < β) (hW₀ : 0 < W)
    (hWp : W < p) (hW' : W' = W * β / p) (hX : X < 4 * p) (hY : Y < 4 * p) :
    let w := butterfly β p W W' X Y
    (0 < W' ∧ W' < β) ∧
      (w.adjustedX < 2 * p ∧ w.quotient < β ∧ w.residue < 2 * p ∧
        (W : ℤ) * Y % β < β ∧ (w.quotient : ℤ) * p % β < β ∧ w.adjustedX + 2 * p < β) ∧
      (W' * Y < β * β ∧ W * Y < β * β ∧ w.quotient * p < β * β) ∧
      (w.plus < 4 * p ∧ 0 < w.minus ∧ w.minus < 4 * p) ∧
      Int.ModEq p (w.plus : ℤ) ((X : ℤ) + W * Y) ∧
      Int.ModEq p (w.minus : ℤ) ((X : ℤ) - W * Y) := by
  let x := if 2 * p ≤ X then X - 2 * p else X
  let q := W' * Y / β
  let r : ℤ := (W : ℤ) * Y - (q : ℤ) * p
  let t := (((W : ℤ) * Y % β - (q : ℤ) * p % β) % β).toNat
  have hβ : 0 < β := by omega
  have hYβ : Y < β := hY.trans hpβ
  have h2pβ : 2 * p < β := by omega
  obtain ⟨hW'₀, hW'β, hqβ, hrmod, hr₀, hrlt, hlt2p, _, hremainder, _⟩ :=
    ShoupMultiplication.quotient_estimate (r := r) h2pβ hW₀ hWp hW' hYβ (rfl : q = _) rfl
  have hrnonneg : 0 ≤ r := by exact_mod_cast hr₀
  have hr2p : r < 2 * (p : ℤ) := by exact_mod_cast hrlt.trans hlt2p
  have ht : (t : ℤ) = r := by
    change (↑((((W : ℤ) * Y % β - (q : ℤ) * p % β) % β).toNat) : ℤ) = r
    rw [← hremainder, Int.toNat_of_nonneg hrnonneg]
  have ht2p : t < 2 * p := by
    rw [← ht] at hr2p
    exact_mod_cast hr2p
  have hx2p : x < 2 * p := by
    dsimp [x]
    split <;> omega
  have hxmod : Int.ModEq p (x : ℤ) (X : ℤ) := by
    dsimp [x]
    split
    · rename_i h
      refine Int.modEq_iff_dvd.2 ⟨2, ?_⟩
      rw [Nat.cast_sub h]
      push_cast
      ring
    · exact Int.ModEq.refl _
  have hx2mod : Int.ModEq p (↑(x + 2 * p : ℕ) : ℤ) (x : ℤ) := by
    refine Int.modEq_iff_dvd.2 ⟨-2, ?_⟩
    push_cast
    ring
  have htmod : Int.ModEq p (t : ℤ) ((W : ℤ) * Y) := ht ▸ hrmod
  have hplus : Int.ModEq p (↑(x + t : ℕ) : ℤ) ((X : ℤ) + W * Y) := by
    simpa only [Nat.cast_add] using hxmod.add htmod
  have hsub : t ≤ x + 2 * p := by omega
  have hminus : Int.ModEq p (↑(x + 2 * p - t : ℕ) : ℤ) ((X : ℤ) - W * Y) := by
    simpa only [Nat.cast_sub hsub] using (hx2mod.trans hxmod).sub htmod
  have hβz : (0 : ℤ) < β := by exact_mod_cast hβ
  have hpword : p < β := by omega
  have hWword : W < β := hWp.trans hpword
  have hAdjustedWord : x + 2 * p < β := by omega
  have hPlusBound : x + t < 4 * p := by omega
  have hMinusPos : 0 < x + 2 * p - t := by omega
  have hMinusBound : x + 2 * p - t < 4 * p := by omega
  dsimp only [butterfly]
  exact ⟨⟨hW'₀, hW'β⟩,
    ⟨hx2p, hqβ, ht2p, Int.emod_lt_of_pos _ hβz, Int.emod_lt_of_pos _ hβz, hAdjustedWord⟩,
    ⟨Nat.mul_lt_mul'' hW'β hYβ, Nat.mul_lt_mul'' hWword hYβ, Nat.mul_lt_mul'' hqβ hpword⟩,
    ⟨hPlusBound, hMinusPos, hMinusBound⟩, hplus, hminus⟩

end Cslib.Algorithms.Lean.LazyCooleyTukeyButterfly
