/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords

/-! # Tests for the Thue–Morse relative-position characterization -/

namespace MetaMathlibExt

private def morse (i : ℕ) : Bool := !thueMorse i

private theorem bit_one : thueMorse 1 = true := by
  simpa using thueMorse_two 0 1 (by decide)

private theorem bit_two : thueMorse 2 = true := by
  simpa [bit_one] using thueMorse_two 1 0 (by decide)

-- The first two pairs are `ab` and `ba`; their positions and the coding bits agree in sign.
example : relativePosition morse 1 = 1 ∧ (if morse 0 then (1 : ℤ) else -1) = 1 ∧
    relativePosition morse 2 = -1 ∧ (if morse 1 then (1 : ℤ) else -1) = -1 := by
  have h (i : ℕ) : morse (2 * i) ≠ morse (2 * i + 1) := by
    have even : thueMorse (2 * i) = thueMorse i := by simpa using thueMorse_two i 0 (by decide)
    have odd : thueMorse (2 * i + 1) = !thueMorse i := by simpa using thueMorse_two i 1 (by decide)
    simp [morse, even, odd]
  refine ⟨?_, by simp [morse], ?_, by simp [morse, bit_one]⟩
  · simpa [morse] using relativePosition_of_dimers h 1 (by decide)
  · simpa [morse, bit_two] using relativePosition_of_dimers h 2 (by decide)

private def alternating (i : ℕ) : Bool := decide (i % 2 = 0)

-- For `abab…`, the second relative position stays positive, but the second letter codes `-1`.
-- Index two also distinguishes this word from the Thue–Morse word.
example : relativePosition alternating 2 = 1 ∧
    (if alternating 1 then (1 : ℤ) else -1) = -1 ∧ alternating ≠ morse := by
  have hd (i : ℕ) : alternating (2 * i) ≠ alternating (2 * i + 1) := by
    have he : 2 * i % 2 = 0 := by omega
    simp [alternating, he]
  refine ⟨?_, by decide, ?_⟩
  · simpa [alternating] using relativePosition_of_dimers hd 2 (by decide)
  · intro h
    have h₂ := congrFun h 2
    simp [alternating, morse, bit_two] at h₂

-- Client check: self-coding determines the bit at index two.
example {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true)
    (h : ∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then 1 else -1) : w 2 = false := by
  rw [(relativePosition_self_coding_iff_thueMorse hw h₀).mp h]
  simp [bit_two]

end MetaMathlibExt
