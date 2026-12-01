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

-- Use the initial bit as the code for `a`, so only the public recurrences are needed.
private def morse (i : ℕ) : Bool := decide (thueMorse i = thueMorse 0)

private theorem bit_one : thueMorse 1 = !thueMorse 0 := thueMorse_double_add_one 0

private theorem bit_two : thueMorse 2 = thueMorse 1 := thueMorse_double 1

-- The first two pairs are `ab` and `ba`; their positions and the coding bits agree in sign.
example : relativePosition morse 1 = 1 ∧ (if morse 0 then (1 : ℤ) else -1) = 1 ∧
    relativePosition morse 2 = -1 ∧ (if morse 1 then (1 : ℤ) else -1) = -1 := by
  have h (i : ℕ) : morse (2 * i) ≠ morse (2 * i + 1) := by
    simp only [morse, thueMorse_double, thueMorse_double_add_one]
    cases thueMorse i <;> cases thueMorse 0 <;> decide
  have h₁ : morse 1 = false := by
    simp [morse, bit_one]
  have h₂ : morse 2 = false := by
    simpa only [morse, bit_two] using h₁
  refine ⟨?_, by simp [morse], ?_, by simp [h₁]⟩
  · simpa [morse] using relativePosition_of_dimers h 1 (by decide)
  · simpa [h₂] using relativePosition_of_dimers h 2 (by decide)

private def alternating (i : ℕ) : Bool := decide (i % 2 = 0)

-- For `abab…`, the second relative position stays positive, but the second letter codes `-1`.
-- The alternating word has different bits at 1 and 2, unlike the Thue–Morse word.
example : relativePosition alternating 2 = 1 ∧
    (if alternating 1 then (1 : ℤ) else -1) = -1 ∧ alternating ≠ (fun i => !thueMorse i) := by
  have hd (i : ℕ) : alternating (2 * i) ≠ alternating (2 * i + 1) := by
    have he : 2 * i % 2 = 0 := by omega
    simp [alternating, he]
  refine ⟨?_, by decide, ?_⟩
  · simpa [alternating] using relativePosition_of_dimers hd 2 (by decide)
  · intro h
    have hn : alternating 1 = alternating 2 :=
      (congrFun h 1).trans ((congrArg Bool.not bit_two.symm).trans (congrFun h 2).symm)
    exact (by decide : alternating 1 ≠ alternating 2) hn

-- Client check: self-coding determines the bit at index two from the initial letter.
example {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true)
    (h : ∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then 1 else -1) : w 2 = false := by
  have hm := (relativePosition_self_coding_iff_thueMorse hw h₀).mp h
  have ht : (!thueMorse 0) = true := (congrFun hm 0).symm.trans h₀
  calc
    w 2 = !thueMorse 2 := congrFun hm 2
    _ = !(!thueMorse 0) := by rw [bit_two, bit_one]
    _ = false := congrArg Bool.not ht

end MetaMathlibExt
