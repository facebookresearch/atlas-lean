/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords

/-!
# Deletion of an initial `ab` in a binary word

If an infinite binary word begins with `ab`, deleting its first `b` and then its first `a`
removes exactly that initial pair.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5,
  Section 2 (the deletion operators) and Theorem 43 (deleting the initial `ab` of the
  Fibonacci word). https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

/-- **Deletion of an initial pair.** If the infinite binary word $w$ starts with $ab$,
then deleting its first $b$ and then its first $a$ shifts the word by two positions. -/
public theorem deletion_of_head_ab {w : ℕ → Bool} (h₀ : w 0 = true) (h₁ : w 1 = false) :
    deletion w = fun i => w (i + 2) := by
  have hb : letterPosition w false 1 = 1 := by
    apply Int.ofNat.inj
    simpa [relativePosition, letterPosition_one_of_head h₀] using
      relativePosition_one_of_head_ab h₀ h₁
  have ha : deleteFirst w false 0 = true := by
    simpa [deleteFirst, hb] using h₀
  funext i
  rw [deletion, deleteFirst_of_head ha]
  simp [deleteFirst, hb]

end MetaMathlibExt
