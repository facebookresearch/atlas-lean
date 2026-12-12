/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HighBitHashPairLaws
import Mathlib.Tactic

/-!
# Four-bit multiply-add-shift samples

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Proposition 3.24, p. 65, analyzes finite-field affine
hashing. This finite enumeration is instead over the units and offsets modulo sixteen.
-/

open Finset MathlibExt.Probability.HighBitHashPairLaws

namespace MathlibExtTest.HighBitHashPairLaws

/-- **Low, threshold and top valuation in the same word ring.**
Discard two bits of a four-bit word and enumerate all eight odd multipliers and sixteen
offsets. At displacement two, each ordered pair occurs eight times. At four, odd output
differences occur sixteen times each; at eight, the antipodal output is forced. A fixed
zero offset instead gives the first key zero rank for every multiplier.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Definition 3.21, p. 64, tests prescribed output pairs.
These checks exercise the ring calculation, including a difference wrapping through zero. -/
public theorem four_bits :
    let c (x y : Word 4) (a b : Fin 4) := (univ.filter fun k : (Word 4)ˣ × Word 4 ↦
      high 2 k x = a.val ∧ high 2 k y = b.val).card
    (∀ a b, c 15 1 a b = 8) ∧
    (∀ a b, c 14 2 a b = if b.val % 2 ≠ a.val % 2 then 16 else 0) ∧
    (∀ a b, c 5 13 a b = if b.val = (a.val + 2) % 4 then 32 else 0) ∧
    (univ.filter fun u : (Word 4)ˣ ↦ high 2 (u, 0) 0 = 1).card = 0 ∧
    (∀ k : (Word 4)ˣ × Word 4, high 0 k 15 ≠ high 0 k 1 ∧ high 4 k 15 = high 4 k 1) := by
  decide +kernel

end MathlibExtTest.HighBitHashPairLaws
