/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RecycledUniformDigits
import Mathlib.Tactic.NormNum

/-!
# Prefix-level recycling for five labels and the singleton boundary

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.5, Problem 2.2, p. 41, asks about replacing random bits by integer
draws. The exact prefixes and stopping tails below are checks of a separate sampler.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open Finset MathlibExt.Probability.RecycledUniformDigits

namespace RecycledUniformDigitsTest

/-- **An unfinished binary rank is reused.** For five target labels, the binary prefix 111
is still pending after three fair bits. Its next digit zero publishes label four and its next
digit one leaves a single pending word out of sixteen. Restarting from scratch on rejected
three-bit blocks would instead leave all six children of the three rejected words pending.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 2.2, p. 41, concerns simulation, not this five-label example.
The finite prefix and probability assertions here test the recycled trajectory. -/
theorem bit_reuse : readDigit 2 5 3 7 = none ∧ readDigit 2 5 4 14 = some 4 ∧
    readDigit 2 5 4 15 = none ∧ (∀ y, mass (readDigit 2 5 4) (some y) = 3/16) ∧
      mass (readDigit 2 5 4) none = 1/16 := by
  refine ⟨by decide,by decide,by decide,fun y ↦ ?_,?_⟩
  · rw [mass,(counts 2 5 4 (by decide)).1 y]; norm_num
  · rw [mass,(counts 2 5 4 (by decide)).2]; norm_num

/-- **Nonbinary digits and zero-length stopping.** Three ternary digits yield five accepted
prefixes per target and two pending words out of twenty-seven for a five-way target. A
singleton target publishes its only label on the empty word, needing no randomness.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 2.2, p. 41, starts from fair bits. These endpoint and other-base
checks specialize the present exact finite sampler, not a construction stated by the problem. -/
theorem ternary : (∀ y, #{x | readDigit 3 5 3 x = some y} = 5) ∧
    mass (readDigit 3 5 3) none = 2/27 ∧ readDigit 3 1 0 0 = some 0 := by
  refine ⟨fun y ↦ (counts 3 5 3 (by decide)).1 y,?_,by decide⟩
  rw [mass,(counts 3 5 3 (by decide)).2]; norm_num

end RecycledUniformDigitsTest
