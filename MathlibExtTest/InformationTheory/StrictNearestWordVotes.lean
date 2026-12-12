/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StrictNearestWordVotes
import Mathlib.Tactic

/-! # Strict Hamming preference votes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where words disagree. The one-bit swing test and the inverse for strict preference observations are proved here. -/

namespace StrictNearestWordVotesTest
open MathlibExt.InformationTheory.StrictNearestWordVotes
example : prefers (fun _ : Bool ↦ true) (fun _ ↦ false) (fun _ ↦ true) ∧
    ¬prefers (fun _ : Bool ↦ true) (fun _ ↦ false) id := by
  unfold prefers; decide
end StrictNearestWordVotesTest
