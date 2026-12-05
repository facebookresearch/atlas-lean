/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.MinimalAbsentWords
meta import CSLibExt.Bioinformatics.Indexing.MinimalAbsentWords

/-!
# Boundary and example checks for minimal absent words

These tests concern decoded words of length at least two. They distinguish invalid raw windows
from valid bounded prefixes, and multiple valid positions from one distinct decoded word.
-/

namespace Cslib.Bioinformatics.Indexing.MinimalAbsentWordsTest

open MinimalAbsentWords

private theorem empty_text : enumerate ([] : List ℕ) = ∅ := by decide

private theorem terminal_context : leftContexts [0, 1] [] = {0, 1} := by decide

private theorem no_wrap : leftContexts [0, 1] [0] = ∅ := by decide

private theorem singleton_text : enumerate [0] = {([0, 0] : List ℕ)} :=
  enumerate_replicate 0 (n := 1) (by decide)

-- Without occurrence of the suffix, the context difference alone is insufficient.
#guard 0 ∈ leftContexts [0] ([] : List ℕ) \ leftContexts [0] [1] ∧ [0, 1] ∉ enumerate [0]

-- The shortest suffix requests two letters on its right, but only one fits.
#guard neighborWindow [0, 0] (⟨0, by decide⟩, true) = (1, 2) ∧
  (1, 2) ∉ candidateSlots [0, 0] ∧ (1, 1) ∈ candidateSlots [0, 0]

-- In `[0,1,0,1]`, row zero is suffix `[0,1]`. Truncating its invalid length-three
-- window would introduce `(2,2)`, which its other neighbor does not request.
#guard neighborWindow [0, 1, 0, 1] (⟨0, by decide⟩, true) = (2, 3) ∧
  (2, 1) ∈ candidateSlots [0, 1, 0, 1] ∧ (2, 2) ∉ candidateSlots [0, 1, 0, 1]

#guard enumerate [2, 2, 2] = {([2, 2, 2, 2] : List ℕ)}

-- The two positions of `[0]` give the same missing word `[1, 0]`.
#guard (0, 1) ∈ candidateSlots [0, 0, 1] ∧ (1, 1) ∈ candidateSlots [0, 0, 1] ∧
  enumerate [0, 0, 1] = {([1, 0] : List ℕ), [1, 1], [0, 0, 0]}

-- Figure 6 of Barton et al., with A represented by 0 and B by 1.
#guard enumerate [0, 0, 1, 0, 1, 0, 1, 1] =
  {([0, 0, 0] : List ℕ), [0, 0, 1, 0, 1, 1], [0, 0, 1, 1], [1, 0, 0],
    [1, 0, 1, 0, 1, 0], [1, 1, 0], [1, 1, 1]}

end Cslib.Bioinformatics.Indexing.MinimalAbsentWordsTest
