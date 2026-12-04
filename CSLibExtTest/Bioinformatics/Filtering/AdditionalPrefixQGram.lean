/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Filtering.AdditionalPrefixQGram

/-!
# Additional-prefix `q`-gram filter tests

Three disjoint two-character windows in a Boolean word exhibit candidates with exactly
`2`, `1`, and `0` supporting windows. Only the first passes the two-hit filter, whereas a
chosen ordinary two-window prefix also accepts the second.
-/

namespace CSLibExtTest.Bioinformatics.Filtering.AdditionalPrefixQGram

open Cslib.Bioinformatics.Filtering.AdditionalPrefixQGram
open Cslib.Bioinformatics.Filtering.QGramLemma

private def word : Fin 6 → Bool := fun _ => false

private def window (p : Fin 3) (i : Fin 6) : Bool :=
  decide (i.val = 0 ∨ (0 < p.val ∧ i.val = 2) ∨ (1 < p.val ∧ i.val = 4))

private def starts : Finset (Fin 5) := {0, 2, 4}

private def occurrences (i : Fin 5) : Set (Fin 3) :=
  {p | qGram word 2 i = qGram (window p) 2 i}

example : (starts.filter fun i => qGram word 2 i = qGram (window 0) 2 i).card = 2 := by
  decide

example : (starts.filter fun i => qGram word 2 i = qGram (window 1) 2 i).card = 1 := by
  decide

example : (starts.filter fun i => qGram word 2 i = qGram (window 2) 2 i).card = 0 := by
  decide

example : (1 : Fin 3) ∈ occurrences 4 := by
  change qGram word 2 4 = qGram (window 1) 2 4
  decide

example : ∃ i ∈ starts, ∃ j ∈ starts, i ≠ j ∧ (0 : Fin 3) ∈ occurrences i ∧ 0 ∈ occurrences j := by
  have h := two_of_additional_prefix_qgram (k := 1) (q := 2)
    word window starts occurrences (by decide) (by decide) (fun _ _ _ => Iff.rfl)
  exact h.2.1 (show hammingDist word (window 0) ≤ 1 by decide)

end CSLibExtTest.Bioinformatics.Filtering.AdditionalPrefixQGram
