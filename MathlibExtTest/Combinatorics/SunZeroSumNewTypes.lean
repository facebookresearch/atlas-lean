/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SunZeroSumNewTypes

namespace MathlibExt.Combinatorics.SunZeroSum

/-- Sun's conjecture `s₂(n) = 4n + 1` is false and available under its name. -/
example : ¬ SunConjecture := sunConjecture_false

/-- For `n = 4` there is a sequence of `18` vectors of `ℤ²`, each nonzero modulo `4`, with no `4`
terms summing to zero modulo `4` but not modulo `16`. -/
example : ∃ v : Fin 18 → Fin 2 → ℤ, (∀ j, ∃ i, ¬ ((4 : ℕ) : ℤ) ∣ v j i) ∧ ¬ HasNewZeroSum 4 v :=
  exists_free_sequence (n := 4) (by norm_num)

/-- The general lower bound `s₂(n) ≥ 6n - 5`, as a sequence of `6 (n - 1)` vectors. -/
example (n : ℕ) (hn : 2 ≤ n) :
    ∃ v : Fin (6 * (n - 1)) → Fin 2 → ℤ, (∀ j, ∃ i, ¬ (n : ℤ) ∣ v j i) ∧ ¬ HasNewZeroSum n v :=
  exists_free_sequence hn

end MathlibExt.Combinatorics.SunZeroSum
