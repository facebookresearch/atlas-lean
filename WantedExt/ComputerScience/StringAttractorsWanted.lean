/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Complexity.NPComplete.MinimumStringAttractorWanted

@[expose] public section

namespace WantedExt.ComputerScience.StringAttractors

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- **Lower bounds on string attractors.** Every string attractor `Γ` of a nonempty string `T`
(`IsStringAttractor`, Kempa and Prezza, Definition 3.1, with natural-number letters and zero-based
positions) has at least one position and at least as many positions as `T` has distinct letters.
In particular the smallest attractor size `γ(T)` is at least the number of distinct letters of
`T`, and at least `1`.

Source: D. Kempa and N. Prezza, *At the Roots of Dictionary Compression: String Attractors*,
STOC 2018, pp. 827–840, doi:10.1145/3188745.3188814, Definition 3.1 and Examples 3.2–3.3;
arXiv:1710.10964v4. -/
theorem_wanted card_le_card_of_isStringAttractor (T : List ℕ) (_hT : 1 ≤ T.length)
    (Γ : Finset ℕ) (_hΓ : IsStringAttractor T Γ) :
    1 ≤ Γ.card ∧ T.toFinset.card ≤ Γ.card

end WantedExt.ComputerScience.StringAttractors
