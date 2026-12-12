/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/InfiniteMatroidCorollaries.lean` (OpenAI, `openai/math` at `3344da59`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the ambient type and `separate_covering_packing_counterexamples` statement.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matroid.SeparatePackingCovering

/-! # Separate counterexamples to infinite matroid covering and packing criteria -/

namespace Matroid.SeparatePackingCovering

/-- **Separate counterexamples to infinite matroid covering and packing criteria.** On the
ambient type $\mathbb Z\times\coprod_{m\ge 0}\{f:\{0,1\}^m\to\{0,1\}\}$ there is a pair of
matroids with common ground set for which the covering criterion fails. Independently there is
a pair with common ground set for which the packing criterion fails. The two witnesses need not
coincide.

Source: OpenAI, [`InfiniteMatroidCorollaries.lean`, lines 119–123][comparator],
`separate_covering_packing_counterexamples`.

[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/InfiniteMatroidCorollaries.lean#L119-L123
- [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/185.md)
-/
public theorem_wanted separate_covering_packing_counterexamples :
    let E := ℤ × ((m : ℕ) × ((Fin m → Bool) → Bool))
    (∃ (F : Set E) (M : Bool → Matroid E),
      (∀ i, (M i).E = F) ∧ ¬ CoveringCriterion F M) ∧
    (∃ (F : Set E) (M : Bool → Matroid E),
      (∀ i, (M i).E = F) ∧ ¬ PackingCriterion F M)

end Matroid.SeparatePackingCovering
