/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/InfiniteMatroid.lean` (OpenAI, `openai/math` at `3344da59`):
Copyright (c) OpenAI.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the ambient type and `self_dual_infinite_counterexample` statement.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matroid.PackingCovering

namespace Matroid

/-- **Self-dual infinite matroids without a packing-covering partition.** Let `D` be the
disjoint union, over all natural numbers `m`, of Boolean functions on `m` bits, including
zero-bit functions. The type `E = ℤ × D` is countably infinite and admits two self-dual
matroids, both with ground set all of `E`, such that no union of one independent set from
each is `E`. The same pair has no packing-covering partition, with covering in the
contractions onto the retained covering part.

Source: OpenAI, [`InfiniteMatroid.lean`, lines 23–31][comparator],
`OAI.InfiniteMatroidCounterexample.main`.

[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/InfiniteMatroid.lean#L23-L31
- [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/185.md)
-/
public theorem_wanted self_dual_infinite_counterexample :
    let E := ℤ × ((m : ℕ) × ((Fin m → Bool) → Bool))
    Countable E ∧ Infinite E ∧
      ∃ M₀ M₁ : Matroid E,
        M₀.E = Set.univ ∧ M₁.E = Set.univ ∧
        M₀.dual = M₀ ∧ M₁.dual = M₁ ∧
        (∀ I₀ I₁ : Set E, M₀.Indep I₀ → M₁.Indep I₁ → I₀ ∪ I₁ ≠ Set.univ) ∧
        ¬ M₀.HasPackingCovering M₁

end Matroid
