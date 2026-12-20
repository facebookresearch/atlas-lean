/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GraphTheory.SeparatedPaletteFamiliesWanted

/-- **Separated palette families.** For a color type `α` with decidable equality,
a finite family `𝓕` of finite subsets is separated at level `s : ℕ` exactly when
`s ≤ (P \ Q).card` for every ordered pair of distinct members `P, Q ∈ 𝓕`.
Members need not be disjoint, and uniform size is not a separation condition.

Source: OpenAI's unrefereed `ten-proofs` development, `IsPaletteSeparated`,
revision `94bc0feb`:
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L413-L415 -/
public def_wanted IsPaletteSeparated (α : Type*) [DecidableEq α] :
    { separated : Finset (Finset α) → ℕ → Prop //
      ∀ (𝓕 : Finset (Finset α)) (s : ℕ),
        separated 𝓕 s ↔ ∀ P ∈ 𝓕, ∀ Q ∈ 𝓕, P ≠ Q → s ≤ (P \ Q).card }

end MathlibExt.GraphTheory.SeparatedPaletteFamiliesWanted
