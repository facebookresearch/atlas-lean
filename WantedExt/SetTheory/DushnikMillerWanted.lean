/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation

open Cardinal

namespace MetaMathlibExt

/-- **Dushnik–Miller theorem.** Every infinite cardinal `κ` satisfies `κ → (κ, ℵ₀)²`:
every two-colouring of its two-element subsets has either a homogeneous subset of
cardinality `κ` in colour `0`, or one of cardinality `ℵ₀` in colour `1`. Colours are
identified with their ordinal indices using `Ordinal.ToType.toOrd`.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder,
July 22, 2024 edition, Chapter 12, Theorem 12.58 (Dushnik, Miller). -/
theorem_wanted dushnik_miller.{u} (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    PartitionRelation κ 2 2
      (fun a ↦ if (Ordinal.ToType.toOrd a).val = 0 then κ else ℵ₀)

end MetaMathlibExt
