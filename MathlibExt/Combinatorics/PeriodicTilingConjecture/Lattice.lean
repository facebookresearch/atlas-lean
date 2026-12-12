/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs

/-!
# From `ℤ² × G₀` to `ℤ^d`

An aperiodic tile in `ℤ × ℤ × G₀`, with `G₀` a finite abelian group, yields an aperiodic tile in
`ℤ^d` for every large `d`. This is the reduction of T. Meyerovitch, S. Sanadhya and Y. Solomon,
*A note on reduction of tiling problems* (arXiv:2211.07140), Theorem 1.1 and Corollary 1.2, for
one tile: `ℤ × ℤ × G₀` is a quotient of `ℤ^d`, and a rigid "jigsaw" tile forces every tiling of
`ℤ^d` by the lifted tile to come from a tiling of the quotient. Passing from `d` to `d + 1`
keeps aperiodicity.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open Filter
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

/-- An aperiodic finite non-empty tile in some `ℤ × ℤ × G₀` with `G₀` finite gives aperiodic
finite non-empty tiles in `ℤ^d` for all large `d` (Greenfeld–Tao, Corollary 1.6, via
Meyerovitch–Sanadhya–Solomon, Corollary 1.2). -/
theorem eventually_aperiodic_lattice_of_aperiodic
    (h : ∃ (G₀ : Type) (_ : AddCommGroup G₀) (_ : Finite G₀),
      ∃ F : Set (ℤ × ℤ × G₀), F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F) :
    ∀ᶠ d in atTop, ∃ F : Set (Fin d → ℤ),
      F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
