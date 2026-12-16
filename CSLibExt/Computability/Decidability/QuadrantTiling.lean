/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs

/-!
# The quadrant tiling problem

An instance of the quadrant tiling problem is a finite type $T$ of tiles together with relations
$H, V \subseteq T \times T$ of allowed horizontal and vertical neighbours. A solution is a map
$\tau \colon \mathbb N \times \mathbb N \to T$ with $(\tau(i, j), \tau(i + 1, j)) \in H$ and
$(\tau(i, j), \tau(i, j + 1)) \in V$ for all $i$ and $j$. `quadrant_tiling_problem_wanted`
gives the proposition that an instance has a solution, together with that characterization.

## Implementation notes

* The proposition is the existence of a solution itself, so its characterization holds by
  `Iff.rfl`.
* The finiteness of $T$ belongs to the problem's setting; the definition does not use it, so
  Batteries' unused-arguments linter is switched off for it. The name, with its underscores, is
  fixed by its page, so the underscore check for definitions is switched off as well.
* Main's `Cslib.Decidability.WangTile` covers a different formalism: tiles with coloured edges
  placed on the whole integer lattice.

## References

* [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
  logic* (Section 6.2, Definition 26, p. 750)][bonatti2009complexity].
-/

@[expose] public section

namespace Cslib.QuadrantTilingWanted

-- The finiteness of the tile type belongs to the problem's setting and is not used: the
-- proposition is the existence of a tiling itself.
/-- The quadrant tiling decision problem for a finite tile type `T` and
allowed horizontal and vertical pairs `H` and `V`: its yes-instance
proposition holds exactly when a tiling of `ℕ × ℕ` satisfies both adjacency
constraints. No tile is prescribed at the origin, and `T` may be empty.

Source: P. A. Bonatti, C. Lutz and F. Wolter, "The Complexity of
Circumscription in Description Logic", Journal of Artificial Intelligence
Research 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, Definition 26
(p. 750). -/
@[nolint unusedArguments defsWithUnderscore]
def quadrant_tiling_problem_wanted (T : Type*) [Fintype T]
    (H V : Set (T × T)) :
    { problem : Prop // problem ↔
        ∃ τ : ℕ × ℕ → T, ∀ i j : ℕ,
          (τ (i, j), τ (i + 1, j)) ∈ H ∧
          (τ (i, j), τ (i, j + 1)) ∈ V } :=
  ⟨_, Iff.rfl⟩

end Cslib.QuadrantTilingWanted
