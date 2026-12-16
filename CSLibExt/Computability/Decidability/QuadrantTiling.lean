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
$(\tau(i, j), \tau(i, j + 1)) \in V$ for all $i$ and $j$. `HasQuadrantTiling` is this solvability
for any type of tiles, and `quadrant_tiling_problem_wanted` gives it for a finite type of tiles,
together with that characterization.

## Implementation notes

* `quadrant_tiling_problem_wanted` is `HasQuadrantTiling`, so its characterization holds by
  `Iff.rfl`. It keeps the finiteness of $T$ as part of its statement without using it, so
  Batteries' unused-arguments linter is switched off for it. Its name, with its underscores, is
  fixed by its page, so the underscore check for definitions is switched off as well.
* `Cslib.Decidability.WangTile` covers a different formalism: tiles with coloured edges placed on
  the whole integer lattice.

## References

* [P. A. Bonatti, C. Lutz and F. Wolter, *The complexity of circumscription in description
  logic* (Section 6.2, Definition 26, p. 750)][bonatti2009circumscription].
-/

@[expose] public section

namespace Cslib.QuadrantTilingWanted

/-- **Solvability of a quadrant tiling instance.** For a type $T$ of tiles and relations
$H, V \subseteq T \times T$ of allowed horizontal and vertical neighbours, the instance has a
solution when some map $\tau \colon \mathbb N \times \mathbb N \to T$ satisfies
$(\tau(i, j), \tau(i + 1, j)) \in H$ and $(\tau(i, j), \tau(i, j + 1)) \in V$ for all natural
numbers $i$ and $j$. No tile is prescribed at the origin, and $T$ need not be finite.

Source: introduced here, for the solutions of [P. A. Bonatti, C. Lutz and F. Wolter, *The
complexity of circumscription in description logic* (Section 6.2, Definition 26,
p. 750)][bonatti2009circumscription], stated there for finitely many tile types. -/
def HasQuadrantTiling (T : Type*) (H V : Set (T × T)) : Prop :=
  ∃ τ : ℕ × ℕ → T, ∀ i j : ℕ, (τ (i, j), τ (i + 1, j)) ∈ H ∧ (τ (i, j), τ (i, j + 1)) ∈ V

-- The finiteness of the tile type belongs to the problem's setting and is not used: the
-- proposition is `HasQuadrantTiling`, which is defined for any type of tiles.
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
  ⟨HasQuadrantTiling T H V, Iff.rfl⟩

end Cslib.QuadrantTilingWanted
