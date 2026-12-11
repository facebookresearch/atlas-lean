/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace Cslib.QuadrantTilingWanted

/-- The quadrant tiling decision problem for a finite tile type `T` and
allowed horizontal and vertical pairs `H` and `V`: its yes-instance
proposition holds exactly when a tiling of `ℕ × ℕ` satisfies both adjacency
constraints. No tile is prescribed at the origin, and `T` may be empty.

Source: P. A. Bonatti, C. Lutz and F. Wolter, "The Complexity of
Circumscription in Description Logic", Journal of Artificial Intelligence
Research 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, Definition 26
(p. 750). -/
def_wanted quadrant_tiling_problem_wanted (T : Type*) [Fintype T]
    (H V : Set (T × T)) :
    { problem : Prop // problem ↔
        ∃ τ : ℕ × ℕ → T, ∀ i j : ℕ,
          (τ (i, j), τ (i + 1, j)) ∈ H ∧
          (τ (i, j), τ (i, j + 1)) ∈ V }

end Cslib.QuadrantTilingWanted
