/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PerfectPhylogenyTreeShapes

open Biology.Phylogenetics.PerfectPhylogeny

-- Splitting four leaves as 1+3 or 2+2 yields two unranked shapes.
example : (allShapes false 3).card = 2 := by decide +kernel

-- The interleavings for two size-three subtrees give three ranked root shapes, not six.
example : (compatibleShapes true (.fork (.leaf 3) (.leaf 3))).card = 3 := by
  have h := ranked_fork (.leaf 3) (.leaf 3) (le_refl _)
  have h₃ : (compatibleShapes true (.leaf 3)).card = 1 := by decide +kernel
  simpa [Phylogeny.weight, h₃] using h

-- Unequal-size root children may be presented in the opposite order.
example : compatibleShapes false (.fork (.leaf 2) (.leaf 1)) =
    compatibleShapes false (.fork (.leaf 1) (.leaf 2)) := rfl

-- Distinct cherry splits of four have disjoint sets of compatible shapes.
example : Disjoint (compatibleShapes false (.fork (.leaf 1) (.leaf 3)))
    (compatibleShapes false (.fork (.leaf 2) (.leaf 2))) := by decide +kernel

-- Whole cherry collapse, sibling exchange, and an incompatible split.
example : let p := Phylogeny.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 2)
    Phylogeny.fork (.leaf 2) (.leaf 3) ∈ p.coarsenings ∧
    Phylogeny.fork (.leaf 1) (.leaf 4) ∉ p.coarsenings := by decide
