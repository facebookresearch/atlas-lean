/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourRegularMap.Basic

/-!
# Tests for four-regular maps

The two-vertex map with four parallel edges: edge `j` leaves vertex `0` at its dart `j` and
vertex `1` at its dart `3 - j`, so the cyclic orders at the two ends are reversed and the map is
plane. Its face permutation has four orbits of two darts each, and its corner permutation turns
each dart into the next dart around the far end.
-/

namespace MathlibExtTest.FourRegularMap

open MetaMathlibExt.FourRegularMap Equiv

/-- Edge `j` joins the dart `(0, j)` and the dart `(1, 3 - j)`. -/
def thetaEnd (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 := (1 - d.1, 3 - d.2)

theorem thetaEnd_involutive : Function.Involutive thetaEnd := by
  unfold Function.Involutive; decide

/-- The two-vertex map with four parallel edges. -/
def theta : Map (Fin 2) where
  α := thetaEnd_involutive.toPerm
  α_α := thetaEnd_involutive
  α_ne := by decide

example : theta.φ (0, 0) = (1, 0) := by decide

/-- Every face is a digon: the face permutation is a fixed-point-free involution. -/
example : ∀ d, theta.φ (theta.φ d) = d := by decide

example : ∀ d, theta.φ d ≠ d := by decide

/-- The corner permutation crosses the edge after turning. -/
example : ∀ d, theta.ψ d = thetaEnd (rot d) := by decide

end MathlibExtTest.FourRegularMap
