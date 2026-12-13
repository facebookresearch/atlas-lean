/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseRotationOddQuadrupleMargin
public meta import CSLibExt.Computability.Languages.ParseRotationOddQuadrupleMargin

import Mathlib.Tactic
open QuadFlip Finset
example : odd (fun t : Finset Nat => if t={0,1,2} then 1 else 0) {0,1,2,3} := by
  unfold odd; decide
-- In six boundaries any nonzero signature changes at least three of the named rotations.
private def changes (f : Finset (Fin 6) → ZMod 2) :=
  ((univ : Finset (Fin 6)).powersetCard 4).filter (fun S => (∑ a ∈ S,f (S.erase a))≠0)
example (f : Finset (Fin 6) → ZMod 2)
    (h : (changes f).Nonempty) : 3≤(changes f).card := by
  have bound := ((nearest f).1 h).1; change 6≤(changes f).card+3 at bound; omega
