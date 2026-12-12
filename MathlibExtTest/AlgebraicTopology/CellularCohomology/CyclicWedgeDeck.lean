/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularCohomology.CyclicWedgeDeck

open CyclicWedgeCover CyclicWedgeCover.Cellular HomologicalComplex

noncomputable section

-- On the genuine cover of the circle wedged with a 2-sphere, a circulation-one class
-- is fixed by *every* deck homeomorphism, yet is not an integral pullback from the base.
example (s₀ : TopCat.sphere.{0} 2) : let x := (coverOne ℤ 3 0).symm 1
    (∀ g : deck (projection s₀ 3), homologyMap (deckPull s₀ 3 ℤ 0 g) 1 x = x) ∧
      x ∉ Set.range (homologyMap (pull ℤ 3 0) 1) := by
  intro x
  exact ⟨(full_deck_image 3 ℤ 0 s₀).2.1 x, (coefficient_contrast.{0} 3 0).2.2 (by decide)⟩

-- A sphere coordinate supported on just one of three sheets is not invariant, so it
-- cannot be pulled back. This tests the permutation in sphere degree, not the edge sum.
example (s₀ : TopCat.sphere.{0} 2) :
    sphereClass 0 (difference ℤ 3) (Pi.single 0 1) ∉ Set.range (homologyMap (pull ℤ 3 0) 2) := by
  intro h
  have fixed := ((full_deck_image 3 ℤ 0 s₀).2.2.2 _).mp h (deckEquiv s₀ 3 (Multiplicative.ofAdd 1))
  simp only [deckPull, indexOf, MulEquiv.symm_apply_apply, toAdd_ofAdd] at fixed
  rw [(rotation_classes ℤ 3 0 (1 : ZMod 3)).2.2] at fixed
  have e := congrFun ((sphereClass 0 (difference ℤ 3)).injective fixed) 0
  let f : ZMod 3 → ℤ := Pi.single 0 1
  have hval : f (0 + 1) = f 0 := e
  simp [f] at hval
