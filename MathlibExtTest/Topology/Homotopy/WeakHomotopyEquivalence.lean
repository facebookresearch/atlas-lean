/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests for weak homotopy equivalence
-/

open Topology HomotopyGroup

namespace MathlibExtTest.WeakHomotopyEquivalence

-- Every based test out of the empty space is vacuous; the path-component map is not surjective.
example : let f := ContinuousMap.const Empty ()
    (∀ (x : Empty) (n : ℕ), Function.Bijective (mapOfEq (N := Fin n) f (x := x) rfl)) ∧
      ¬ f.IsWeakHomotopyEquivalence := by
  refine ⟨fun x ↦ x.elim, fun h ↦ ?_⟩
  obtain ⟨a, _⟩ := h.1.surjective (.mk ())
  obtain ⟨x, _⟩ := ZerothHomotopy.mk_surjective a
  exact x.elim

-- A map can pass the component test and still fail the test on the fundamental group.
example : let f := ContinuousMap.const Unit (0 : AddCircle (1 : ℝ))
    Function.Bijective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) ∧
      ¬ f.IsWeakHomotopyEquivalence := by
  let S := AddCircle (1 : ℝ)
  have : PathConnectedSpace S :=
    QuotientAddGroup.mk_surjective.pathConnectedSpace (AddCircle.continuous_mk' 1)
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨⟨Function.injective_of_subsingleton _, fun b ↦ ⟨.mk (), Subsingleton.elim _ b⟩⟩,
    fun h ↦ ?_⟩
  have hs := (h.2 () 0).surjective.subsingleton
  let e := pi1EquivFundamentalGroup.trans (AddCircle.windingNumberIso (0 : S)).toEquiv
  have hi := e.subsingleton_congr.mp hs
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (hi.elim (Multiplicative.ofAdd (0 : ℤ))
    (Multiplicative.ofAdd (1 : ℤ)))

-- Unlike an isomorphism of spaces, a weak homotopy equivalence need not be injective on points.
example : (ContinuousMap.const ℝ ()).IsWeakHomotopyEquivalence ∧
    ¬ Function.Injective (ContinuousMap.const ℝ ()) := by
  refine ⟨⟨⟨Function.injective_of_subsingleton _, fun b ↦ ⟨.mk 0, Subsingleton.elim _ b⟩⟩,
    fun x n ↦ ?_⟩, fun h ↦ zero_ne_one (h (a₁ := (0 : ℝ)) (a₂ := 1) rfl)⟩
  have := subsingleton_homotopyGroup_of_module (N := Fin (n + 1)) ℝ x
  exact ⟨Function.injective_of_subsingleton _, fun b ↦ ⟨1, Subsingleton.elim _ b⟩⟩

end MathlibExtTest.WeakHomotopyEquivalence
