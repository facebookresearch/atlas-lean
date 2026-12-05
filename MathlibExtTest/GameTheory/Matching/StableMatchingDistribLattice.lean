/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
import MathlibExt.GameTheory.Matching.StableMechanism

/-! # Roth's two stable matchings in the men's order

In Roth's market, `x` is better for the men and `y` is better for the women. They are the
only stable matchings. This tests the lattice independently of a deferred-acceptance run.
-/

namespace MathlibExtTest.GameTheory.Matching.StableMatchingDistribLattice

open MathlibExt.GameTheory.Matching.StableMechanism
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice

private abbrev Market := StableMatching rothMenPrefs rothWomenPrefs
private abbrev X : Market := ⟨rothX, (roth_isStable_iff _).2 (Or.inl rfl)⟩
private abbrev Y : Market := ⟨rothY, (roth_isStable_iff _).2 (Or.inr rfl)⟩

private theorem casesXY (v : Market) : v = X ∨ v = Y :=
  ((roth_isStable_iff v.matching).1 v.isStable).imp
    (fun h => StableMatching.ext h) (fun h => StableMatching.ext h)

private theorem y_le_x : Y ≤ X := by
  change ∀ m, ¬ rothMenRank m (rothY m) < rothMenRank m (rothX m)
  decide

example : ¬ X ≤ Y := by
  intro h
  exact (le_iff_menWeaklyPrefer.1 h 0) (by decide)

example : WomenWeaklyPrefer rothWomenPrefs rothX rothY :=
  (menWeaklyPrefer_iff_womenWeaklyPrefer Y.isStable X.isStable).1 (le_iff_menWeaklyPrefer.1 y_le_x)

example : Y ⊔ X = X ∧ Y ⊓ X = Y := ⟨sup_eq_right.mpr y_le_x, inf_eq_left.mpr y_le_x⟩

example : Y ⊓ (X ⊔ Y) = (Y ⊓ X) ⊔ (Y ⊓ Y) := (stableMatching_distributive Y X Y).1

example : (⊤ : Market) = X := by
  apply le_antisymm _ le_top
  rcases casesXY (⊤ : Market) with h | h
  · exact h.le
  · exact h.le.trans y_le_x

example : (⊥ : Market) = Y := by
  apply le_antisymm bot_le
  rcases casesXY (⊥ : Market) with h | h
  · exact y_le_x.trans h.symm.le
  · exact h.symm.le

example : prefRank (rothMenPrefs 0) (rothX 0) = 0 ∧ prefRank (rothMenPrefs 0) (rothY 0) = 1 := by
  decide

end MathlibExtTest.GameTheory.Matching.StableMatchingDistribLattice
