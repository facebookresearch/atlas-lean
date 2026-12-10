/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.GroupTheory.Index
import MathlibExt.RepresentationTheory.CoinductionUnitNormIndex

/-! # Regression tests for the coinduction unit followed by the norm -/

set_option warningAsError true
set_option linter.style.longLine true

open CategoryTheory

/-- For the whole group, the index is `1` and the composite is the identity. -/
example {k G : Type} [CommRing k] [Group G]
    [DecidableRel (QuotientGroup.rightRel (⊤ : Subgroup G))] (A : Rep.{0} k G) :
    (Rep.resCoindAdjunction k (⊤ : Subgroup G).subtype).unit.app A ≫
      (Rep.coindResAdjunction.{0} k (⊤ : Subgroup G)).counit.app A = 𝟙 A := by
  rw [Rep.resCoindAdjunction_unit_comp_coindResAdjunction_counit, Subgroup.index_top, one_smul]

/-- For a subgroup of index `2`, the composite is multiplication by `2`. -/
example {k G : Type} [CommRing k] [Group G] (H : Subgroup G) [H.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel H)] (hH : H.index = 2) (A : Rep.{0} k G) :
    (Rep.resCoindAdjunction k H.subtype).unit.app A ≫
      (Rep.coindResAdjunction.{0} k H).counit.app A = 2 • 𝟙 A := by
  rw [Rep.resCoindAdjunction_unit_comp_coindResAdjunction_counit, hH]
