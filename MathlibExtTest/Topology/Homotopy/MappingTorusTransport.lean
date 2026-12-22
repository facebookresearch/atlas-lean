/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusTransport
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
universe u
open CategoryTheory CategoryTheory.Limits MappingTorusPresentation.Transport
variable {X : Type u} [TopologicalSpace X] {G : Type*} [Group G]

-- Two candidate readouts agreeing on every actual cylinder path agree everywhere.
example (f : C(X, X))
    (A B : FundamentalGroupoid (coequalizer bottom (top f) : TopCat.{u}) ⥤ SingleObj G)
    (h : ∀ {a b : I × X} (p : Path a b), value A (p.map (cylinder f).continuous) =
      value B (p.map (cylinder f).continuous)) : A = B := by
  apply pull_injective f; apply ext_value; intro _ _ p; rw [value_pull, value_pull, h]

end
