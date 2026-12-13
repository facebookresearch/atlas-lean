/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.AxisPowerLocal
import Mathlib.Tactic

open AxisPowerTorus CategoryTheory AlgebraicTopology

-- At any unglued point, even the degree-two integral relative groups are compared by
-- the original quotient map, not an arbitrarily chosen abstract group isomorphism.
example {a : UnitAddCircle × UnitAddCircle} (x : a.1 ≠ 0) (y : a.2 ≠ 0) :
    ∃ f : TopPair.excisionTarget (TopCat.of (UnitAddCircle × UnitAddCircle)) {a}ᶜ ⟶
      TopPair.excisionTarget (TopCat.of (Space 2 3)) {project 2 3 a}ᶜ,
      TopPair.Hom.fst f = TopCat.ofHom (project 2 3) ∧
        IsIso ((relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) 2).map f) :=
  local_iso 2 3 a (fun h ↦ h.elim x y) 2
