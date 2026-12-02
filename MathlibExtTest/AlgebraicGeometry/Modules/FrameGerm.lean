/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.FrameGerm

/-! Tests for `MathlibExt.AlgebraicGeometry.Modules.FrameGerm`. -/

namespace FrameGermTest

open AlgebraicGeometry CategoryTheory

#check @Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq

/-- A frame's germ generates the stalk. -/
example (X : Scheme) (M : X.Modules) {V : X.Opens} (e : M.presheaf.obj (Opposite.op V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V) (m : M.presheaf.obj (Opposite.op W)),
      ∃! a : X.presheaf.obj (Opposite.op W), a • M.presheaf.map (homOfLE hW).op e = m)
    {x : X} (hx : x ∈ V) (m : M.presheaf.stalk x) :
    ∃ r : X.presheaf.stalk x, r • M.presheaf.germ V x hx e = m :=
  (Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq M e he hx m).exists

end FrameGermTest
