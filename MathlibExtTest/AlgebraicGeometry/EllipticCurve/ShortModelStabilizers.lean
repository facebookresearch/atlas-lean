/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.ShortModelStabilizers
import Mathlib.Algebra.Field.ZMod

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

instance : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)).IsShortNF := ⟨rfl, rfl, rfl⟩

instance : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)).IsElliptic :=
  ⟨by rw [WeierstrassCurve.Δ_of_isShortNF]; decide⟩

-- All six sixth roots of unity live over the field with seven elements.
example : Nat.card (MulAction.stabilizer (WeierstrassCurve.VariableChange (ZMod 7))
    (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7))) = 6 := by
  have hj : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)).j = 0 := by
    rw [WeierstrassCurve.j_of_isShortNF]; simp
  rw [WeierstrassCurve.card_short_model_stabilizer _ (by decide) (by decide), Nat.card_zmod,
    WeierstrassCurve.stabilizerRootIndex]
  simp [hj]
