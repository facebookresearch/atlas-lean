/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShortModelStabilizers
import Mathlib.Algebra.Field.ZMod

-- All six sixth roots of unity live over the field with seven elements.
example : Nat.card {V : WeierstrassCurve.VariableChange (ZMod 7) //
    V • (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 7)) = ⟨0, 0, 0, 0, 1⟩} = 6 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have H := WeierstrassCurve.card_short_model_stabilizer (K := ZMod 7)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by decide +revert) 0 1 (by decide +revert)
  simpa [Nat.card_zmod] using H
