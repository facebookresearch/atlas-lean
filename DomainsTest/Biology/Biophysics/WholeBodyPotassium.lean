/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.WholeBodyPotassium

/-!
# Tests for the whole-body potassium model

* The gut balance of the vector field is `0.9 * intake t - kGut * mGut`.
* The cross-talk factor is `1` at the intracellular baseline, in every variant.
* The aldosterone relaxation of the vector field.
-/

namespace Domains.Biology.Biophysics.WholeBodyPotassium

/-- The gut balance. -/
example (p : Parameters) (intake insulin : ℝ → ℝ) (t : ℝ) (x : State) :
    (rhs p intake insulin .baseline t x).mGut = 0.9 * intake t - p.kGut * x.mGut :=
  rfl

/-- At the intracellular baseline the cross-talk factor is `1`. -/
example (p : Parameters) (insulin : ℝ → ℝ) (v : Variant) (t : ℝ) (x : State)
    (h : x.mIC / p.vIC = p.kICBase) : (flowsAt p insulin v t x).omega = 1 := by
  have key : ∀ c : ℝ, max 0 (c * (x.mIC / p.vIC - p.kICBase) + 1) = 1 := by
    intro c
    rw [h]
    norm_num
  cases v <;> exact key _

/-- The aldosterone relaxation toward its target. -/
example (p : Parameters) (intake insulin : ℝ → ℝ) (v : Variant) (t : ℝ) (x : State) :
    (rhs p intake insulin v t x).nAl = ((flowsAt p insulin v t x).nAls - x.nAl) / p.tAl :=
  rfl

end Domains.Biology.Biophysics.WholeBodyPotassium
