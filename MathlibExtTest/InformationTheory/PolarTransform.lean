/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolarTransform

open scoped ENNReal

namespace InformationTheory.PolarTransform

-- The first bit is XOR, not the original bit; the second bit is untouched.
example : polarBits (false, true) = (true, true) := rfl

example : polarBits (true, true) = (false, true) := rfl

private noncomputable def noiseless (b : Bool) : PMF Bool := PMF.pure b

-- For (u₁,u₂) = (false,true), only (y₁,y₂) = (true,true) gets mass.
example : polarJoint noiseless ((false, true), (true, true)) =
    (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
  rw [polarJoint_apply]
  simp [noiseless, Bool.xor, PMF.pure_apply]

example : polarJoint noiseless ((false, true), (false, true)) = 0 := by
  rw [polarJoint_apply]
  simp [noiseless, Bool.xor, PMF.pure_apply]

private theorem info_singleton_output {α β : Type*} [Fintype α] [Fintype β]
    [Subsingleton β] [Inhabited β] (p : PMF (α × β)) : finiteMutualInformation p = 0 := by
  let e : α × β ≃ α :=
    ⟨Prod.fst, fun x ↦ (x, default), fun x ↦ Prod.ext rfl (Subsingleton.elim _ _), fun _ ↦ rfl⟩
  have he : shannonEntropy (p.map Prod.fst) = shannonEntropy p :=
    shannonEntropy_map_equiv p e
  have hconst : (Prod.snd : α × β → β) = Function.const (α × β) default :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [finiteMutualInformation_eq, he, hconst, shannonEntropy_map_const, add_zero, sub_self]

private noncomputable def completelyErased (_ : Bool) : PMF (Fin 1) := PMF.pure 0

example : symmetricCapacity completelyErased = 0 := info_singleton_output _

example : finiteMutualInformation (polarMinusJoint completelyErased) = 0 :=
  info_singleton_output _

-- The plus law has a nonsingleton output because it includes u₁. Even so,
-- adding that independent bit does not give information about u₂.
example : finiteMutualInformation (polarPlusJoint completelyErased) = 0 := by
  have h := polar_capacity_conservation completelyErased
  have hs : symmetricCapacity completelyErased = 0 := info_singleton_output _
  have hm : finiteMutualInformation (polarMinusJoint completelyErased) = 0 :=
    info_singleton_output _
  rw [hs, hm, zero_add, mul_zero] at h
  exact h

end InformationTheory.PolarTransform
