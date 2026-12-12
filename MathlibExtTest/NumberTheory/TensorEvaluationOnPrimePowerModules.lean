/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TensorEvaluationOnPrimePowerModules

open MetaMathlibExt TensorProduct

-- At length two the evaluation is identically zero even on the generators.
example :
    let R := ZMod 9
    let M := ZMod 3
    let _ : Module R M := Module.compHom M (ZMod.castHom (by decide : 3 ∣ 9) M)
    ∀ (x y : M) (f g : M →ₗ[R] R), f x * g y = 0 := by
  intro R M modM x y f g
  obtain ⟨E, _, _, evaluate, _, _, _, _, vanishes, _⟩ :=
    the_defect_of_tensor_evaluation_on_cyclic_prime_power_modules 3 2 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := evaluate x y f g
  rw [vanishes.mpr (by decide)] at h
  exact h.symm
