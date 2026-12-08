/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.EigenformTransport

open CongruenceSubgroup ModularFormClass MetaMathlibExt.DeligneSerre67

/-- The `q`-coefficients of a difference of modular forms on `Γ₁(5)`. -/
example (f g : ModularForm (Gamma1 5) 2) (n : ℕ) :
    qCoeff ⇑(f - g) n = qCoeff f n - qCoeff g n :=
  MetaMathlibExt.DeligneSerre67.qCoeff_sub f g n

/-- `qCoeffLin` evaluates the `q`-coefficients. -/
example (f : ModularForm (Gamma1 5) 2) (n : Fin 3) : qCoeffLin 5 2 3 f n = qCoeff f n := rfl

open TensorProduct in
/-- With `O' = O` and `φ` the inclusion, `tensorToForm` sends `1 ⊗ f` to `f` and `x ⊗ f` to
`x • f`. -/
example {O : Subring ℂ} {ε : DirichletCharacter ℂ 5} (x : O) (f : lambdaIntegral O 5 2 ε) :
    tensorToForm O 5 2 ε O.subtype (fun _ => rfl) (1 ⊗ₜ f) = (f : ModularForm (Gamma1 5) 2) ∧
      tensorToForm O 5 2 ε O.subtype (fun _ => rfl) (x ⊗ₜ f) =
        (x : ℂ) • (f : ModularForm (Gamma1 5) 2) := by
  refine ⟨(tensorToForm_tmul _ _ 1 f).trans ?_, tensorToForm_tmul _ _ x f⟩
  rw [map_one, one_smul]
