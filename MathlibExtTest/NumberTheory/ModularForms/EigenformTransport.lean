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
  qCoeff_sub f g n
