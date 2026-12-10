/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.StatesOnEll2

/-! # Tests for states on the bounded operators of ℓ² -/

namespace MathlibExtTest.Analysis.StatesOnEll2

open MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted

open scoped ComplexOrder

/-- A state is a functional with `ψ 1 = 1` that is nonnegative on every `T* T`. -/
example (ψ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ) : IsState ψ ↔ ψ 1 = 1 ∧ ∀ T, 0 ≤ ψ (star T * T) :=
  Iff.rfl

/-- `Ell2` is `ℓ²(ℕ)`. -/
example : Ell2 = lp (fun _ : ℕ => ℂ) 2 := rfl

end MathlibExtTest.Analysis.StatesOnEll2
