/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.EisensteinTotalRamification

open NumberField Polynomial Ideal
open scoped IntermediateField

example {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (hg : ℚ⟮(θ : K)⟯ = ⊤)
    (he : (minpoly ℤ θ).IsEisensteinAt (span {(2 : ℤ)})) :
    ∃ P : (span {(2 : ℤ)}).primesOver (𝓞 K), P.val.inertiaDeg ℤ = 1 := by
  obtain ⟨P, _, _, h⟩ := total_ramification_of_eisenstein_generator θ hg he; exact ⟨P,h⟩

#print axioms total_ramification_of_eisenstein_generator
