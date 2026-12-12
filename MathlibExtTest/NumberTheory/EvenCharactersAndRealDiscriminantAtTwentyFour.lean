/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenCharactersAndRealDiscriminantAtTwentyFour

open Polynomial IntermediateField NumberField IsCyclotomicExtension MetaMathlibExt

example {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {24} ℚ K]
    (z : K) (hz : IsPrimitiveRoot z 24) : NumberField.discr ℚ⟮z+z⁻¹⟯ = 2304 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ :=
    the_four_even_characters_at_twenty_four_account_for_the_real_cyclotomic_discriminant z hz
  exact h
