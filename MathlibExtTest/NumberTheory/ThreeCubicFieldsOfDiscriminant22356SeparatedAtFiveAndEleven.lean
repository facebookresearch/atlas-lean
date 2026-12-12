/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeCubicFieldsOfDiscriminant22356SeparatedAtFiveAndEleven

open MetaMathlibExt Polynomial

example (K : Fin 3 → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (pres : ∀ i, AdjoinRoot (X ^ 3 - C ((![18, 36, 54] : Fin 3 → ℤ) i) * X -
      C ((![6, 78, 150] : Fin 3 → ℤ) i)) ≃+* NumberField.RingOfIntegers (K i)) :
    IsEmpty (K 0 ≃ₐ[ℚ] K 1) :=
  (three_cubic_fields_of_discriminant_22356_separated_at_five_and_eleven K pres).2.1 0 1 (by decide)
