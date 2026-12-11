/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AMarkedSeventhCyclotomicElementAndItsSixConjugates

open MetaMathlibExt IntermediateField

example {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {7} ℚ K]
    {z : K} (h : IsPrimitiveRoot z 7) : ℚ⟮4 * z ^ 5 - 11 * z + 9⟯ = ⊤ :=
  (a_marked_seventh_cyclotomic_element_and_its_six_conjugates z h).2.1
