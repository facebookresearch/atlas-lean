/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.CyclotomicIntersection

open CyclotomicField

example {L : Type*} [Field L] [CharZero L] (A B D : IntermediateField ℚ L)
    [IsCyclotomicExtension {12} ℚ A] [IsCyclotomicExtension {18} ℚ B]
    [IsCyclotomicExtension {6} ℚ D] : A ⊓ B = D := inf_eq_gcd_level 12 18 A B D

#print axioms inf_eq_gcd_level
