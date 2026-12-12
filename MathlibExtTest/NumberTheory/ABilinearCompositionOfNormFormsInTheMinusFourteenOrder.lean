/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ABilinearCompositionOfNormFormsInTheMinusFourteenOrder

open MetaMathlibExt Ideal

example :
    let R := Zsqrtd (-14)
    (span ({⟨5, 1⟩, ⟨2, 1⟩} : Set R)) * span {⟨4, 1⟩, ⟨2, -1⟩} = span {⟨6, 0⟩, ⟨0, 3⟩} :=
  a_bilinear_composition_of_norm_forms_in_the_minus_fourteen_order.1
