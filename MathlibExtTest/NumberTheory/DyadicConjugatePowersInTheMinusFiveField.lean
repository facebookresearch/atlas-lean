/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicConjugatePowersInTheMinusFiveField

open MetaMathlibExt

example :
    let P := Ideal.span ({(2 : Zsqrtd (-5)), 1 + (⟨0, 1⟩ : Zsqrtd (-5))} : Set (Zsqrtd (-5)))
    ((⟨9, 11⟩ : Zsqrtd (-5)) ^ 4 - (⟨9, -11⟩ : Zsqrtd (-5)) ^ 4) ∈ P ^ 10 :=
  (minus_five_conjugate_power_dyadic_orders.1 4 (by decide) 10).mpr (by decide +kernel)
