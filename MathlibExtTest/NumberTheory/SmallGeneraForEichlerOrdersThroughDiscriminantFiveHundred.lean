/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallGeneraForEichlerOrdersThroughDiscriminantFiveHundred

import Mathlib

open Finset

example : (((Icc 2 500) ×ˢ (Icc 1 30)).filter (fun z : ℕ × ℕ ↦
    z.1.primeFactorsList.Nodup ∧ z.1.primeFactors.card % 2 = 0 ∧ z.1.Coprime z.2)).card = 2944 :=
  MetaMathlibExt.small_genera_for_eichler_orders_through_discriminant_five_hundred.1
