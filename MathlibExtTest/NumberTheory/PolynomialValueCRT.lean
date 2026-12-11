/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialValueCRT

open Polynomial

#print axioms value_fiber_card_coprime

example (f : ℤ[X]) : (Set.range (fun x : ZMod 15 ↦ aeval x f)).ncard =
    (Set.range (fun x : ZMod 3 ↦ aeval x f)).ncard *
      (Set.range (fun x : ZMod 5 ↦ aeval x f)).ncard :=
  (value_fiber_card_coprime f 0 3 5 (by decide)).1
