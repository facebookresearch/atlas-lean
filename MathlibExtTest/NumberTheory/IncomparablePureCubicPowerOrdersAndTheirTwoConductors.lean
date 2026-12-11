/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncomparablePureCubicPowerOrdersAndTheirTwoConductors

open MetaMathlibExt Ideal

example {S : Type*} [CommRing S] (a b : S) (B : Module.Basis (Fin 3) ℤ S)
    (basis : ⇑B = ![1, a, b]) (A : a ^ 2 = 2 * b) (D : b ^ 2 = 3 * a) (C : a * b = 6) :
    (Algebra.adjoin ℤ {a}).toSubring.toAddSubgroup.index = 2 ∧
    (Algebra.adjoin ℤ {b}).toSubring.toAddSubgroup.index = 3 := by
  obtain ⟨_,_,i,j,_⟩ :=
    incomparable_pure_cubic_power_orders_and_their_two_conductors a b B basis A D C
  exact ⟨i,j⟩
