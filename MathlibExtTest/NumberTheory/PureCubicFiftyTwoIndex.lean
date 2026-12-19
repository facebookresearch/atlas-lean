/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PureCubicFiftyTwoIndex

open NumberField

/-- With a nonzero translation and both cubic terms, the power order of `3 + α + 2β` has additive
index `|2·1³ - 13·2³| = 102`. -/
example {K : Type*} [Field K] [NumberField K] (d : Module.Basis (Fin 3) ℤ (𝓞 K)) (h₀ : d 0 = 1)
    (h₁ : d 1 ^ 3 = 52) (h₂ : d 1 ^ 2 = 2 * d 2) :
    AddSubgroup.index
      (Algebra.adjoin ℤ {(((3 : ℤ) : 𝓞 K) + (1 : ℤ) * d 1 + (2 : ℤ) * d 2)}).toSubring.toAddSubgroup
      = 102 :=
  ((pure_cubic_fifty_two_power_order_index_form d h₀ h₁ h₂).1 3 1 2 (by decide)).1.trans (by decide)

#print axioms NumberField.pure_cubic_fifty_two_power_order_index_form
