/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheTwoRamifiedIdealFibersOfTheQuarticOfDiscriminant117

open NumberField MetaMathlibExt Module
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (h : a ^ 4 + 2 * a ^ 2 + 3 * a + 1 = 0) (b : Basis (Fin 4) ℚ K)
    (E : ∀ i : Fin 4, b i = (a : K) ^ i.val) :
    Algebra.adjoin ℤ {a} = ⊤ ∧ NumberField.discr K = 117 := by
  have r := the_two_ramified_ideal_fibers_of_the_quartic_of_discriminant_117 a h b E
  exact ⟨r.1,r.2.1⟩
