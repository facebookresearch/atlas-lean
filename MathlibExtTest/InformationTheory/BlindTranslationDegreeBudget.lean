/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindTranslationDegreeBudget
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Blind translation groups of polynomial readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan describes univariate evaluation at field sites. The shift ambiguity of a pair of polynomial readouts and the budget for realizing it are local. -/

namespace BlindTranslationDegreeBudgetTest
open MathlibExt.InformationTheory.BlindTranslationDegreeBudget Polynomial

example : ∃ P Q : (ZMod 2)[X], IsCoprime P Q ∧ P.natDegree = 2 ∧ Q.natDegree = 4 ∧
    ∀ h : ZMod 2, blind P Q h ↔ h ∈ (Finset.univ : Finset (ZMod 2)) := by
  apply (budget Finset.univ (by decide) (Finset.mem_univ _)
    (fun _ _ _ _ ↦ Finset.mem_univ _) 2 4 (by decide) (by decide)).2
  decide

end BlindTranslationDegreeBudgetTest
