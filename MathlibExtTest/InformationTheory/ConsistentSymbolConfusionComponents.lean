/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConsistentSymbolConfusionComponents
import Mathlib.Tactic

/-! # Common reports under symbol-consistent substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where words disagree. Symbol consistency across occurrences and the least joint substitution charge are derived here. -/

namespace ConsistentSymbolConfusionComponentsTest
open MathlibExt.InformationTheory.ConsistentSymbolConfusionComponents
example (r : Fin 3 → Bool) (h : consistent (fun i ↦ decide (i=0)) (fun i ↦ decide (i=2)) r) :
    r 0=r 2 := by
  exact (h 0 1 (Or.inr (by decide))).trans (h 1 2 (Or.inl (by decide)))
end ConsistentSymbolConfusionComponentsTest
