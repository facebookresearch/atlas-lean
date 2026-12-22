/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RelabelledWordErrorDistance
import Mathlib.Tactic

/-! # Substitutions after global alphabet relabeling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses ordinary relative Hamming distance and open balls. The assignment formula and noisy orbit criterion use closed integer budgets and are derived here. -/

open MathlibExt.InformationTheory.RelabelledWordErrorDistance Finset
namespace RelabelledWordErrorDistanceTest
-- The words disagree everywhere except the first site. After swapping binary labels
-- they disagree only at the first site. A single substitution therefore gives ambiguity.
private def x : Fin 4 → Bool := ![false,false,true,true]
private def y : Fin 4 → Bool := ![false,true,false,false]
example : hammingDist x y = 3 ∧ dist x y = 1 := by decide +kernel
example : ∃ (σ τ : Equiv.Perm Bool) (z : Fin 4 → Bool),
    hammingDist (σ ∘ x) z ≤ 1 ∧ hammingDist (τ ∘ y) z ≤ 0 :=
  (confusion x y 1 0).mpr (by decide +kernel)
end RelabelledWordErrorDistanceTest
