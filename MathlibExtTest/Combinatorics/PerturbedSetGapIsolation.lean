/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PerturbedSetGapIsolation
import Mathlib.Tactic

/-! # Robust gaps under coordinate isolation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Algorithm 2.7 and its matching-polynomial expansion, p. 16. Vadhan represents matchings by distinct determinant terms. The margin bound for perturbed subset objectives is a separate isolation result; no matching extraction or runtime bound is asserted. -/

open MathlibExt.Combinatorics.PerturbedSetGapIsolation Finset
namespace PerturbedSetGapIsolationTest
-- At grid size eight the three values 3,4,5 lie within distance one of four. The
-- pivot bound 2g+1 is attained in the interior and is smaller at a clipped endpoint.
example : #{z : Fin 8 | (3:ℤ) ≤ z.val ∧ (z.val:ℤ) ≤ 5}=3 ∧
    #{z : Fin 8 | (z.val:ℤ) ≤ 1}=2 := by decide +kernel
end PerturbedSetGapIsolationTest
