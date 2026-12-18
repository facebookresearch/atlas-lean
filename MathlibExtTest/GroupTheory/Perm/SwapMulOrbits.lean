/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.SwapMulOrbits

/-!
# Tests for orbit counts under transpositions

Composing with the transposition of two points in different orbits merges those orbits, and
composing with that transposition again splits them; merging the classes of two unrelated points
of a setoid lowers the number of classes by one.
-/

namespace MathlibExtTest.SwapMulOrbits

open Equiv Equiv.Perm MetaMathlibExt

/-- `π * g` and `g * π` have the same number of cycles. -/
example : cycleQuotientCount (swap (0 : Fin 3) 1 * swap 1 2) =
    cycleQuotientCount (swap (1 : Fin 3) 2 * swap 0 1) :=
  cycleQuotientCount_mul_comm _ _

/-- Conjugation by `(0 1)` keeps the number of cycles. -/
example : cycleQuotientCount (swap (0 : Fin 3) 1 * swap 1 2 * (swap 0 1)⁻¹) =
    cycleQuotientCount (swap (1 : Fin 3) 2) :=
  cycleQuotientCount_conj _ _

/-- Merging the classes of `0` and `1` in the discrete setoid on `Fin 2`. -/
example : ((⊥ : Setoid (Fin 2)).mergePair 0 1).numClasses + 1 = (⊥ : Setoid (Fin 2)).numClasses :=
  Setoid.numClasses_mergePair _ (by show ¬ (0 : Fin 2) = 1; decide)

end MathlibExtTest.SwapMulOrbits
