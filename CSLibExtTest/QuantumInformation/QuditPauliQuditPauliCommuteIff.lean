/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.QuditPauliQuditPauliCommuteIff
import Mathlib.Tactic.NormNum

/-!
# Tests for qudit Pauli commutation

Tests of `MathlibExt.QuantumInformation.QuditPauliWanted.qudit_pauli_commute_iff` over `ZMod 3`
cover a shift and clock on the same site, operators on distinct sites, and cancellation of
nonzero site contributions. Nonzero scalar phases exercise phase independence.
-/

open scoped Matrix

namespace CSLibExtTest.QuantumInformation.QuditPauliQuditPauliCommuteIff

open MathlibExt.QuantumInformation.QuditPauli
open MathlibExt.QuantumInformation.QuditPauliWanted

example : ¬ Commute
    (omega 3 ^ (1 : ZMod 3).val • quditPauli 3 ![(1 : ZMod 3)] 0)
    (omega 3 ^ (2 : ZMod 3).val • quditPauli 3 0 ![(1 : ZMod 3)]) := by
  rw [qudit_pauli_commute_iff 3 (ZMod 3) 1]
  norm_num [Algebra.trace_self_apply, dotProduct, Fin.sum_univ_one]

example : Commute
    (omega 3 ^ (1 : ZMod 3).val • quditPauli 3 ![(1 : ZMod 3), 0] 0)
    (omega 3 ^ (2 : ZMod 3).val • quditPauli 3 0 ![(0 : ZMod 3), 1]) := by
  apply (qudit_pauli_commute_iff 3 (ZMod 3) 2 _ _ _ _ _ _).mpr
  norm_num [Algebra.trace_self_apply, dotProduct, Fin.sum_univ_two]

example : Commute
    (omega 3 ^ (2 : ZMod 3).val •
      quditPauli 3 ![(1 : ZMod 3), 0] ![(0 : ZMod 3), 1])
    (omega 3 ^ (1 : ZMod 3).val •
      quditPauli 3 ![(0 : ZMod 3), 1] ![(1 : ZMod 3), 0]) := by
  apply (qudit_pauli_commute_iff 3 (ZMod 3) 2 _ _ _ _ _ _).mpr
  norm_num [Algebra.trace_self_apply, dotProduct, Fin.sum_univ_two]

end CSLibExtTest.QuantumInformation.QuditPauliQuditPauliCommuteIff
