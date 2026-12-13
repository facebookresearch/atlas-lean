/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BurstDeletionCommonReportCore
public meta import MathlibExt.Combinatorics.Words.BurstDeletionCommonReportCore

open BurstCore
private def u (i : Nat) := decide (2≤i)
private def v (i : Nat) := decide (1≤i)
-- Two distinct common reports already occur by moving the same length-two cut.
example : cut 2 2 u 0=cut 2 2 v 0 ∧ cut 2 2 u 1=cut 2 2 v 1 ∧ cut 2 2 u 0≠cut 2 2 u 1 := by decide
-- A width-four burst may yield more than the two outputs possible at width one.
example : ∃ u v : Nat → Bool,(∃ j<8,u j≠v j) ∧ ∃ f : Fin 4 → (Fin 4 → Bool),
    Function.Injective f ∧ ∀ j,cut 4 4 u j.val=f j ∧ cut 4 4 v j.val=f j := many 4 (by decide)
