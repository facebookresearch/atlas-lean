/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.LaminarMarkInventoryRepairBand
public meta import MathlibExt.Combinatorics.Words.LaminarMarkInventoryRepairBand

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
open MarkBand Finset
private def reports : Finset (Finset (Fin 4)) := {(univ : Finset (Fin 4)),{0,1},{2,3}}
private def target : Finset (Fin 4) := {0,2}
example : ∀ n : Fin 3, ∃ v : Finset (Fin 4), fit reports target v ∧ (v ∩ target).card=n.val := by
  unfold fit; decide
