/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.GastricMotilityCoupling
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the gastric motility network coupling

* In a chain of three cells, the end cell has one neighbour and the middle cell has two.
* A single cell has no neighbour, so the neighbour count of an end cell needs at least two cells.
* In a chain of two cells with ICC voltages `1` and `0` and unit electrical coupling, the
  electrical current of the first cell is `1`, and every other coordinate is `0` when the other
  coefficients and states are zero.
-/

namespace DomainsTest.Biology.Physiology.GastricMotilityCoupling

open WantedExt.Biology.GastricMotilityCouplingWanted
open scoped NNReal

example : (chainNeighbours 3 0).card = 1 := by
  rw [card_chainNeighbours (by norm_num)]; rfl

example : (chainNeighbours 3 1).card = 2 := by
  rw [card_chainNeighbours (by norm_num)]; rfl

/-- A single cell has no neighbour, so the count `1` for end cells needs at least two cells. -/
example : (chainNeighbours 1 0).card = 0 := by decide

/-- The coupling map of a two-cell chain with ICC voltages `1` and `0`, unit electrical coupling
and every other coefficient and state zero. -/
example :
    (electricalAndSecondMessengerCoupling 2 le_rfl 1 0 0 0 0 ![1, 0] 0 0 0).1 0 =
      (1, 0, 0, 0, 0) := by
  have h : chainNeighbours 2 0 = {1} := by decide
  rw [(electricalAndSecondMessengerCoupling 2 le_rfl 1 0 0 0 0 ![1, 0] 0 0 0).2.2 0, h]
  simp

end DomainsTest.Biology.Physiology.GastricMotilityCoupling
