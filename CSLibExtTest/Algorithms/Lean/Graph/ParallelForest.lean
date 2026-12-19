/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.ParallelForest
meta import CSLibExt.Algorithms.Lean.Graph.ParallelForest

/-! # Unsorted high bits, equal-weight triangle, parallel edge, loop and an isolated component -/
open Cslib.Algorithms.Lean.ParallelForest
private def cell {n} (x y : Fin n) (w : Nat) : Fin n × Fin n × (Nat → Bool) :=
  (x,y,fun i => w.testBit (7-i))
private def data : Table 4 6 := fun i => match i.val with
  | 0 => cell 0 1 128 | 1 => cell 1 2 7 | 2 => cell 0 2 7 | 3 => cell 0 1 7
  | 4 => cell 2 1 7 | _ => cell 3 3 0
#guard !(select data 3 0)
#guard select data 3 1
#guard select data 3 2
#guard !(select data 3 3)
#guard !(select data 3 4)
#guard !(select data 3 5)
#guard widths data 3 == [288,144,72,36,768,384,192,96,96,384,192,96,384,192,96,6]
private def two : Table 3 2 := fun i => if i.val = 0 then cell 0 1 1 else cell 2 1 250
#guard select two 3 0 && select two 3 1
#guard (widths two 3).length == 14
#guard (widths (fun e : Fin 0 => e.elim0 : Table 0 0) 0).all (· == 0)
-- The heavy edge is first in input order. Rejecting it needs a four-edge lighter path,
-- not just a common neighbor. The other edges join consecutive vertices and all survive.
private def chain : Table 5 5 := fun i => match i.val with
  | 0 => (0,4,fun _ => true) | 1 => (0,1,fun _ => false) | 2 => (1,2,fun _ => false)
  | 3 => (2,3,fun _ => false) | _ => (3,4,fun _ => false)
#guard !(select chain 0 0)
#guard select chain 0 1 && select chain 0 2 && select chain 0 3 && select chain 0 4
-- A one in the top bit of a 256-bit weight dominates every lower bit of the rival.
private def wide : Table 2 2 := fun i => (0,1,fun j => if i.val = 0 then j == 0 else j != 0)
#guard !(select wide 8 0) && select wide 8 1
