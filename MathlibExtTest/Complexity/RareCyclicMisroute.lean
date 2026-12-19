/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareCyclicMisroute
import Mathlib.Tactic

-- With five phases mix the identity and a rotation of the first three phases.
-- Compute overlap of the full joint ticket tables, including the illegal wrap.
private def actual (i j : ℕ) := (if i=j then 2 else 0)+(if (if i<3 then (i+1)%3 else i)=j then 2 else 0)
private def model (u i j : ℕ) := (if i=j then 4-u else 0)+(if (i+1)%5=j then u else 0)
private def overlap (u : ℕ) := ((List.range 5).map fun i => ((List.range 5).map fun j =>
  min (actual i j) (model u i j)).sum).sum

example : (List.range 5).map overlap=[14,14,14,9,4] ∧ actual 2 0=2 := by decide
