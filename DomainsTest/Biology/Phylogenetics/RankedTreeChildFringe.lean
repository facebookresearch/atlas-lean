/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.RankedTreeChildFringe
import Mathlib.Tactic.NormNum

/-! # Small ordered growth histories distinguishing the fringe patterns of Figure 3 -/

@[expose] public section

open RankedTreeChild

private def grow {k : ℕ} (h : History k) (a b : Fin (k + 1)) : History (k + 1) :=
  Fin.snoc h (a, b)

private def start : History 1 := fun _ => (0, 0)
private def split := grow start 0 0
private def retic := grow start 0 1

example : fringeCount false start = 1 ∧ fringeCount true start = 0 := by decide
example : fringeCount false retic = 0 ∧ fringeCount true retic = 1 := by decide
example : twoEventCount .aI split = 1 ∧ twoEventCount .aII retic = 1 := by decide
example : twoEventCount .bI (grow split 0 1) = 1 := by decide
example : twoEventCount .bII (grow retic 0 0) = 1 ∧
    twoEventCount .bIII (grow retic 2 2) = 1 := by decide
example : twoEventCount .bIV (grow retic 0 2) = 1 ∧
    twoEventCount .bV (grow retic 0 1) = 1 := by decide

private def reticWithOutside := grow split 0 1

example : twoEventCount .cI (grow reticWithOutside 0 2) = 1 ∧
    twoEventCount .cII (grow reticWithOutside 3 2) = 1 := by decide

-- Unrelated events may intervene; two different cherries can feed the same reticulation.
example : twoEventCount .bI (grow (grow split 1 1) 0 1) = 2 := by decide
-- A touched output destroys the occurrence, even if its slot number continues to be used.
example : twoEventCount .aII (grow retic 2 2) = 0 := by decide

example : tridentMean 4 = 19 / 24 := by
  have h := tridentMean_closed 5 (by decide)
  norm_num at h ⊢
  linarith
