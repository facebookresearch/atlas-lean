/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MajorityRulePlusSupertree

open Finset Phylogenetics.MajorityRulePlus Cslib.Bioinformatics.Phylogenetics.Splits

/-! The input quartet omits the fifth taxon. Its local anchor is on the opposite side
from the plenary anchor, so only the reversed orientation witnesses the display. -/

private def quartet : InputTree (Fin 5) where
  leaves := {0, 1, 2, 3}
  anchor := 1
  splits := {{0, 3}}
  valid := by unfold IsTreeOn Compatible; decide

example : Represents 0 {{1, 2}} quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet] <;> decide

example : Represents 0 {{1, 2, 4}} quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet] <;> decide

example : ¬ Represents 0 {{1, 3}} quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet] <;> decide

example : ¬ Represents 0 ∅ quartet := by
  simp [Represents, IsTreeOn, Displays, Compatible, quartet] <;> decide
