/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.FixedPanelCacheBankBlindClasses
public meta import CSLibExt.Computability.Machines.FixedPanelCacheBankBlindClasses

import Mathlib.Tactic
open CachePanel Finset
private def bank : Finset (Fin 5) := {0,1,2}
example : miss bank 2 {0,1} ∧ ¬miss bank 2 {0,3} := by unfold miss; decide
example : ∀ S ∈ (univ : Finset (Fin 5)).powersetCard 4, miss bank 2 S := by unfold miss; decide
