/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProperWidthDnfInterior
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (P : BoolCube n → Prop) (x : BoolCube n) (px : P x)
    (iso : ∀ i,¬ P (flipCoord x i)) :
    ¬ ∃ D : Finset (Finset (Fin n) × BoolCube n),(∀ t∈D,t.1.card<n) ∧
      (fun z => ∃ t∈D,∀ j∈t.1,z j=t.2 j)=P := by
  intro h; obtain ⟨i,e⟩ := (proper_width_dnf_interior P).2.2.mp h x px; exact iso i e
