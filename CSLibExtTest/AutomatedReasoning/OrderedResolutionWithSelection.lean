/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.AutomatedReasoning.OrderedResolutionWithSelection

/-! # Ordered resolution with selection -/

namespace CSLibExtTest.AutomatedReasoning.OrderedResolutionWithSelection

open Cslib.AutomatedReasoning.OrderedResolution
open Cslib.LogicProgramming.SLD (Atom)

variable {L : FirstOrder.Language} (ord : AtomOrdering L) (sel : SelectionFunction L)

/-- A negative literal is above the positive literal of its atom. -/
example (A : Atom L) : ord.LitGt (.neg A) (.pos A) := .neg_self A

/-- Selecting nothing is a selection function. -/
example : SelectionFunction L where
  sel _ := 0
  sel_le _ := Multiset.zero_le _
  sel_negative _ _ h := absurd h (Multiset.notMem_zero _)

/-- The empty clause set is saturated. -/
example : (resSel ord sel).Saturated ∅ := by
  rintro R (⟨P₁, hP₁, -⟩ | ⟨P, hP, -⟩)
  · exact hP₁
  · exact hP

/-- Saturation means containing every conclusion. -/
example (N : Set (Clause L)) :
    (resSel ord sel).Saturated N ↔ (resSel ord sel).conclusions N ⊆ N := Iff.rfl

/-- A clause with a selected literal has no ordered factor. -/
example (P R : Clause L) (h : sel.sel P ≠ 0) : ¬ IsOrderedFactor ord sel P R := by
  rintro ⟨-, -, -, -, -, -, -, hsel, -⟩
  exact h hsel

/-- A first premise with a selected literal has no ordered resolvent. -/
example (P₁ P₂ R : Clause L) (h : sel.sel P₁ ≠ 0) : ¬ IsOrderedResolvent ord sel P₁ P₂ R := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, hsel, -⟩
  exact h hsel

end CSLibExtTest.AutomatedReasoning.OrderedResolutionWithSelection
