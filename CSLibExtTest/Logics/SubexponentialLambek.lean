/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SubexponentialLambek
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Fin

open Cslib.SubexponentialLambek

-- Only the larger label may contract; neither label may weaken or exchange.
private def twoLabels : Signature (Fin 2) where
  weakening := ∅
  contraction := Set.Ici 1
  exchange := ∅
  weakening_upper := isUpperSet_empty
  contraction_upper := IsUpperSet.Ici _
  exchange_upper := isUpperSet_empty
  inter_subset := fun _ h ↦ h.1

private abbrev F := Formula (Fin 2) Bool
private abbrev A : F := .atom true
private abbrev B : F := .atom false

-- Promotion from a higher label to a lower label works, not the other way around by this rule.
example : Derivable twoLabels [.bang 1 A] (.bang 0 A) := by
  apply Derivable.promote (Γ := [(1, A)])
  · simp
  · exact Derivable.derelict (Γ₁ := []) (Γ₂ := []) (.ax A)

example : ¬ ∀ p ∈ ([(0, A)] : List (Fin 2 × F)), (1 : Fin 2) ≤ p.1 := by decide

-- The empty list of marked assumptions meets every promotion threshold.
example : Derivable twoLabels [] (.bang 1 (.unit : F)) :=
  Derivable.promote (Γ := []) (by simp) .unitR

-- The two copies can be separated by a different atom. Both choices of retained occurrence
-- are available without weakening or exchange.
private theorem twoCopies :
    Derivable twoLabels [.bang 1 A, B, .bang 1 A] (.prod (.prod A B) A) := by
  have single : Derivable twoLabels [.bang 1 A] A :=
    Derivable.derelict (Γ₁ := []) (Γ₂ := []) (.ax A)
  exact Derivable.prodR (Derivable.prodR single (.ax B)) single

private theorem one_contracts : (1 : Fin 2) ∈ twoLabels.contraction :=
  show (1 : Fin 2) ≤ 1 from le_rfl

example : Derivable twoLabels [.bang 1 A, B] (.prod (.prod A B) A) :=
  Derivable.contractLeft (Γ₁ := []) (Γ₂ := []) (Δ := [B]) (s := 1) one_contracts twoCopies

example : Derivable twoLabels [B, .bang 1 A] (.prod (.prod A B) A) :=
  Derivable.contractRight (Γ₁ := []) (Γ₂ := []) (Δ := [B]) (s := 1) one_contracts twoCopies

example : (0 : Fin 2) ∉ twoLabels.contraction ∧ (1 : Fin 2) ∉ twoLabels.exchange ∧
    (1 : Fin 2) ∉ twoLabels.weakening := by
  change (¬ (1 : Fin 2) ≤ 0) ∧ (¬ False) ∧ ¬ False
  decide
