/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseInformationWidth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : ℝ) (rate : r∈Set.Ioo (0:ℝ) 1) (l : Fin 1 ↪ Finset (Fin n))
    (top : ∀ S : Finset (Fin n),r^S.card≤r^(l 0).card) :
    let E := fun h : Finset (Fin n) → ℝ => ∑ S,h S^2
    let loss := fun h y : Finset (Fin n) → ℝ => ∑ S,(r^S.card*h S-y S)^2
    ∀ (y : Finset (Fin n) → ℝ) (B : ℝ),(∀ h,E h≤1 → loss h y≤B) → (r^(l 0).card)^2≤B := by
  intro E loss y B bound
  have h := (cube_noise_information_width (k := 0) r rate l
    (fun j => by fin_cases j; exact le_rfl) (fun S _ => top S)).2
  exact h.2 ⟨0,fun _ => y,bound⟩
