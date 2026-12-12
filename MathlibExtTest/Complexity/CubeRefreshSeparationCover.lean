/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeRefreshSeparationCover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (n t : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1)
    (x : BoolCube n) (short : t < n) :
    let seen := fun w : Fin t → Fin n => univ.image w
    (∑ w : Fin t → Fin n, if seen w = univ then (∏ j, p (w j)) else 0) = 0 ∧
    (∑ S : Finset (Fin n), (-1:ℝ)^S.card*(1-(∑ i ∈ S, p i))^t) = 0 := by
  intro seen; have miss (w : Fin t → Fin n) : seen w ≠ univ := by
    intro eq; have le := card_image_le (s := (univ : Finset (Fin t))) (f := w)
    change (seen w).card ≤ _ at le; rw [eq] at le; simp at le; omega
  have e := (cube_refresh_separation_cover n t p hp unit x).2.1
  exact ⟨by simp [miss], by rw [←e]; change (∑ w, if seen w = univ then _ else _) = 0; simp [miss]⟩
