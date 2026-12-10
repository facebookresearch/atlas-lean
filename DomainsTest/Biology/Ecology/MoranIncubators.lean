/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranIncubators
import Mathlib.Tactic.NormNum

/-!
# Tests for incubators

* For `r = 2`, the constant `β = 26 ⌈r² / (r - 1)⌉` is `104`.
* For `r = 2`, the dense incubator with parameter `1` (one star with `⌈2 √104⌉ = 21` leaves, and
  a clique of `104` vertices) is an incubator for the branching factor `⌊√·⌋`, and it is
  connected.
* For `r = 2`, the dense incubator with parameter `52²` has branching factor `52 ≥ β / r`, so
  Observation 8 bounds its number of vertices by `2 k r √β b(k)`.
-/

namespace DomainsTest.Biology.Ecology.MoranIncubators

open Domains.Biology.Ecology.MoranIncubators

theorem incubatorConst_two : incubatorConst 2 = 104 := by
  norm_num [incubatorConst]

example : IsIncubator 2 Nat.sqrt
      (denseGraph (1 ^ 2) ⌈2 * Real.sqrt (incubatorConst 2) * (1 : ℕ)⌉₊ (incubatorConst 2 * 1 ^ 2))
      (1 ^ 2) ∧
    (denseGraph (1 ^ 2) ⌈2 * Real.sqrt (incubatorConst 2) * (1 : ℕ)⌉₊
      (incubatorConst 2 * 1 ^ 2)).Connected := by
  obtain ⟨h1, h2⟩ := isIncubator_denseGraph_and_connected.{0} (r := 2) (by norm_num)
  exact ⟨h1 1 le_rfl, h2 _ _ (h1 1 le_rfl) (by simp)⟩

example :
    (Fintype.card ((Fin (52 ^ 2) × Fin ⌈2 * Real.sqrt (incubatorConst 2) * (52 : ℕ)⌉₊) ⊕
      (Fin (52 ^ 2) ⊕ Fin (incubatorConst 2 * 52 ^ 2))) : ℝ) ≤
      2 * (52 ^ 2 : ℕ) * 2 * Real.sqrt (incubatorConst 2) * Nat.sqrt (52 ^ 2) := by
  obtain ⟨h1, -⟩ := isIncubator_denseGraph_and_connected.{0} (r := 2) (by norm_num)
  have hb : (incubatorConst 2 : ℝ) / 2 ≤ Nat.sqrt (52 ^ 2) := by
    rw [incubatorConst_two, Nat.sqrt_eq' 52]
    norm_num
  exact (card_edgeFinset_div_card_bounds (by norm_num) (h1 52 (by norm_num)) hb).2.1

end DomainsTest.Biology.Ecology.MoranIncubators
