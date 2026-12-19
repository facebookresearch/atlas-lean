/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicRootClustersInTheThirteenthQuartic

import Mathlib.Tactic

open MetaMathlibExt Polynomial NumberField

example : Irreducible (X ^ 4 + 13 * X + 39 : ℚ[X]) ∧
    Irreducible (X ^ 4 + X ^ 3 + 2 * X ^ 2 - 4 * X + 3 : ℚ[X]) := by
  obtain ⟨a, b, _, _, _, _, ha, hb, _, _⟩ := least_power_index_thirteenth_quartic.2.2.2.2.1
  rw [← hb, ← ha]
  exact ⟨minpoly.irreducible (RingOfIntegers.isIntegral_coe _).tower_top,
    minpoly.irreducible (RingOfIntegers.isIntegral_coe _).tower_top⟩

example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ a b : ℤ_[3], a ≠ b ∧ a ^ 4 + 13 * a + 39 = 0 ∧ b ^ 4 + 13 * b + 39 = 0 ∧
      PadicInt.toZModPow 3 a = 5 ∧ PadicInt.toZModPow 3 b = 14 := by
  intro h
  obtain ⟨r, inj, roots, red, _, _⟩ := three_adic_root_clusters_thirteenth_quartic
  exact ⟨r 0, r 2, fun e ↦ (by decide : (0 : Fin 4) ≠ 2) (inj e),
    (roots _).mpr ⟨0, rfl⟩, (roots _).mpr ⟨2, rfl⟩, red 0, red 2⟩
