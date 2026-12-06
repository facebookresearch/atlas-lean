/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GridTilingComputations
import MathlibExt.Combinatorics.Enumerative.TilingOrbitProduct
import Mathlib.Tactic.FinCases

/-! # Checks for the orbit-product formula for fixed tilings -/

namespace MetaMathlibExt

private def cellSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem cellSwap_orbit (c : Fin 3) {s : Finset (Fin 3)}
    (hc : c ∈ s) (hs : cellSwap.IsCycleOn (s : Set (Fin 3))) : permOrbit cellSwap c = s := by
  ext d
  rw [mem_permOrbit_iff_sameCycle]
  constructor
  · intro hd
    obtain ⟨n, rfl⟩ := hd.exists_nat_pow_eq
    exact hs.1.mapsTo.perm_pow n hc
  · intro hd
    exact hs.2 hc (y := d) hd

-- Swapping 0 and 1 gives one two-cycle and leaves the third cell alone.
example : permOrbits cellSwap = {{0, 1}, {2}} := by
  have h01 : cellSwap.IsCycleOn (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    simpa only [cellSwap, Finset.coe_insert, Finset.coe_singleton] using
      (Equiv.Perm.isCycleOn_swap (a := (0 : Fin 3)) (b := 1))
  have h2 : cellSwap.IsCycleOn (({2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [Finset.coe_singleton, Equiv.Perm.isCycleOn_singleton]
    decide
  have orbit0 : permOrbit cellSwap 0 = {0, 1} := cellSwap_orbit 0 (by decide) h01
  have orbit1 : permOrbit cellSwap 1 = {0, 1} := cellSwap_orbit 1 (by decide) h01
  have orbit2 : permOrbit cellSwap 2 = {2} := cellSwap_orbit 2 (by decide) h2
  ext s
  rw [mem_permOrbits_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · exact Or.inl orbit0
    · exact Or.inl orbit1
    · exact Or.inr orbit2
  · rintro (rfl | rfl)
    · exact ⟨0, orbit0⟩
    · exact ⟨2, orbit2⟩

-- The fixed cell must use tile 2; either swapped tile or tile 2 can start the two-cycle.
private theorem swap_count : fixedTilingCount cellSwap (Equiv.swap (0 : Fin 3) 1) = 3 := by
  rw [fixedTilingCount_eq_card_filter]
  decide +kernel

private def threeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

-- On a three-cycle of cells, any of the three designs can start the cycle.
example : fixedTilingCount threeCycle threeCycle = 3 := by
  rw [fixedTilingCount_eq_card_filter]
  decide +kernel

-- The design three-cycle leaves no tile for the fixed cell, so there are no tilings.
example : fixedTilingCount cellSwap threeCycle = 0 := by
  rw [fixedTilingCount_eq_card_filter]
  decide +kernel

-- With no cells or designs, the empty assignment is the one fixed tiling.
example : fixedTilingCount (1 : Equiv.Perm (Fin 0)) (1 : Equiv.Perm (Fin 0)) = 1 := by
  rw [fixedTilingCount_eq_card_filter]
  decide +kernel

example : permOrbits (1 : Equiv.Perm (Fin 0)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨c, _⟩ := mem_permOrbits_iff.mp hs
  exact Fin.elim0 c

-- A client can now evaluate the orbit product from the independent finite count.
example : (∏ θ ∈ permOrbits cellSwap, tileFixedCount (Equiv.swap (0 : Fin 3) 1) θ.card) = 3 :=
  (fixedTilingCount_eq_orbit_product cellSwap (Equiv.swap (0 : Fin 3) 1)).symm.trans swap_count

end MetaMathlibExt
