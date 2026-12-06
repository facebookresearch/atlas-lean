/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.WangTiles

/-! # Tests for Wang tiles and valid tilings -/

open Cslib.Decidability WangTile

namespace CSLibExtTest.Computability.Decidability.WangTiles

private def blank : WangTile Bool := ⟨false, false, false, false⟩
private def badEast : WangTile Bool := ⟨false, true, false, false⟩

private def mono : Finset (WangTile Bool) := {blank}
private def constant : ℤ × ℤ → mono := fun _ => ⟨blank, by simp [mono]⟩

private theorem constant_valid : IsValid constant :=
  (isValid_iff constant).mpr ⟨fun _ => rfl, fun _ => rfl⟩

private theorem constant_periodic : IsDoublyPeriodic constant :=
  (isDoublyPeriodic_iff constant).mpr ⟨(1, 0), (0, 1), by decide, fun _ => rfl, fun _ => rfl⟩

example : ¬IsAperiodic mono := not_isAperiodic_of_periodic constant_valid constant_periodic

example : IsNWDeterministic mono := by
  apply (isNWDeterministic_iff mono).mpr
  intro s t _ _
  have hs : s.1 = blank := by simpa [mono] using s.property
  have ht : t.1 = blank := by simpa [mono] using t.property
  exact Subtype.ext (hs.trans ht.symm)

private def pair : Finset (WangTile Bool) := {blank, badEast}
private def b : pair := ⟨blank, by simp [pair]⟩
private def e : pair := ⟨badEast, by simp [pair]⟩

example : ¬IsNWDeterministic pair := by
  intro h
  have he := (isNWDeterministic_iff pair).mp h b e rfl rfl
  exact (by decide : false ≠ true) (congrArg (fun x : pair => x.1.east) he)

example : ¬IsValidAt (fun _ => e) (0, 0) := by
  intro h
  exact (by decide : true ≠ false) ((isValidAt_iff (fun _ => e) (0, 0)).mp h).2.2.1

section

local instance (T : Finset (WangTile Bool)) : TopologicalSpace T := ⊥
local instance (T : Finset (WangTile Bool)) : DiscreteTopology T := ⟨rfl⟩

example : constant ∈ (subshift mono).carrier := (mem_subshift_iff constant).mpr constant_valid

example : (fun _ => e) ∉ (subshift pair).carrier := by
  intro h
  have hm := (isValid_iff _).mp ((mem_subshift_iff _).mp h)
  exact (by decide : true ≠ false) (hm.2 (0, 0))

private def badNorth : WangTile Bool := ⟨true, false, false, false⟩
private def northOnly : Finset (WangTile Bool) := {badNorth}
private def northMismatch : ℤ × ℤ → northOnly := fun _ => ⟨badNorth, by simp [northOnly]⟩

example : northMismatch ∉ (subshift northOnly).carrier := by
  intro h
  have hm := (isValid_iff _).mp ((mem_subshift_iff northMismatch).mp h)
  exact (by decide : true ≠ false) (hm.1 (0, 0))

example : (subshift (∅ : Finset (WangTile Bool))).carrier = ∅ := by
  ext t
  exact (Finset.notMem_empty _ (t 0).2).elim

end

-- A single horizontal stripe gives one independent period, not two.
private def stripe (p : ℤ × ℤ) : pair := if p.2 = 0 then b else e

example (p : ℤ × ℤ) : stripe (p + (1, 0)) = stripe p := by simp [stripe]

example : ¬IsDoublyPeriodic stripe := by
  intro h
  obtain ⟨u, v, hdet, hu, hv⟩ := (isDoublyPeriodic_iff stripe).mp h
  have hplane (w : ℤ × ℤ) (hw : ∀ p, stripe (p + w) = stripe p) : w.2 = 0 := by
    by_contra hne
    have he : e = b := by simpa [stripe, hne] using hw (0, 0)
    exact (by decide : true ≠ false) (congrArg (fun x : pair => x.1.east) he)
  exact hdet (by simp [hplane u hu, hplane v hv])

-- Check the square witnesses directly before using the compactness criterion.
private theorem mono_squares (n : ℕ) : ∃ t : square n → mono, IsValidOn t := by
  let tile : mono := ⟨blank, by simp [mono]⟩
  exact ⟨fun _ => tile, (isValidOn_iff (fun _ : square n => tile)).mpr
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

example : ∃ t : ℤ × ℤ → mono, IsValid t := (exists_valid_iff_squares mono).mpr mono_squares

-- The empty alphabet of tiles does not even tile the radius-zero square.
example : ¬∃ t : square 0 → (∅ : Finset (WangTile Bool)), IsValidOn t := by
  rintro ⟨t, -⟩
  exact Finset.notMem_empty _ (t ⟨(0, 0), origin_mem_square 0⟩).2

end CSLibExtTest.Computability.Decidability.WangTiles
