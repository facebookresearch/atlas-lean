/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Interpolation
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Grid

/-!
# Interpolation at vertices and on cells

Draft. The interpolation takes the vertex values at the vertices, and on the cell of a real lift
`y` it is the convex combination of the two neighbouring vertex values with weight
`y m - ⌊y m⌋`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Interpolation

namespace Interp2

variable {m : ℕ+}

theorem trait_idx (l : ℤ) : trait m (idx m l) = (((l : ℝ) * spacing m : ℝ) : Trait) := by
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  have hmod := Int.emod_nonneg l hm.ne'
  unfold trait idx
  simp only
  have hc : (((l % (m : ℤ)).toNat : ℕ) : ℝ) = (l : ℝ) - (l / (m : ℤ) : ℤ) * (m : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod, Int.emod_def]; push_cast; ring
  rw [hc]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [show ((l : ℝ) - (l / (m : ℤ) : ℤ) * (m : ℝ)) * spacing m =
    l * spacing m - ((l / (m : ℤ) : ℤ) : ℝ) by unfold spacing; field_simp]
  rw [AddCircle.coe_sub]
  have : (((l / (m : ℤ) : ℤ) : ℝ) : Trait) = 0 := by
    rw [← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [this, sub_zero]

theorem idx_val (i : Fin (m : ℕ)) : idx m (i : ℤ) = i := by
  ext; simp only [idx]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.prop)]
  simp

theorem idx_add_one (l : ℤ) : idx m (l + 1) = idx m l + 1 := by
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast m.pos
  set r := l % (m : ℤ) with hr
  have h1 : 0 ≤ r := Int.emod_nonneg l hm.ne'
  have h2 : r < m := Int.emod_lt_of_pos l hm
  ext
  simp only [idx, Fin.val_add]
  rcases Nat.lt_or_ge 1 (m : ℕ) with h | h
  · rw [Fin.val_one', Nat.mod_eq_of_lt h]
    have hm1 : (1 : ℤ) % (m : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast h)
    rw [Int.add_emod, ← hr, hm1]
    rcases lt_or_eq_of_le (show r + 1 ≤ m by omega) with h3 | h3
    · rw [Int.emod_eq_of_lt (by omega) h3]
      have : (r.toNat + 1) % (m : ℕ) = r.toNat + 1 := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
    · rw [h3, Int.emod_self]
      have : r.toNat + 1 = (m : ℕ) := by omega
      rw [this, Nat.mod_self]; rfl
  · have hm1 : (m : ℕ) = 1 := le_antisymm h m.pos
    simp [hm1]

/-- At a vertex, the interpolation is the vertex value. -/
theorem interpolate_trait (v : Fin (m : ℕ) → ℝ) (i : Fin (m : ℕ)) :
    interpolate m v (trait m i) = v i := by
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  have h := interpolate_coe v ((i : ℕ) * spacing m)
  unfold trait
  rw [h, lift_eq_affine_of_mem v (l := ((i : ℕ) : ℤ)) (by unfold spacing; field_simp; rfl)
    (by unfold spacing; field_simp; push_cast; linarith)]
  unfold affine
  have : (i : ℕ) * spacing m * (m : ℝ) - (((i : ℕ) : ℤ) : ℝ) = 0 := by
    unfold spacing; field_simp; push_cast; ring
  rw [this, sub_zero, one_mul, zero_mul, add_zero]
  exact congrArg v (idx_val i)

end Interp2

end WantedExt.Biology.HamiltonJacobiLimitWanted
