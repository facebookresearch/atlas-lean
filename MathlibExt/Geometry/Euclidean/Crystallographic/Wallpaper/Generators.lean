/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes

/-!
# Explicit generators of the plane point groups

This file names the elements of `GL₂(ℤ)` that generate the representative point groups of
`MathlibExt.Geometry.Wallpaper.PointGroupClass`, with their matrices as `simp` lemmas and the
relations between them used in the classification.

* Rotations: `MathlibExt.Geometry.Wallpaper.GL2.r2 = -1`, `r3`, `r4`, `r6` of orders 2, 3, 4, 6.
* Reflections: `MathlibExt.Geometry.Wallpaper.GL2.mx = diag(1, -1)`, `nmx = diag(-1, 1)`, the
  coordinate swap `sw` and `nsw = -sw`.
-/

@[expose] public section

namespace MathlibExt.Geometry.Wallpaper

namespace GL2

/-- The rotation `-1` of order 2. -/
def r2 : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, -1], !![-1, 0; 0, -1], by decide, by decide⟩

/-- The rotation `[[0, -1], [1, -1]]` of order 3. -/
def r3 : GL (Fin 2) ℤ := ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by decide, by decide⟩

/-- The rotation `[[0, -1], [1, 0]]` of order 4. -/
def r4 : GL (Fin 2) ℤ := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩

/-- The rotation `[[1, -1], [1, 0]]` of order 6. -/
def r6 : GL (Fin 2) ℤ := ⟨!![1, -1; 1, 0], !![0, 1; -1, 1], by decide, by decide⟩

/-- The reflection `[[1, 0], [0, -1]]`. -/
def mx : GL (Fin 2) ℤ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

/-- The reflection `[[-1, 0], [0, 1]]`. -/
def nmx : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩

/-- The reflection `[[0, 1], [1, 0]]` exchanging the coordinates. -/
def sw : GL (Fin 2) ℤ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- The reflection `[[0, -1], [-1, 0]]`. -/
def nsw : GL (Fin 2) ℤ := ⟨!![0, -1; -1, 0], !![0, -1; -1, 0], by decide, by decide⟩

/-- The matrix of `r2`. -/
@[simp] theorem val_r2 : (r2 : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, -1] := rfl

/-- The matrix of `r3`. -/
@[simp] theorem val_r3 : (r3 : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] := rfl

/-- The matrix of `r4`. -/
@[simp] theorem val_r4 : (r4 : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl

/-- The matrix of `r6`. -/
@[simp] theorem val_r6 : (r6 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := rfl

/-- The matrix of `mx`. -/
@[simp] theorem val_mx : (mx : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := rfl

/-- The matrix of `nmx`. -/
@[simp] theorem val_nmx : (nmx : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] := rfl

/-- The matrix of `sw`. -/
@[simp] theorem val_sw : (sw : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := rfl

/-- The matrix of `nsw`. -/
@[simp] theorem val_nsw : (nsw : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; -1, 0] := rfl

/-! Relations between the generators. -/

/-- `mx` is an involution. -/
theorem mx_mul_self : mx * mx = 1 := Units.ext (by decide)

/-- `nmx` is an involution. -/
theorem nmx_mul_self : nmx * nmx = 1 := Units.ext (by decide)

/-- `sw` is an involution. -/
theorem sw_mul_self : sw * sw = 1 := Units.ext (by decide)

/-- `nsw` is an involution. -/
theorem nsw_mul_self : nsw * nsw = 1 := Units.ext (by decide)

/-- `-mx = nmx`. -/
theorem r2_mul_mx : r2 * mx = nmx := Units.ext (by decide)

/-- `-sw = nsw`. -/
theorem r2_mul_sw : r2 * sw = nsw := Units.ext (by decide)

end GL2

end MathlibExt.Geometry.Wallpaper
