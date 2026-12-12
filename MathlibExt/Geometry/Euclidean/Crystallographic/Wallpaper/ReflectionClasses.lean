/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes

/-!
# Integral groups with a reflection point group

For an integral plane group `Γ` whose point group is one of the four reflection classes `d1p`,
`d1c`, `d2p`, `d2c`, this file shows that `Γ` is conjugate by an affine automorphism to the
integral model of one of the wallpaper groups with that point group:

* `MathlibExt.Geometry.Wallpaper.affConj_of_pointGroup_eq_d1p`: `pm` or `pg`;
* `MathlibExt.Geometry.Wallpaper.affConj_of_pointGroup_eq_d1c`: `cm`;
* `MathlibExt.Geometry.Wallpaper.affConj_of_pointGroup_eq_d2p`: `pmm`, `pmg` or `pgg`;
* `MathlibExt.Geometry.Wallpaper.affConj_of_pointGroup_eq_d2c`: `cmm`.

The proofs normalize the cocycle of `Γ` by conjugating with a translation (and, for one case of
`d2p`, with the coordinate swap), using the cocycle identities at the reflections to see that the
remaining translation parts are half-integers.
-/

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

namespace Reflection

/-! ### Explicit matrices -/

/-- The reflection `diag(1, -1)`. -/
def mx : GL (Fin 2) ℤ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide +kernel, by decide +kernel⟩

/-- The coordinate swap `[[0, 1], [1, 0]]`. -/
def sw : GL (Fin 2) ℤ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide +kernel, by decide +kernel⟩

/-- The point reflection `-1`. -/
def negOne : GL (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, -1], !![-1, 0; 0, -1], by decide +kernel, by decide +kernel⟩

/-- The reflection `diag(-1, 1)`. -/
def negMx : GL (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide +kernel, by decide +kernel⟩

/-- The reflection `[[0, -1], [-1, 0]]`. -/
def negSw : GL (Fin 2) ℤ :=
  ⟨!![0, -1; -1, 0], !![0, -1; -1, 0], by decide +kernel, by decide +kernel⟩

/-- `mx` is an involution. -/
theorem mx_mul_mx : mx * mx = 1 := Units.ext (by decide +kernel)

/-- `sw` is an involution. -/
theorem sw_mul_sw : sw * sw = 1 := Units.ext (by decide +kernel)

/-- `-mx` is an involution. -/
theorem negMx_mul_negMx : negMx * negMx = 1 := Units.ext (by decide +kernel)

/-- `-sw` is an involution. -/
theorem negSw_mul_negSw : negSw * negSw = 1 := Units.ext (by decide +kernel)

/-- `(-1) * mx = -mx`. -/
theorem negOne_mul_mx : negOne * mx = negMx := Units.ext (by decide +kernel)

/-- `(-1) * sw = -sw`. -/
theorem negOne_mul_sw : negOne * sw = negSw := Units.ext (by decide +kernel)

/-- Conjugating `-1` by the swap. -/
theorem sw_inv_mul_negOne_mul_sw : sw⁻¹ * negOne * sw = negOne := Units.ext (by decide +kernel)

/-- Conjugating by the swap turns `mx` into `-mx`. -/
theorem sw_inv_mul_mx_mul_sw : sw⁻¹ * mx * sw = negMx := Units.ext (by decide +kernel)

/-- Conjugating by the swap turns `-mx` into `mx`. -/
theorem sw_inv_mul_negMx_mul_sw : sw⁻¹ * negMx * sw = mx := Units.ext (by decide +kernel)

/-! ### Coordinates -/

/-- The vector `(x, y)` of `E 2`. -/
noncomputable def vec2 (x y : ℝ) : E 2 :=
  WithLp.toLp 2 ![x, y]

/-- The first coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x :=
  rfl

/-- The second coordinate of `vec2 x y`. -/
@[simp]
theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y :=
  rfl

/-- A vector of `E 2` lies in `ℤ²` when both its coordinates are integers. -/
theorem mem_intLattice_iff_coord {v : E 2} :
    v ∈ intLattice ↔ (∃ m : ℤ, v 0 = m) ∧ ∃ n : ℤ, v 1 = n := by
  rw [mem_intLattice, Fin.forall_fin_two]

/-- First coordinate of `mx x`. -/
@[simp]
theorem intLinear_mx_zero (x : E 2) : intLinear mx x 0 = x 0 := by
  simp [intLinear_apply, Fin.sum_univ_two, mx]

/-- Second coordinate of `mx x`. -/
@[simp]
theorem intLinear_mx_one (x : E 2) : intLinear mx x 1 = -x 1 := by
  simp [intLinear_apply, Fin.sum_univ_two, mx]

/-- First coordinate of `sw x`. -/
@[simp]
theorem intLinear_sw_zero (x : E 2) : intLinear sw x 0 = x 1 := by
  simp [intLinear_apply, Fin.sum_univ_two, sw]

/-- Second coordinate of `sw x`. -/
@[simp]
theorem intLinear_sw_one (x : E 2) : intLinear sw x 1 = x 0 := by
  simp [intLinear_apply, Fin.sum_univ_two, sw]

/-- First coordinate of `-x`. -/
@[simp]
theorem intLinear_negOne_zero (x : E 2) : intLinear negOne x 0 = -x 0 := by
  simp [intLinear_apply, Fin.sum_univ_two, negOne]

/-- Second coordinate of `-x`. -/
@[simp]
theorem intLinear_negOne_one (x : E 2) : intLinear negOne x 1 = -x 1 := by
  simp [intLinear_apply, Fin.sum_univ_two, negOne]

/-- First coordinate of `-mx x`. -/
@[simp]
theorem intLinear_negMx_zero (x : E 2) : intLinear negMx x 0 = -x 0 := by
  simp [intLinear_apply, Fin.sum_univ_two, negMx]

/-- Second coordinate of `-mx x`. -/
@[simp]
theorem intLinear_negMx_one (x : E 2) : intLinear negMx x 1 = x 1 := by
  simp [intLinear_apply, Fin.sum_univ_two, negMx]

/-- First coordinate of `-sw x`. -/
@[simp]
theorem intLinear_negSw_zero (x : E 2) : intLinear negSw x 0 = -x 1 := by
  simp [intLinear_apply, Fin.sum_univ_two, negSw]

/-- Second coordinate of `-sw x`. -/
@[simp]
theorem intLinear_negSw_one (x : E 2) : intLinear negSw x 1 = -x 0 := by
  simp [intLinear_apply, Fin.sum_univ_two, negSw]

/-! ### Values of glide cocycles -/

/-- A glide cocycle vanishes at `1`. -/
theorem glideCocycle_one (v : E 2) : glideCocycle v 1 = 0 :=
  glideCocycle_of_det_eq_one (by simp)

/-- A glide cocycle vanishes at `-1`. -/
theorem glideCocycle_negOne (v : E 2) : glideCocycle v negOne = 0 := by
  refine glideCocycle_of_det_eq_one ?_
  rw [show (negOne : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, -1] from rfl, Matrix.det_fin_two_of]
  norm_num

/-- A glide cocycle takes its value at `mx`. -/
theorem glideCocycle_mx (v : E 2) : glideCocycle v mx = v := by
  refine glideCocycle_of_det_eq_neg_one ?_
  rw [show (mx : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] from rfl, Matrix.det_fin_two_of]
  norm_num

/-- A glide cocycle takes its value at `-mx`. -/
theorem glideCocycle_negMx (v : E 2) : glideCocycle v negMx = v := by
  refine glideCocycle_of_det_eq_neg_one ?_
  rw [show (negMx : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] from rfl, Matrix.det_fin_two_of]
  norm_num

/-- A glide cocycle takes its value at `sw`. -/
theorem glideCocycle_sw (v : E 2) : glideCocycle v sw = v := by
  refine glideCocycle_of_det_eq_neg_one ?_
  rw [show (sw : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] from rfl, Matrix.det_fin_two_of]
  norm_num

/-- A glide cocycle takes its value at `-sw`. -/
theorem glideCocycle_negSw (v : E 2) : glideCocycle v negSw = v := by
  refine glideCocycle_of_det_eq_neg_one ?_
  rw [show (negSw : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; -1, 0] from rfl, Matrix.det_fin_two_of]
  norm_num

/-- The cocycle of `pm`. -/
theorem cocycle_pm :
    WallpaperType.pm.cocycle = glideCocycle (halfVec 0 0) := rfl

/-- The cocycle of `pg`. -/
theorem cocycle_pg :
    WallpaperType.pg.cocycle = glideCocycle (halfVec 1 0) := rfl

/-- The cocycle of `cm`. -/
theorem cocycle_cm :
    WallpaperType.cm.cocycle = glideCocycle (halfVec 0 0) := rfl

/-- The cocycle of `pmm`. -/
theorem cocycle_pmm :
    WallpaperType.pmm.cocycle = glideCocycle (halfVec 0 0) := rfl

/-- The cocycle of `pmg`. -/
theorem cocycle_pmg :
    WallpaperType.pmg.cocycle = glideCocycle (halfVec 1 0) := rfl

/-- The cocycle of `pgg`. -/
theorem cocycle_pgg :
    WallpaperType.pgg.cocycle = glideCocycle (halfVec 1 1) := rfl

/-- The cocycle of `cmm`. -/
theorem cocycle_cmm :
    WallpaperType.cmm.cocycle = glideCocycle (halfVec 0 0) := rfl

/-! ### The elements of the four classes -/

/-- The elements of the class `d1p` are `1` and `mx`. -/
theorem forall_mem_d1p {p : GL (Fin 2) ℤ → Prop} :
    (∀ A ∈ PointGroupClass.d1p.subgroup, p A) ↔ p 1 ∧ p mx := by
  refine ⟨fun h ↦ ⟨h 1 (one_mem _), h mx (PointGroupClass.mem_subgroup.2 (by decide +kernel))⟩,
    ?_⟩
  rintro ⟨h1, h2⟩ A hA
  rw [PointGroupClass.mem_subgroup] at hA
  simp only [PointGroupClass.elements, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with hA | hA
  · rw [show A = 1 from Units.ext (hA.trans Matrix.one_fin_two.symm)]; exact h1
  · rw [show A = mx from Units.ext hA]; exact h2

/-- The elements of the class `d1c` are `1` and `sw`. -/
theorem forall_mem_d1c {p : GL (Fin 2) ℤ → Prop} :
    (∀ A ∈ PointGroupClass.d1c.subgroup, p A) ↔ p 1 ∧ p sw := by
  refine ⟨fun h ↦ ⟨h 1 (one_mem _), h sw (PointGroupClass.mem_subgroup.2 (by decide +kernel))⟩,
    ?_⟩
  rintro ⟨h1, h2⟩ A hA
  rw [PointGroupClass.mem_subgroup] at hA
  simp only [PointGroupClass.elements, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with hA | hA
  · rw [show A = 1 from Units.ext (hA.trans Matrix.one_fin_two.symm)]; exact h1
  · rw [show A = sw from Units.ext hA]; exact h2

/-- The elements of the class `d2p` are `±1` and `±mx`. -/
theorem forall_mem_d2p {p : GL (Fin 2) ℤ → Prop} :
    (∀ A ∈ PointGroupClass.d2p.subgroup, p A) ↔ p 1 ∧ p negOne ∧ p mx ∧ p negMx := by
  refine ⟨fun h ↦ ⟨h 1 (one_mem _), h negOne (PointGroupClass.mem_subgroup.2 (by decide +kernel)),
    h mx (PointGroupClass.mem_subgroup.2 (by decide +kernel)),
    h negMx (PointGroupClass.mem_subgroup.2 (by decide +kernel))⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4⟩ A hA
  rw [PointGroupClass.mem_subgroup] at hA
  simp only [PointGroupClass.elements, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with hA | hA | hA | hA
  · rw [show A = 1 from Units.ext (hA.trans Matrix.one_fin_two.symm)]; exact h1
  · rw [show A = negOne from Units.ext hA]; exact h2
  · rw [show A = mx from Units.ext hA]; exact h3
  · rw [show A = negMx from Units.ext hA]; exact h4

/-- The elements of the class `d2c` are `±1` and `±sw`. -/
theorem forall_mem_d2c {p : GL (Fin 2) ℤ → Prop} :
    (∀ A ∈ PointGroupClass.d2c.subgroup, p A) ↔ p 1 ∧ p negOne ∧ p sw ∧ p negSw := by
  refine ⟨fun h ↦ ⟨h 1 (one_mem _), h negOne (PointGroupClass.mem_subgroup.2 (by decide +kernel)),
    h sw (PointGroupClass.mem_subgroup.2 (by decide +kernel)),
    h negSw (PointGroupClass.mem_subgroup.2 (by decide +kernel))⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4⟩ A hA
  rw [PointGroupClass.mem_subgroup] at hA
  simp only [PointGroupClass.elements, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with hA | hA | hA | hA
  · rw [show A = 1 from Units.ext (hA.trans Matrix.one_fin_two.symm)]; exact h1
  · rw [show A = negOne from Units.ext hA]; exact h2
  · rw [show A = sw from Units.ext hA]; exact h3
  · rw [show A = negSw from Units.ext hA]; exact h4

/-- Conjugation by the coordinate swap maps the class `d2p` onto itself. -/
theorem map_conj_sw_d2p :
    PointGroupClass.d2p.subgroup.map (MulAut.conj sw).toMonoidHom =
      PointGroupClass.d2p.subgroup := by
  have key : ∀ A ∈ PointGroupClass.d2p.subgroup, sw * A * sw⁻¹ ∈ PointGroupClass.d2p.subgroup := by
    rw [forall_mem_d2p]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have key' : ∀ A ∈ PointGroupClass.d2p.subgroup,
      sw⁻¹ * A * sw ∈ PointGroupClass.d2p.subgroup := by
    rw [forall_mem_d2p]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact PointGroupClass.mem_subgroup.2 (by decide +kernel)
  refine le_antisymm ?_ fun A hA ↦ ⟨sw⁻¹ * A * sw, key' A hA, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact key B hB
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

/-! ### Cocycle manipulations -/

variable {P P' : Subgroup (GL (Fin 2) ℤ)} {t t' : GL (Fin 2) ℤ → E 2}

/-- An integral group with point group `P` is the group of a cocycle on `P`. -/
theorem exists_eq_cocycleGroup_of_pointGroup_eq {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) (hP : pointGroup Γ = P) :
    ∃ t : GL (Fin 2) ℤ → E 2, ∃ ht : IsCocycle P t, Γ = cocycleGroup P t ht := by
  subst hP
  exact hΓ.exists_eq_cocycleGroup

/-- Conjugating by a translation, a cocycle group is conjugate to the group of any cocycle that
agrees with the translated cocycle modulo `ℤ²`. -/
theorem affConj_translate (ht : IsCocycle P t) (ht' : IsCocycle P t') (s : E 2)
    (h : ∀ A ∈ P, t A + s - intLinear A s - t' A ∈ intLattice) :
    AffConj (cocycleGroup P t ht) (cocycleGroup P t' ht') :=
  ⟨_, (conjBy_constVAdd_cocycleGroup ht s).trans (cocycleGroup_congr _ ht' h)⟩

/-- A version of `cocycleGroup_congr` that also rewrites the point group. -/
theorem cocycleGroup_congr' (ht : IsCocycle P t) (ht' : IsCocycle P' t') (hP : P = P')
    (h : ∀ A ∈ P', t A - t' A ∈ intLattice) :
    cocycleGroup P t ht = cocycleGroup P' t' ht' := by
  subst hP
  exact cocycleGroup_congr ht ht' h

end Reflection

open Reflection

variable {Γ : Subgroup (AffineGroup 2)}

/-- An integral group with point group `d1p` is affinely conjugate to `pm` or `pg`. -/
theorem affConj_of_pointGroup_eq_d1p (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d1p.subgroup) :
    AffConj Γ WallpaperType.pm.intModel ∨ AffConj Γ WallpaperType.pg.intModel := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_cocycleGroup_of_pointGroup_eq hΓ hP
  have h1 := ht.apply_one_mem
  have hm := ht mx (PointGroupClass.mem_subgroup.2 (by decide +kernel)) mx
    (PointGroupClass.mem_subgroup.2 (by decide +kernel))
  rw [mx_mul_mx] at hm
  simp only [mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, intLinear_mx_zero,
    intLinear_mx_one] at h1 hm
  obtain ⟨⟨e0, he0⟩, ⟨e1, he1⟩⟩ := h1
  obtain ⟨⟨k, hk⟩, -⟩ := hm
  obtain ⟨n, hn | hn⟩ := Int.even_or_odd' (k + e0)
  · have hn' : (k : ℝ) + e0 = 2 * n := by exact_mod_cast hn
    left
    have h : ∀ A ∈ PointGroupClass.d1p.subgroup,
        t A + vec2 0 (-t mx 1 / 2) - intLinear A (vec2 0 (-t mx 1 / 2)) -
          WallpaperType.pm.cocycle A ∈ intLattice := by
      rw [forall_mem_d1p]
      simp only [cocycle_pm, glideCocycle_one, glideCocycle_mx, intLinear_one,
        mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply,
        intLinear_mx_zero, intLinear_mx_one, vec2_apply_zero, vec2_apply_one,
        halfVec_apply_zero, halfVec_apply_one, Int.cast_zero]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨n, ?_⟩, 0, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.pm.isCocycle _ h
  · have hn' : (k : ℝ) + e0 = 2 * n + 1 := by exact_mod_cast hn
    right
    have h : ∀ A ∈ PointGroupClass.d1p.subgroup,
        t A + vec2 0 (-t mx 1 / 2) - intLinear A (vec2 0 (-t mx 1 / 2)) -
          WallpaperType.pg.cocycle A ∈ intLattice := by
      rw [forall_mem_d1p]
      simp only [cocycle_pg, glideCocycle_one, glideCocycle_mx, intLinear_one,
        mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply,
        intLinear_mx_zero, intLinear_mx_one, vec2_apply_zero, vec2_apply_one,
        halfVec_apply_zero, halfVec_apply_one, Int.cast_zero, Int.cast_one]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨n, ?_⟩, 0, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.pg.isCocycle _ h

/-- An integral group with point group `d1c` is affinely conjugate to `cm`. -/
theorem affConj_of_pointGroup_eq_d1c (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d1c.subgroup) :
    AffConj Γ WallpaperType.cm.intModel := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_cocycleGroup_of_pointGroup_eq hΓ hP
  have h1 := ht.apply_one_mem
  have hs := ht sw (PointGroupClass.mem_subgroup.2 (by decide +kernel)) sw
    (PointGroupClass.mem_subgroup.2 (by decide +kernel))
  rw [sw_mul_sw] at hs
  simp only [mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, intLinear_sw_zero,
    intLinear_sw_one] at h1 hs
  obtain ⟨⟨e0, he0⟩, ⟨e1, he1⟩⟩ := h1
  obtain ⟨⟨k, hk⟩, -⟩ := hs
  have h : ∀ A ∈ PointGroupClass.d1c.subgroup,
      t A + vec2 (-t sw 0) 0 - intLinear A (vec2 (-t sw 0) 0) -
        WallpaperType.cm.cocycle A ∈ intLattice := by
    rw [forall_mem_d1c]
    simp only [cocycle_cm, glideCocycle_one, glideCocycle_sw, intLinear_one,
      mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply,
      intLinear_sw_zero, intLinear_sw_one, vec2_apply_zero, vec2_apply_one,
      halfVec_apply_zero, halfVec_apply_one, Int.cast_zero]
    refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨0, ?_⟩, k + e0, ?_⟩ <;> push_cast <;> linarith
  exact affConj_translate ht WallpaperType.cm.isCocycle _ h

/-- An integral group with point group `d2p` is affinely conjugate to `pmm`, `pmg` or `pgg`. -/
theorem affConj_of_pointGroup_eq_d2p (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d2p.subgroup) :
    AffConj Γ WallpaperType.pmm.intModel ∨ AffConj Γ WallpaperType.pmg.intModel ∨
      AffConj Γ WallpaperType.pgg.intModel := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_cocycleGroup_of_pointGroup_eq hΓ hP
  have hmx : mx ∈ PointGroupClass.d2p.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hnm : negMx ∈ PointGroupClass.d2p.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hno : negOne ∈ PointGroupClass.d2p.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have h1 := ht.apply_one_mem
  have hmm := ht mx hmx mx hmx
  have hnn := ht negMx hnm negMx hnm
  have hom := ht negOne hno mx hmx
  rw [mx_mul_mx] at hmm
  rw [negMx_mul_negMx] at hnn
  rw [negOne_mul_mx] at hom
  simp only [mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, intLinear_mx_zero,
    intLinear_mx_one, intLinear_negMx_zero, intLinear_negMx_one, intLinear_negOne_zero,
    intLinear_negOne_one] at h1 hmm hnn hom
  obtain ⟨⟨e0, he0⟩, ⟨e1, he1⟩⟩ := h1
  obtain ⟨⟨k1, hk1⟩, -⟩ := hmm
  obtain ⟨-, ⟨k2, hk2⟩⟩ := hnn
  obtain ⟨⟨k3, hk3⟩, ⟨k4, hk4⟩⟩ := hom
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (k1 + e0) <;>
  obtain ⟨r, hr | hr⟩ := Int.even_or_odd' (k2 + e1)
  · -- `(0, 0)`: `pmm`
    have hm' : (k1 : ℝ) + e0 = 2 * m := by exact_mod_cast hm
    have hr' : (k2 : ℝ) + e1 = 2 * r := by exact_mod_cast hr
    left
    have h : ∀ A ∈ PointGroupClass.d2p.subgroup,
        t A + vec2 (-t negOne 0 / 2) (-t negOne 1 / 2) -
          intLinear A (vec2 (-t negOne 0 / 2) (-t negOne 1 / 2)) -
          WallpaperType.pmm.cocycle A ∈ intLattice := by
      rw [forall_mem_d2p]
      simp only [cocycle_pmm, glideCocycle_one, glideCocycle_negOne, glideCocycle_mx,
        glideCocycle_negMx, intLinear_one, mem_intLattice_iff_coord, PiLp.add_apply,
        PiLp.sub_apply, PiLp.zero_apply, intLinear_mx_zero, intLinear_mx_one,
        intLinear_negMx_zero, intLinear_negMx_one, intLinear_negOne_zero, intLinear_negOne_one,
        vec2_apply_zero, vec2_apply_one, halfVec_apply_zero, halfVec_apply_one, Int.cast_zero]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨⟨0, ?_⟩, 0, ?_⟩, ⟨⟨m, ?_⟩, -r - k4, ?_⟩,
        ⟨-m - k3, ?_⟩, r, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.pmm.isCocycle _ h
  · -- `(0, 1/2)`: conjugate by the swap to `pmg`
    have hm' : (k1 : ℝ) + e0 = 2 * m := by exact_mod_cast hm
    have hr' : (k2 : ℝ) + e1 = 2 * r + 1 := by exact_mod_cast hr
    right; left
    set s := vec2 (-t negOne 0 / 2) (-t negOne 1 / 2) with hs
    have h : ∀ A ∈ PointGroupClass.d2p.subgroup,
        intLinear sw (t (sw⁻¹ * A * sw) + s - intLinear (sw⁻¹ * A * sw) s) -
          WallpaperType.pmg.cocycle A ∈ intLattice := by
      rw [forall_mem_d2p]
      simp only [mul_one, inv_mul_cancel, sw_inv_mul_negOne_mul_sw, sw_inv_mul_mx_mul_sw,
        sw_inv_mul_negMx_mul_sw, hs, cocycle_pmg, glideCocycle_one, glideCocycle_negOne,
        glideCocycle_mx, glideCocycle_negMx, intLinear_one, mem_intLattice_iff_coord,
        PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, intLinear_sw_zero, intLinear_sw_one,
        intLinear_mx_zero, intLinear_mx_one, intLinear_negMx_zero, intLinear_negMx_one,
        intLinear_negOne_zero, intLinear_negOne_one, vec2_apply_zero, vec2_apply_one,
        halfVec_apply_zero, halfVec_apply_one, Int.cast_zero, Int.cast_one]
      refine ⟨⟨⟨e1, ?_⟩, e0, ?_⟩, ⟨⟨0, ?_⟩, 0, ?_⟩, ⟨⟨r, ?_⟩, -m - k3, ?_⟩,
        ⟨-r - k4 - 1, ?_⟩, m, ?_⟩ <;> push_cast <;> linarith
    exact (show AffConj _ _ from ⟨_, conjBy_constVAdd_cocycleGroup ht s⟩).trans
      ⟨affOfInt sw 0, (conjBy_affOfInt_cocycleGroup (ht.translate s) sw).trans
        (cocycleGroup_congr' _ WallpaperType.pmg.isCocycle map_conj_sw_d2p h)⟩
  · -- `(1/2, 0)`: `pmg`
    have hm' : (k1 : ℝ) + e0 = 2 * m + 1 := by exact_mod_cast hm
    have hr' : (k2 : ℝ) + e1 = 2 * r := by exact_mod_cast hr
    right; left
    have h : ∀ A ∈ PointGroupClass.d2p.subgroup,
        t A + vec2 (-t negOne 0 / 2) (-t negOne 1 / 2) -
          intLinear A (vec2 (-t negOne 0 / 2) (-t negOne 1 / 2)) -
          WallpaperType.pmg.cocycle A ∈ intLattice := by
      rw [forall_mem_d2p]
      simp only [cocycle_pmg, glideCocycle_one, glideCocycle_negOne, glideCocycle_mx,
        glideCocycle_negMx, intLinear_one, mem_intLattice_iff_coord, PiLp.add_apply,
        PiLp.sub_apply, PiLp.zero_apply, intLinear_mx_zero, intLinear_mx_one,
        intLinear_negMx_zero, intLinear_negMx_one, intLinear_negOne_zero, intLinear_negOne_one,
        vec2_apply_zero, vec2_apply_one, halfVec_apply_zero, halfVec_apply_one, Int.cast_zero,
        Int.cast_one]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨⟨0, ?_⟩, 0, ?_⟩, ⟨⟨m, ?_⟩, -r - k4, ?_⟩,
        ⟨-m - k3 - 1, ?_⟩, r, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.pmg.isCocycle _ h
  · -- `(1/2, 1/2)`: `pgg`
    have hm' : (k1 : ℝ) + e0 = 2 * m + 1 := by exact_mod_cast hm
    have hr' : (k2 : ℝ) + e1 = 2 * r + 1 := by exact_mod_cast hr
    right; right
    have h : ∀ A ∈ PointGroupClass.d2p.subgroup,
        t A + vec2 (-t negOne 0 / 2) (-t negOne 1 / 2) -
          intLinear A (vec2 (-t negOne 0 / 2) (-t negOne 1 / 2)) -
          WallpaperType.pgg.cocycle A ∈ intLattice := by
      rw [forall_mem_d2p]
      simp only [cocycle_pgg, glideCocycle_one, glideCocycle_negOne, glideCocycle_mx,
        glideCocycle_negMx, intLinear_one, mem_intLattice_iff_coord, PiLp.add_apply,
        PiLp.sub_apply, PiLp.zero_apply, intLinear_mx_zero, intLinear_mx_one,
        intLinear_negMx_zero, intLinear_negMx_one, intLinear_negOne_zero, intLinear_negOne_one,
        vec2_apply_zero, vec2_apply_one, halfVec_apply_zero, halfVec_apply_one,
        Int.cast_one]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨⟨0, ?_⟩, 0, ?_⟩, ⟨⟨m, ?_⟩, -r - k4 - 1, ?_⟩,
        ⟨-m - k3 - 1, ?_⟩, r, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.pgg.isCocycle _ h

/-- An integral group with point group `d2c` is affinely conjugate to `cmm`. -/
theorem affConj_of_pointGroup_eq_d2c (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d2c.subgroup) :
    AffConj Γ WallpaperType.cmm.intModel := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_cocycleGroup_of_pointGroup_eq hΓ hP
  have hsw : sw ∈ PointGroupClass.d2c.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hns : negSw ∈ PointGroupClass.d2c.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hno : negOne ∈ PointGroupClass.d2c.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have h1 := ht.apply_one_mem
  have hss := ht sw hsw sw hsw
  have hnn := ht negSw hns negSw hns
  have hos := ht negOne hno sw hsw
  rw [sw_mul_sw] at hss
  rw [negSw_mul_negSw] at hnn
  rw [negOne_mul_sw] at hos
  simp only [mem_intLattice_iff_coord, PiLp.add_apply, PiLp.sub_apply, intLinear_sw_zero,
    intLinear_sw_one, intLinear_negSw_zero, intLinear_negSw_one, intLinear_negOne_zero,
    intLinear_negOne_one] at h1 hss hnn hos
  obtain ⟨⟨e0, he0⟩, ⟨e1, he1⟩⟩ := h1
  obtain ⟨⟨k1, hk1⟩, -⟩ := hss
  obtain ⟨⟨k2, hk2⟩, -⟩ := hnn
  obtain ⟨⟨k3, hk3⟩, ⟨k4, hk4⟩⟩ := hos
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (k1 - k2 - k3 + k4)
  · have hm' : (k1 : ℝ) - k2 - k3 + k4 = 2 * m := by exact_mod_cast hm
    have h : ∀ A ∈ PointGroupClass.d2c.subgroup,
        t A + vec2 (-t negOne 0 / 2) (-t negOne 1 / 2) -
          intLinear A (vec2 (-t negOne 0 / 2) (-t negOne 1 / 2)) -
          WallpaperType.cmm.cocycle A ∈ intLattice := by
      rw [forall_mem_d2c]
      simp only [cocycle_cmm, glideCocycle_one, glideCocycle_negOne, glideCocycle_sw,
        glideCocycle_negSw, intLinear_one, mem_intLattice_iff_coord, PiLp.add_apply,
        PiLp.sub_apply, PiLp.zero_apply, intLinear_sw_zero, intLinear_sw_one,
        intLinear_negSw_zero, intLinear_negSw_one, intLinear_negOne_zero, intLinear_negOne_one,
        vec2_apply_zero, vec2_apply_one, halfVec_apply_zero, halfVec_apply_one, Int.cast_zero]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨⟨0, ?_⟩, 0, ?_⟩, ⟨⟨m, ?_⟩, k1 + e0 - m, ?_⟩,
        ⟨-m - k3, ?_⟩, -(k1 + e0 - m) - k4, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.cmm.isCocycle _ h
  · have hm' : (k1 : ℝ) - k2 - k3 + k4 = 2 * m + 1 := by exact_mod_cast hm
    have h : ∀ A ∈ PointGroupClass.d2c.subgroup,
        t A + vec2 (-t negOne 0 / 2 + 1 / 2) (-t negOne 1 / 2) -
          intLinear A (vec2 (-t negOne 0 / 2 + 1 / 2) (-t negOne 1 / 2)) -
          WallpaperType.cmm.cocycle A ∈ intLattice := by
      rw [forall_mem_d2c]
      simp only [cocycle_cmm, glideCocycle_one, glideCocycle_negOne, glideCocycle_sw,
        glideCocycle_negSw, intLinear_one, mem_intLattice_iff_coord, PiLp.add_apply,
        PiLp.sub_apply, PiLp.zero_apply, intLinear_sw_zero, intLinear_sw_one,
        intLinear_negSw_zero, intLinear_negSw_one, intLinear_negOne_zero, intLinear_negOne_one,
        vec2_apply_zero, vec2_apply_one, halfVec_apply_zero, halfVec_apply_one, Int.cast_zero]
      refine ⟨⟨⟨e0, ?_⟩, e1, ?_⟩, ⟨⟨1, ?_⟩, 0, ?_⟩, ⟨⟨m + 1, ?_⟩, k1 + e0 - m - 1, ?_⟩,
        ⟨-m - k3, ?_⟩, -(k1 + e0 - m - 1) - k4, ?_⟩ <;> push_cast <;> linarith
    exact affConj_translate ht WallpaperType.cmm.isCocycle _ h

end MathlibExt.Geometry.Wallpaper
