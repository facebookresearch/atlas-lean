/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.CocycleReduction

/-!
# Integral plane groups with a dihedral point group containing a rotation of order at least 3

An integral plane group whose point group is `d3a`, `d3b` or `d6` is affinely conjugate to the
integral model of `p31m`, `p3m1` or `p6m`; one whose point group is `d4` is affinely conjugate to
the integral model of `p4m` or of `p4g`.

Let `R` be the rotation and `M` the reflection generating the point group. A first translation
makes the cocycle `t` integral on the powers of `R`. Since `R M = M R⁻¹`, the vector `m = t M`
then satisfies `R m - m ∈ ℤ²`:

* for `d6`, `R - 1` is invertible over `ℤ`, so `m ∈ ℤ²`;
* for `d3b`, `M = [[0, -1], [-1, 0]]` and `m + M m ∈ ℤ²` give `m ∈ ℤ²`;
* for `d3a`, `m` is determined modulo `ℤ²` by `R m - m`, and a second translation by a vector
  `s` with `(1 - R) s ∈ ℤ²` makes it integral;
* for `d4`, `m` is `0` or `(1/2, 1/2)` modulo `ℤ²`, which gives `p4m` or `p4g`.
-/

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

variable {Γ : Subgroup (AffineGroup 2)}

/-- An integral group with point group `d6` is affinely conjugate to `p6m`. -/
theorem affConj_of_pointGroup_eq_d6 (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d6.subgroup) : AffConj Γ WallpaperType.p6m.intModel := by
  rw [WallpaperType.intModel_eq_of_glide_eq rfl]
  obtain ⟨t, ht, rfl⟩ := hΓ.exists_eq_cocycleGroup_of_pointGroup_eq hP
  refine affConj_of_rotation ht GL2.exists_sub_r6 fun u hu huR ↦ ?_
  have hR : GL2.r6 ∈ PointGroupClass.d6.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hM : GL2.sw ∈ PointGroupClass.d6.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hm := hu.sub_mem_intLattice_of_mul_eq hR hM (Subgroup.pow_mem _ hR 5)
    (Units.ext (by simp only [Units.val_mul, Units.val_pow_eq_pow_val]; decide +kernel)) huR
    (hu.mem_intLattice_pow hR huR 5)
  obtain ⟨p, hp⟩ := hm 0
  obtain ⟨q, hq⟩ := hm 1
  have hm0 : u GL2.sw 0 = ((q - p : ℤ) : ℝ) := by
    simp [Fin.sum_univ_two] at hp hq
    push_cast
    linarith
  have hm1 : u GL2.sw 1 = ((-p : ℤ) : ℝ) := by
    simp [Fin.sum_univ_two] at hp hq
    push_cast
    linarith
  refine affConj_of_generators hu isCocycle_zero hR hM
    (exists_eq_pow_or_of_forall_mem_elements (c := .d6) 6 (by decide +kernel)) 0
    (by simpa using huR) ?_
  simpa using mem_intLattice_of_eq hm0 hm1

/-- An integral group with point group `d3b` is affinely conjugate to `p3m1`. -/
theorem affConj_of_pointGroup_eq_d3b (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d3b.subgroup) :
    AffConj Γ WallpaperType.p3m1.intModel := by
  rw [WallpaperType.intModel_eq_of_glide_eq rfl]
  obtain ⟨t, ht, rfl⟩ := hΓ.exists_eq_cocycleGroup_of_pointGroup_eq hP
  refine affConj_of_rotation ht GL2.exists_sub_r3 fun u hu huR ↦ ?_
  have hR : GL2.r3 ∈ PointGroupClass.d3b.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hM : GL2.nsw ∈ PointGroupClass.d3b.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hm := hu.sub_mem_intLattice_of_mul_eq hR hM (Subgroup.pow_mem _ hR 2)
    (Units.ext (by simp only [Units.val_mul, Units.val_pow_eq_pow_val]; decide +kernel)) huR
    (hu.mem_intLattice_pow hR huR 2)
  have hi := hu.add_mem_intLattice_of_mul_self hM (Units.ext (by decide +kernel))
  obtain ⟨q, hq⟩ := hm 1
  obtain ⟨a, ha⟩ := hi 0
  have hm0 : u GL2.nsw 0 = ((2 * a - q : ℤ) : ℝ) := by
    simp [Fin.sum_univ_two] at hq ha
    push_cast
    linarith
  have hm1 : u GL2.nsw 1 = ((a - q : ℤ) : ℝ) := by
    simp [Fin.sum_univ_two] at hq ha
    push_cast
    linarith
  refine affConj_of_generators hu isCocycle_zero hR hM
    (exists_eq_pow_or_of_forall_mem_elements (c := .d3b) 3 (by decide +kernel)) 0
    (by simpa using huR) ?_
  simpa using mem_intLattice_of_eq hm0 hm1

/-- An integral group with point group `d3a` is affinely conjugate to `p31m`. -/
theorem affConj_of_pointGroup_eq_d3a (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d3a.subgroup) :
    AffConj Γ WallpaperType.p31m.intModel := by
  rw [WallpaperType.intModel_eq_of_glide_eq rfl]
  obtain ⟨t, ht, rfl⟩ := hΓ.exists_eq_cocycleGroup_of_pointGroup_eq hP
  refine affConj_of_rotation ht GL2.exists_sub_r3 fun u hu huR ↦ ?_
  have hR : GL2.r3 ∈ PointGroupClass.d3a.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hM : GL2.sw ∈ PointGroupClass.d3a.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hm := hu.sub_mem_intLattice_of_mul_eq hR hM (Subgroup.pow_mem _ hR 2)
    (Units.ext (by simp only [Units.val_mul, Units.val_pow_eq_pow_val]; decide +kernel)) huR
    (hu.mem_intLattice_pow hR huR 2)
  obtain ⟨p, hp⟩ := hm 0
  obtain ⟨q, hq⟩ := hm 1
  have hm0 : u GL2.sw 0 = (q - 2 * p) / 3 := by
    simp [Fin.sum_univ_two] at hp hq
    linarith
  have hm1 : u GL2.sw 1 = (-p - q) / 3 := by
    simp [Fin.sum_univ_two] at hp hq
    linarith
  obtain ⟨a₀, ha₀⟩ := huR 0
  obtain ⟨a₁, ha₁⟩ := huR 1
  refine affConj_of_generators hu isCocycle_zero hR hM
    (exists_eq_pow_or_of_forall_mem_elements (c := .d3a) 3 (by decide +kernel))
    (WithLp.toLp 2 ![2 * (2 * (p : ℝ) - q) / 3, (2 * (p : ℝ) - q) / 3]) ?_ ?_
  · refine mem_intLattice_of_eq (m := a₀ + (2 * p - q)) (n := a₁) ?_ ?_ <;>
      simp [Fin.sum_univ_two] <;> linarith
  · refine mem_intLattice_of_eq (m := 0) (n := -p) ?_ ?_ <;>
      simp [Fin.sum_univ_two] <;> linarith

/-- An integral group with point group `d4` is affinely conjugate to `p4m` or to `p4g`. -/
theorem affConj_of_pointGroup_eq_d4 (hΓ : IsIntegralGroup Γ)
    (hP : pointGroup Γ = PointGroupClass.d4.subgroup) :
    AffConj Γ WallpaperType.p4m.intModel ∨ AffConj Γ WallpaperType.p4g.intModel := by
  rw [WallpaperType.intModel_eq_of_glide_eq (w := .p4m) rfl]
  obtain ⟨t, ht, rfl⟩ := hΓ.exists_eq_cocycleGroup_of_pointGroup_eq hP
  obtain ⟨s, hs⟩ := GL2.exists_sub_r4 (t GL2.r4)
  have hR : GL2.r4 ∈ PointGroupClass.d4.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hM : GL2.mx ∈ PointGroupClass.d4.subgroup :=
    PointGroupClass.mem_subgroup.2 (by decide +kernel)
  have hgen := exists_eq_pow_or_of_forall_mem_elements (c := .d4) (R := GL2.r4) (M := GL2.mx) 4
    (by decide +kernel)
  have hT := affConj_translate ht s
  set u : GL (Fin 2) ℤ → E 2 := fun A ↦ t A + s - intLinear A s
  have hu : IsCocycle PointGroupClass.d4.subgroup u := ht.translate s
  have huR : u GL2.r4 ∈ intLattice := by
    change t GL2.r4 + s - intLinear GL2.r4 s ∈ intLattice
    rw [hs]
    exact zero_mem _
  have hm := hu.sub_mem_intLattice_of_mul_eq hR hM (Subgroup.pow_mem _ hR 3)
    (Units.ext (by simp only [Units.val_mul, Units.val_pow_eq_pow_val]; decide +kernel)) huR
    (hu.mem_intLattice_pow hR huR 3)
  obtain ⟨p, hp⟩ := hm 0
  obtain ⟨q, hq⟩ := hm 1
  have hm0 : u GL2.mx 0 = (q - p) / 2 := by
    simp [Fin.sum_univ_two] at hp hq
    linarith
  have hm1 : u GL2.mx 1 = (-p - q) / 2 := by
    simp [Fin.sum_univ_two] at hp hq
    linarith
  have hcR : WallpaperType.p4g.cocycle GL2.r4 = 0 :=
    glideCocycle_of_det_eq_one (by simp [Matrix.det_fin_two_of])
  have hcM : WallpaperType.p4g.cocycle GL2.mx = halfVec 1 1 :=
    glideCocycle_of_det_eq_neg_one (by simp [Matrix.det_fin_two_of])
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (q - p)
  · left
    refine hT.trans (affConj_of_generators hu isCocycle_zero hR hM hgen 0
      (by simpa using huR) ?_)
    simp only [map_zero, add_zero, sub_zero, Pi.zero_apply]
    have hk' : (q : ℝ) - p = 2 * k := by exact_mod_cast hk
    exact mem_intLattice_of_eq (m := k) (n := -p - k) (by push_cast; linarith)
      (by push_cast; linarith)
  · right
    refine hT.trans (affConj_of_generators hu WallpaperType.p4g.isCocycle hR hM hgen 0
      (by simpa [hcR] using huR) ?_)
    simp only [map_zero, add_zero, sub_zero, hcM]
    have hk' : (q : ℝ) - p = 2 * k + 1 := by exact_mod_cast hk
    exact mem_intLattice_of_eq (m := k) (n := -p - k - 1)
      (by rw [PiLp.sub_apply, halfVec_apply_zero]; push_cast; linarith)
      (by rw [PiLp.sub_apply, halfVec_apply_one]; push_cast; linarith)

end MathlibExt.Geometry.Wallpaper
