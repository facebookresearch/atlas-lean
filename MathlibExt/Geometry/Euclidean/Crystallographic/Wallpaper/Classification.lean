/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.DihedralClasses
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Normalize
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.PointGroups
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.ReflectionClasses
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.RotationClasses

/-!
# Classification of plane crystallographic groups

This file assembles the classification of the crystallographic groups of the plane up to affine
equivalence.

* `MathlibExt.Geometry.Wallpaper.exists_affConj_intModel_of_isIntegralGroup`: every integral group
  is conjugate, by an affine automorphism, to the integral model of one of the 17 wallpaper groups.
  Conjugating by an element of `GL₂(ℤ)` brings its point group to one of the 13 class
  representatives (`MathlibExt.Geometry.Wallpaper.exists_map_conj_eq_subgroup`), and each class is
  then treated by its cocycles.
* `MathlibExt.Geometry.Wallpaper.exists_affConj_intModel_of_isCrystallographicGroup`: hence every
  crystallographic group of the plane is affinely equivalent to one of the 17 models; with the
  invariants of `MathlibExt.Geometry.Wallpaper.WallpaperType.eq_of_affConj_intModel` this gives
  `there_are_17_wallpaper_groups` in `MathlibExt.Geometry.WallpaperGroups`.
-/

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

/-- Conjugating an integral group by `M ∈ GL₂(ℤ)` gives an integral group whose point group is the
conjugate of the original one by `M`. -/
theorem IsIntegralGroup.conjBy_affOfInt {Γ : Subgroup (AffineGroup 2)} (hΓ : IsIntegralGroup Γ)
    (M : GL (Fin 2) ℤ) :
    IsIntegralGroup (conjBy (affOfInt M 0) Γ) ∧
      pointGroup (conjBy (affOfInt M 0) Γ) = (pointGroup Γ).map (MulAut.conj M).toMonoidHom := by
  obtain ⟨t, ht, hΓt⟩ := hΓ.exists_eq_cocycleGroup
  have hfin := hΓ.finite_pointGroup
  rw [hΓt, conjBy_affOfInt_cocycleGroup] at *
  rw [pointGroup_cocycleGroup] at hfin
  refine ⟨isIntegralGroup_cocycleGroup _ ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hfin.image _
  · rw [pointGroup_cocycleGroup, pointGroup_cocycleGroup]

/-- Every integral group is conjugate, by an affine automorphism, to the integral model of one of
the 17 wallpaper groups. -/
theorem exists_affConj_intModel_of_isIntegralGroup {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) : ∃ w : WallpaperType, AffConj Γ w.intModel := by
  obtain ⟨M, c, hc⟩ := exists_map_conj_eq_subgroup _ hΓ.finite_pointGroup
  obtain ⟨hΓ', hP'⟩ := hΓ.conjBy_affOfInt M
  rw [hc] at hP'
  have h : AffConj Γ (conjBy (affOfInt M 0) Γ) := ⟨_, rfl⟩
  cases c with
  | c1 => exact ⟨.p1, h.trans (affConj_of_pointGroup_eq_c1 hΓ' hP')⟩
  | c2 => exact ⟨.p2, h.trans (affConj_of_pointGroup_eq_c2 hΓ' hP')⟩
  | c3 => exact ⟨.p3, h.trans (affConj_of_pointGroup_eq_c3 hΓ' hP')⟩
  | c4 => exact ⟨.p4, h.trans (affConj_of_pointGroup_eq_c4 hΓ' hP')⟩
  | c6 => exact ⟨.p6, h.trans (affConj_of_pointGroup_eq_c6 hΓ' hP')⟩
  | d1p =>
    rcases affConj_of_pointGroup_eq_d1p hΓ' hP' with h' | h'
    exacts [⟨.pm, h.trans h'⟩, ⟨.pg, h.trans h'⟩]
  | d1c => exact ⟨.cm, h.trans (affConj_of_pointGroup_eq_d1c hΓ' hP')⟩
  | d2p =>
    rcases affConj_of_pointGroup_eq_d2p hΓ' hP' with h' | h' | h'
    exacts [⟨.pmm, h.trans h'⟩, ⟨.pmg, h.trans h'⟩, ⟨.pgg, h.trans h'⟩]
  | d2c => exact ⟨.cmm, h.trans (affConj_of_pointGroup_eq_d2c hΓ' hP')⟩
  | d3a => exact ⟨.p31m, h.trans (affConj_of_pointGroup_eq_d3a hΓ' hP')⟩
  | d3b => exact ⟨.p3m1, h.trans (affConj_of_pointGroup_eq_d3b hΓ' hP')⟩
  | d4 =>
    rcases affConj_of_pointGroup_eq_d4 hΓ' hP' with h' | h'
    exacts [⟨.p4m, h.trans h'⟩, ⟨.p4g, h.trans h'⟩]
  | d6 => exact ⟨.p6m, h.trans (affConj_of_pointGroup_eq_d6 hΓ' hP')⟩

/-- Every crystallographic group of the plane is conjugate, by an affine automorphism, to the
integral model of one of the 17 wallpaper groups. -/
theorem exists_affConj_intModel_of_isCrystallographicGroup {G : Subgroup (EuclideanIsom 2)}
    (hG : IsCrystallographicGroup G) : ∃ w : WallpaperType, AffConj (toAff G) w.intModel := by
  obtain ⟨Γ, hΓ, hGΓ⟩ := exists_affConj_isIntegralGroup hG
  obtain ⟨w, hw⟩ := exists_affConj_intModel_of_isIntegralGroup hΓ
  exact ⟨w, hGΓ.trans hw⟩

end MathlibExt.Geometry.Wallpaper
