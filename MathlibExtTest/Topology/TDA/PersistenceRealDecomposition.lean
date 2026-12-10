/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.PersistenceRealDecomposition
import MathlibExt.Topology.TDA.PersistenceBarcodeUnique
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

open CategoryTheory Limits Set MathlibExt.Topology.TDA MathlibExt.Topology.PersistenceModuleWanted

universe u

-- The existence theorem composes with barcode uniqueness in arbitrary coefficient universe.
example {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k) (hV : ∀ t, FiniteDimensional k (V.obj t)) :
    ∃ (ι : Type u) (I : ι → Set ℝ) (hI : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected),
      Nonempty (V ≅ ∐ fun i ↦ intervalModule k (I i) (hI i).2) ∧
      ∀ (κ : Type u) (J : κ → Set ℝ) (hJ : ∀ j, (J j).Nonempty ∧ (J j).OrdConnected),
        (V ≅ ∐ fun j ↦ intervalModule k (J j) (hJ j).2) → ∃ σ : ι ≃ κ, ∀ i, J (σ i) = I i := by
  obtain ⟨ι, I, hI, ⟨e⟩⟩ := exists_iso_sigma_intervalModule k V hV
  exact ⟨ι, I, hI, ⟨e⟩, fun κ J hJ d ↦
    intervalModule_decomposition_unique k I J hI hJ (e.symm ≪≫ d)⟩

-- One rational vector space at every real index, but every strict transition is zero.
private noncomputable def ephemeral : ℝ ⥤ ModuleCat ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map {s t} _ := if s = t then 𝟙 _ else 0
  map_id _ := by simp
  map_comp {s t r} f g := by
    have hst := leOfHom f
    have htr := leOfHom g
    split_ifs <;> simp_all
    exact (‹¬r = t› (le_antisymm hst htr)).elim

-- The resulting barcode has a bar at every t, even though no interval with more than one
-- point can occur: every such bar would give a nonzero strict transition.
example : ∃ (ι : Type) (I : ι → Set ℝ) (hI : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected),
    Nonempty (ephemeral ≅ ∐ fun i ↦ intervalModule ℚ (I i) (hI i).2) ∧
    ∀ t : ℝ, ∃ i, I i = {t} := by
  classical
  obtain ⟨ι, I, hI, ⟨e⟩⟩ := exists_iso_sigma_intervalModule ℚ ephemeral (fun _ ↦
    inferInstanceAs (FiniteDimensional ℚ ℚ))
  let F := fun i ↦ intervalModule ℚ (I i) (hI i).2
  have cover (t : ℝ) : ∃ i, t ∈ I i := by
    by_contra! hn
    have he : (e.inv.app t) = 0 := by
      apply colimit_obj_ext (H := Discrete.functor F)
      rintro ⟨i⟩
      apply ModuleCat.hom_ext
      ext x : 1
      have : x = 0 := funext fun h ↦ (hn i h.down).elim
      simp [this]
    have h := Iso.hom_inv_id_app e t
    rw [he, comp_zero] at h
    have bad := congrArg (fun f : ephemeral.obj t ⟶ ephemeral.obj t ↦ f.hom (1 : ℚ)) h
    exact zero_ne_one (α := ℚ) bad
  have single (i : ι) {s t : ℝ} (hs : s ∈ I i) (ht : t ∈ I i) (hlt : s < t) : False := by
    let a := Sigma.ι F i ≫ e.inv
    let b := e.hom ≫ Sigma.π F i
    have hab : a ≫ b = 𝟙 _ := by simp [a, b]
    have hn := congrArg (fun f ↦ f.hom (fun _ ↦ (1 : ℚ))) (a.naturality (homOfLE hlt.le))
    have hmap : ((F i).map (homOfLE hlt.le)).hom (fun _ ↦ (1 : ℚ)) = fun _ ↦ (1 : ℚ) := by
      funext y
      change (if _h : s ∈ I i then (1 : ℚ) else 0) = 1
      simp [hs]
    change (a.app t).hom (((F i).map (homOfLE hlt.le)).hom _) =
      (ephemeral.map (homOfLE hlt.le)).hom _ at hn
    rw [hmap] at hn
    have hz : ephemeral.map (homOfLE hlt.le) = 0 := ite_eq_right hlt.ne
    rw [hz] at hn
    have back := congrArg (fun f ↦ f.hom (fun _ ↦ (1 : ℚ))) (NatTrans.congr_app hab t)
    change (b.app t).hom ((a.app t).hom (fun _ ↦ 1)) = (fun _ ↦ 1) at back
    rw [show (a.app t).hom (fun _ ↦ 1) = 0 from hn, map_zero] at back
    exact zero_ne_one (α := ℚ) (congrFun back ⟨ht⟩)
  refine ⟨ι, I, hI, ⟨e⟩, fun t ↦ ?_⟩
  obtain ⟨i, hi⟩ := cover t
  exact ⟨i, eq_singleton_iff_unique_mem.mpr ⟨hi, fun x hx ↦ le_antisymm
    (le_of_not_gt (single i hi hx)) (le_of_not_gt (single i hx hi))⟩⟩
