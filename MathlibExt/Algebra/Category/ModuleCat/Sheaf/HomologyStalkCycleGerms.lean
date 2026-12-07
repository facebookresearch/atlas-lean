/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Cycle representatives of sheaf-module homology germs

A germ of the native homology sheaf is represented by a cycle on a neighborhood
of the point. Two cycle classes give the same germ precisely when their difference
after restriction to a common neighborhood is a boundary there.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u

variable {X : TopCat.{u}}
local notation "J" => Opens.grothendieckTopology

variable (R : Sheaf (J X) CommRingCat.{u})
  [HasSheafify (J X) AddCommGrpCat.{u}]
  [(J X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] CommRingObj.ofSheaf

variable (K : ShortComplex (SheafOfModules.{u} (underlyingRingSheaf (J X) R)))

/-- A germ admits a cycle representative on a neighborhood inside any prescribed neighborhood. -/
theorem exists_cycle_of_homology_germ {x : X} {V : Opens X} (hxV : x ∈ V)
    (s : ↥(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) K.homology.val.presheaf x)) :
    ∃ W ≤ V, ∃ (hxW : x ∈ W) (z : K.cycles.val.obj (op W)),
      TopCat.Presheaf.germ K.homology.val.presheaf W x hxW (K.homologyπ.val.app (op W) z) = s := by
  obtain ⟨U, hUV, hxU, a, ha⟩ :=
    TopCat.Presheaf.exists_le_germ_eq K.homology.val.presheaf s hxV
  obtain ⟨T, hT, reps⟩ := internalHomologyπ_exists_local_cycles (J X) R K U a
  obtain ⟨W, k, hk, hxW⟩ := (Opens.mem_grothendieckTopology X).mp hT x hxU
  obtain ⟨z, hz⟩ := reps k hk
  change K.homologyπ.val.app (op W) z = K.homology.val.presheaf.map k.op a at hz
  refine ⟨W, k.le.trans hUV, hxW, z, ?_⟩
  rw [hz, TopCat.Presheaf.germ_res_apply]
  exact ha

/-- Two represented homology classes give the same germ exactly when the difference of their
restricted cycles is an actual boundary on a common neighborhood of the point. -/
theorem homology_germ_eq_iff_boundary {x : X} {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V)
    (z : K.cycles.val.obj (op U)) (w : K.cycles.val.obj (op V)) :
    TopCat.Presheaf.germ K.homology.val.presheaf U x hxU (K.homologyπ.val.app (op U) z) =
      TopCat.Presheaf.germ K.homology.val.presheaf V x hxV (K.homologyπ.val.app (op V) w) ↔
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V) (b : K.X₁.val.obj (op W)),
      K.toCycles.val.app (op W) b =
        K.cycles.val.presheaf.map i.op z - K.cycles.val.presheaf.map j.op w := by
  constructor
  · intro h
    obtain ⟨L, hxL, i, j, he⟩ :=
      TopCat.Presheaf.germ_eq K.homology.val.presheaf x hxU hxV _ _ h
    change K.homology.val.map i.op (K.homologyπ.val.app (op U) z) =
      K.homology.val.map j.op (K.homologyπ.val.app (op V) w) at he
    rw [← PresheafOfModules.naturality_apply K.homologyπ.val i.op z,
      ← PresheafOfModules.naturality_apply K.homologyπ.val j.op w] at he
    let d : K.cycles.val.obj (op L) :=
      K.cycles.val.presheaf.map i.op z - K.cycles.val.presheaf.map j.op w
    have hd : K.homologyπ.val.app (op L) d = 0 := by
      dsimp only [d]
      erw [map_sub (K.homologyπ.val.app (op L)).hom, sub_eq_zero]
      exact he
    obtain ⟨T, hT, reps⟩ :=
      (internalHomologyπ_eq_zero_iff_local_boundaries (J X) R K L d).mp hd
    obtain ⟨W, k, hk, hxW⟩ := (Opens.mem_grothendieckTopology X).mp hT x hxL
    obtain ⟨b, hb⟩ := reps k hk
    change K.toCycles.val.app (op W) b = K.cycles.val.presheaf.map k.op d at hb
    refine ⟨W, hxW, k ≫ i, k ≫ j, b, hb.trans ?_⟩
    dsimp only [d]
    erw [map_sub (K.cycles.val.presheaf.map k.op).hom, op_comp (f := k) (g := i),
      op_comp (f := k) (g := j),
      K.cycles.val.presheaf.map_comp i.op k.op, K.cycles.val.presheaf.map_comp j.op k.op]
    rfl
  · rintro ⟨W, hxW, i, j, b, hb⟩
    have hzero := congrArg (fun f : K.X₁ ⟶ K.homology ↦ f.val.app (op W) b)
      K.toCycles_comp_homologyπ
    change K.homologyπ.val.app (op W) (K.toCycles.val.app (op W) b) =
      (0 : K.homology.val.obj (op W)) at hzero
    erw [hb, map_sub (K.homologyπ.val.app (op W)).hom, sub_eq_zero] at hzero
    apply TopCat.Presheaf.germ_ext K.homology.val.presheaf W hxW i j
    change K.homology.val.map i.op (K.homologyπ.val.app (op U) z) =
      K.homology.val.map j.op (K.homologyπ.val.app (op V) w)
    rw [← PresheafOfModules.naturality_apply K.homologyπ.val i.op z,
      ← PresheafOfModules.naturality_apply K.homologyπ.val j.op w]
    exact hzero

/-- The germ of a represented cycle class is zero exactly when the cycle restricts to a
boundary on a neighborhood of the point. -/
theorem homology_germ_eq_zero_iff_boundary {x : X} {U : Opens X} (hxU : x ∈ U)
    (z : K.cycles.val.obj (op U)) :
    TopCat.Presheaf.germ K.homology.val.presheaf U x hxU (K.homologyπ.val.app (op U) z) = 0 ↔
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ⟶ U) (b : K.X₁.val.obj (op W)),
      K.toCycles.val.app (op W) b = K.cycles.val.map i.op z := by
  have hzero : TopCat.Presheaf.germ K.homology.val.presheaf U x hxU
      (K.homologyπ.val.app (op U) (0 : K.cycles.val.obj (op U))) = 0 := by
    rw [map_zero (K.homologyπ.val.app (op U)).hom]
    exact map_zero (TopCat.Presheaf.germ K.homology.val.presheaf U x hxU).hom
  rw [← hzero, homology_germ_eq_iff_boundary R K hxU hxU]
  constructor
  · rintro ⟨W, hxW, i, j, b, hb⟩
    erw [map_zero (K.cycles.val.presheaf.map j.op).hom, sub_zero] at hb
    exact ⟨W, hxW, i, b, hb⟩
  · rintro ⟨W, hxW, i, b, hb⟩
    refine ⟨W, hxW, i, i, b, ?_⟩
    erw [map_zero (K.cycles.val.presheaf.map i.op).hom, sub_zero]
    exact hb

end CategoryTheory.ModuleObj
