/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleEquivalence
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleImageLocal

/-!
# Local sums in images of sheaf-module maps

The actual image sieve of the binary biproduct map `[f,g]` records the arrows on which
a restricted section has a decomposition into a value of `f` and a value of `g`. Such a
decomposition on a covering sieve gives a section of the native image sheaf, not in
general a global witness in the source biproduct.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf

local notation "S" => underlyingRingSheaf

variable {M P N : SheafOfModules.{w} (S J R)} (f : M ⟶ N) (g : P ⟶ N)

/-- The binary biproduct map on sections is the sum of the values on its native projections. -/
theorem biprodDesc_sections (V : C) (z : (M ⊞ P).val.obj (op V)) :
    (biprod.desc f g).val.app (op V) z =
      f.val.app (op V) ((biprod.fst : M ⊞ P ⟶ M).val.app (op V) z) +
      g.val.app (op V) ((biprod.snd : M ⊞ P ⟶ P).val.app (op V) z) :=
  congrArg (fun k : M ⊞ P ⟶ N ↦ k.val.app (op V) z) biprod.desc_eq

/-- The section built by adding the two native coprojections has the prescribed projections. -/
theorem biprodCoprojections_sections (V : C) (x : M.val.obj (op V)) (y : P.val.obj (op V)) :
    let z := (biprod.inl : M ⟶ M ⊞ P).val.app (op V) x +
      (biprod.inr : P ⟶ M ⊞ P).val.app (op V) y
    (biprod.fst : M ⊞ P ⟶ M).val.app (op V) z = x ∧
      (biprod.snd : M ⊞ P ⟶ P).val.app (op V) z = y := by
  dsimp only
  have h11 := congrArg (fun k : M ⟶ M ↦ k.val.app (op V) x)
    (biprod.inl_fst (X := M) (Y := P))
  have h12 := congrArg (fun k : P ⟶ M ↦ k.val.app (op V) y)
    (biprod.inr_fst (X := M) (Y := P))
  have h21 := congrArg (fun k : M ⟶ P ↦ k.val.app (op V) x)
    (biprod.inl_snd (X := M) (Y := P))
  have h22 := congrArg (fun k : P ⟶ P ↦ k.val.app (op V) y)
    (biprod.inr_snd (X := M) (Y := P))
  change _ = x at h11
  change _ = 0 at h12
  change _ = 0 at h21
  change _ = y at h22
  constructor
  · rw [map_add]
    exact (congrArg₂ (· + ·) h11 h12).trans (add_zero x)
  · rw [map_add]
    exact (congrArg₂ (· + ·) h21 h22).trans (zero_add y)

/-- An arrow belongs to the native image sieve of `[f,g]` exactly when the restricted section
is the sum of an actual value of each map at that arrow's source. -/
theorem mem_biprodDesc_imageSieve_iff {U V : C} (i : V ⟶ U) (s : N.val.obj (op U)) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf (S J R).obj).map (biprod.desc f g).val) s i ↔
      ∃ (x : M.val.obj (op V)) (y : P.val.obj (op V)),
        f.val.app (op V) x + g.val.app (op V) y = N.val.map i.op s := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(biprod.fst : M ⊞ P ⟶ M).val.app (op V) z,
      (biprod.snd : M ⊞ P ⟶ P).val.app (op V) z,
      (biprodDesc_sections J R f g V z).symm.trans hz⟩
  · rintro ⟨x, y, h⟩
    let z := (biprod.inl : M ⟶ M ⊞ P).val.app (op V) x +
      (biprod.inr : P ⟶ M ⊞ P).val.app (op V) y
    refine ⟨z, ?_⟩
    change (biprod.desc f g).val.app (op V) z = N.val.map i.op s
    rw [biprodDesc_sections J R f g, (biprodCoprojections_sections J R V x y).1,
      (biprodCoprojections_sections J R V x y).2]
    exact h

/-- A section has a unique lift to the native image of `[f,g]` exactly when such sums exist
along the arrows of a covering sieve. This is not a statement about global source lifts. -/
theorem existsUnique_biprodDesc_imageSection_iff (U : C) (s : N.val.obj (op U)) :
    (∃! t : (image (biprod.desc f g)).val.obj (op U),
      (image.ι (biprod.desc f g)).val.app (op U) t = s) ↔
      ∃ T : Sieve U, T ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), T i →
        ∃ (x : M.val.obj (op V)) (y : P.val.obj (op V)),
          f.val.app (op V) x + g.val.app (op V) y = N.val.map i.op s := by
  let I := Presheaf.imageSieve
    ((PresheafOfModules.toPresheaf (S J R).obj).map (biprod.desc f g).val) s
  constructor
  · rintro ⟨t, ht, _⟩
    let p := internalImageSections J R (biprod.desc f g) U t
    have hv : p.val = s := (internalImageSections_val J R (biprod.desc f g) U t).trans ht
    have hc := p.property
    rw [hv] at hc
    refine ⟨I, hc, ?_⟩
    intro V i hi
    exact (mem_biprodDesc_imageSieve_iff J R f g i s).1 hi
  · rintro ⟨T, hc, hT⟩
    apply existsUnique_internalImageSection J R (biprod.desc f g) U s
    refine J.superset_covering (show T ≤ I from ?_) hc
    intro V i hi
    exact (mem_biprodDesc_imageSieve_iff J R f g i s).2 (hT i hi)

end CategoryTheory.ModuleObj
