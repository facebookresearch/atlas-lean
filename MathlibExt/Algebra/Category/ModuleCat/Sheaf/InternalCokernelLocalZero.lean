/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleCokernel
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Local vanishing in the internal sheaf-module cokernel

A section vanishes in the cokernel if and only if the sieve on which it has preimages
under the original section maps is covering. The sheafification unit only detects
vanishing of the presheaf quotient class locally, not a global preimage.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})

attribute [local instance] CommRingObj.ofSheaf

variable {M N : SheafOfModules.{w} (underlyingRingSheaf J R)} (f : M ⟶ N)

private theorem presheafProjection_eq_zero_iff (U : Cᵒᵖ) (s : N.val.obj U) :
    (cokernel.π f.val).app U s = 0 ↔ ∃ t : M.val.obj U, f.val.app U t = s := by
  let e := presheafCokernelSectionEquiv J R f U
  have he := presheafCokernelSectionEquiv_π J R f U s
  have hzero : e 0 = 0 := map_zero e
  let : Module ((underlyingRingSheaf J R).obj.obj U) (N.val.obj U) := (N.val.obj U).isModule
  constructor
  · intro h
    have hz := (he.symm.trans ((congrArg e h).trans hzero))
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  · intro h
    apply e.injective
    exact he.trans (((Submodule.Quotient.mk_eq_zero _).mpr h).trans hzero.symm)

/-- The presheaf quotient class equals zero on precisely the arrows on which the section has
an actual preimage under the given map of section modules. -/
theorem presheafCokernel_equalizerSieve_zero (U : C) (s : N.val.obj (op U)) :
    Presheaf.equalizerSieve (F := (cokernel f.val).presheaf)
      ((cokernel.π f.val).app (op U) s) 0 =
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf (underlyingRingSheaf J R).obj).map f.val)
      (U := U) s := by
  let Q := cokernel f.val
  let p := cokernel.π f.val
  ext V i
  change Q.map i.op (p.app (op U) s) = Q.map i.op (0 : Q.obj (op U)) ↔
    ∃ t : M.val.obj (op V), f.val.app (op V) t = N.val.map i.op s
  have h := PresheafOfModules.naturality_apply p i.op s
  have hz : Q.map i.op (0 : Q.obj (op U)) = 0 := map_zero (Q.map i.op).hom
  rw [hz, ← h]
  exact presheafProjection_eq_zero_iff J R f (op V) (N.val.map i.op s)

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A section maps to zero under the actual internal cokernel projection exactly when its
native image sieve is covering. -/
theorem internalSheafifiedCokernelπ_eq_zero_iff_imageSieve_mem (U : C) (s : N.val.obj (op U)) :
    (internalSheafifiedCokernelπ J R f).hom.hom.app (op U) s =
      (0 : ((PresheafOfModules.sheafification (𝟙 (underlyingRingSheaf J R).obj)).obj
        (cokernel f.val)).val.obj (op U)) ↔
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf (underlyingRingSheaf J R).obj).map f.val)
      (U := U) s ∈ J U := by
  let Q := cokernel f.val
  let q : Q.obj (op U) := (cokernel.π f.val).app (op U) s
  let η := CategoryTheory.toSheafify J Q.presheaf
  let A := (presheafToSheaf J AddCommGrpCat.{w}).obj Q.presheaf
  let K := internalSheafifiedCokernel J R f
  let T := K.X.obj
  have hs : Presheaf.IsSheaf J T := K.X.property
  have hproj := internalSheafifiedCokernelπ_apply J R f (op U) s
  change (internalSheafifiedCokernelπ J R f).hom.hom.app (op U) s = η.app (op U) q at hproj
  rw [hproj, ← presheafCokernel_equalizerSieve_zero J R f U s]
  change η.app (op U) q = (0 : A.obj.obj (op U)) ↔
    Presheaf.equalizerSieve (F := Q.presheaf) q (0 : Q.obj (op U)) ∈ J U
  constructor
  · intro h
    have hη0 : η.app (op U) (0 : Q.obj (op U)) = 0 := map_zero (η.app (op U)).hom
    exact Presheaf.equalizerSieve_mem J η q 0 (h.trans hη0.symm)
  · intro h
    apply (hs.isSheafFor _ h).isSeparatedFor.ext
    intro V i hi
    have hq : Q.presheaf.map i.op q = Q.presheaf.map i.op (0 : Q.obj (op U)) := hi
    have h0 : Q.presheaf.map i.op (0 : Q.obj (op U)) = 0 :=
      map_zero (Q.presheaf.map i.op).hom
    have hn := congrArg (fun k : Q.presheaf.obj (op U) ⟶ A.obj.obj (op V) ↦ k q)
      (η.naturality i.op)
    change A.obj.map i.op (η.app (op U) q) = A.obj.map i.op (0 : A.obj.obj (op U))
    exact hn.symm.trans ((congrArg (fun t : Q.obj (op V) ↦ η.app (op V) t)
      (hq.trans h0)).trans ((map_zero (η.app (op V)).hom).trans
        (map_zero (A.obj.map i.op).hom).symm))

/-- Equivalently, there exists a covering sieve on whose arrows the restricted section admits
literal preimages under the original section maps. No global preimage is required. -/
theorem internalSheafifiedCokernelπ_eq_zero_iff_exists_cover (U : C) (s : N.val.obj (op U)) :
    (internalSheafifiedCokernelπ J R f).hom.hom.app (op U) s =
      (0 : ((PresheafOfModules.sheafification (𝟙 (underlyingRingSheaf J R).obj)).obj
        (cokernel f.val)).val.obj (op U)) ↔
    ∃ K : Sieve U, K ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), K i →
      ∃ t : M.val.obj (op V), f.val.app (op V) t = N.val.map i.op s := by
  rw [internalSheafifiedCokernelπ_eq_zero_iff_imageSieve_mem]
  constructor
  · intro h
    exact ⟨_, h, fun _ _ hi ↦ hi⟩
  · rintro ⟨K, hK, hk⟩
    exact J.superset_covering (fun _ i hi ↦ hk i hi) hK

end CategoryTheory.ModuleObj
