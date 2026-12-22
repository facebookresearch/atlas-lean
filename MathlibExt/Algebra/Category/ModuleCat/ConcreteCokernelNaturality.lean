/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Actual maps between concrete coefficient cokernels

A commuting coefficient square induces a map between the native range
quotients. It is constructed with the native cokernel cofork's universal
property. The original quotient projections determine its coordinates,
identity and composition. No invertibility of either coefficient map is
required; the scalar and module universes remain independent.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

variable {R : Type u} [Ring R]
variable {M N M' N' M'' N'' : ModuleCat.{v} R}

/-- The native categorical cokernel chart of the actual range quotient. -/
def concreteCokernelIso (f : M ⟶ N) :
    cokernel f ≅ (ModuleCat.cokernelCocone f).pt :=
  (cokernelIsCokernel f).coconePointUniqueUpToIso (ModuleCat.cokernelIsColimit f)

@[reassoc]
lemma concreteCokernelIso_π (f : M ⟶ N) :
    cokernel.π f ≫ (concreteCokernelIso f).hom = (ModuleCat.cokernelCocone f).π :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel f) (ModuleCat.cokernelIsColimit f) WalkingParallelPair.one

/-- A coefficient square supplies the actual factor map on range quotients. -/
def concreteCokernelMap (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f') :
    (ModuleCat.cokernelCocone f).pt ⟶ (ModuleCat.cokernelCocone f').pt :=
  (ModuleCat.cokernelIsColimit f).desc
    (CokernelCofork.ofπ (q ≫ (ModuleCat.cokernelCocone f').π) (by
      rw [← Category.assoc, w, Category.assoc,
        (ModuleCat.cokernelCocone f').condition, comp_zero]))

/-- The factor map is fixed by the original coefficient projection square. -/
@[reassoc]
lemma concreteCokernelMap_π (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f') :
    (ModuleCat.cokernelCocone f).π ≫ concreteCokernelMap f f' p q w =
      q ≫ (ModuleCat.cokernelCocone f').π :=
  (ModuleCat.cokernelIsColimit f).fac
    (CokernelCofork.ofπ (q ≫ (ModuleCat.cokernelCocone f').π) (by
      rw [← Category.assoc, w, Category.assoc,
        (ModuleCat.cokernelCocone f').condition, comp_zero])) WalkingParallelPair.one

lemma concreteCokernelMap_apply_mkQ (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f') (x : N) :
    (concreteCokernelMap f f' p q w).hom (f.hom.range.mkQ x) =
      f'.hom.range.mkQ (q.hom x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg
      (fun a : N ⟶ (ModuleCat.cokernelCocone f').pt => a.hom x)
      (concreteCokernelMap_π f f' p q w)

private lemma concreteCokernelProjection_epi (f : M ⟶ N) :
    Epi (ModuleCat.cokernelCocone f).π :=
  (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective f.hom.range)

/-- Identity squares retain the original concrete quotient. -/
@[simp]
lemma concreteCokernelMap_id (f : M ⟶ N) :
    concreteCokernelMap f f (𝟙 M) (𝟙 N) (by simp) = 𝟙 _ := by
  letI := concreteCokernelProjection_epi f
  apply (cancel_epi (ModuleCat.cokernelCocone f).π).1
  simp only [concreteCokernelMap_π, Category.id_comp, Category.comp_id]

/-- Consecutive coefficient squares give the actual composite quotient map. -/
lemma concreteCokernelMap_comp (f : M ⟶ N) (f' : M' ⟶ N') (f'' : M'' ⟶ N'')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f')
    (p' : M' ⟶ M'') (q' : N' ⟶ N'') (w' : f' ≫ q' = p' ≫ f'') :
    concreteCokernelMap f f'' (p ≫ p') (q ≫ q') (by
      rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) =
        concreteCokernelMap f f' p q w ≫ concreteCokernelMap f' f'' p' q' w' := by
  letI := concreteCokernelProjection_epi f
  apply (cancel_epi (ModuleCat.cokernelCocone f).π).1
  simp only [concreteCokernelMap_π, concreteCokernelMap_π_assoc, Category.assoc]

/-- Both concrete and native factor maps use the same projection square. -/
lemma concreteCokernelMap_eq_native (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f') :
    concreteCokernelMap f f' p q w =
      (concreteCokernelIso f).inv ≫ cokernel.map f f' p q w ≫
        (concreteCokernelIso f').hom := by
  letI := concreteCokernelProjection_epi f
  apply (cancel_epi (ModuleCat.cokernelCocone f).π).1
  rw [concreteCokernelMap_π]
  have hπ : (ModuleCat.cokernelCocone f).π ≫ (concreteCokernelIso f).inv =
      cokernel.π f := by
    rw [← concreteCokernelIso_π f, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, hπ]
  simp only [cokernel.map, cokernel.π_desc, Category.assoc, concreteCokernelIso_π]

end ModuleCat
