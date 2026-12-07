/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal

/-!
# Gluing local cycle classes

A family of cycles on a covering presieve determines a unique homology section if the
restrictions of the cycles to each overlap differ locally by boundaries. The cycles
themselves need not glue, and the overlaps are tested along all common restrictions,
without requiring pullbacks in the site.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] CommRingObj.ofSheaf

variable (K : ShortComplex (SheafOfModules.{w} (underlyingRingSheaf J R)))

/-- Local cycles whose pairwise restrictions differ by boundaries on covering sieves
have a unique global homology class with the prescribed local values. The cycles are
specified only on the given presieve; the boundary condition is imposed on every pair
of arrows into two domains with equal composites into `U`. -/
theorem existsUnique_homologySection_of_local_boundaries {U : C}
    (S : Presieve U) (hS : Sieve.generate S ∈ J U)
    (a : ∀ ⦃V : C⦄ (i : V ⟶ U), S i → K.cycles.val.obj (op V))
    (h : ∀ ⦃V W X : C⦄ (j : X ⟶ V) (k : X ⟶ W) ⦃i : V ⟶ U⦄ ⦃l : W ⟶ U⦄
      (hi : S i) (hl : S l), j ≫ i = k ≫ l →
      ∃ D : Sieve X, D ∈ J X ∧ ∀ ⦃Y : C⦄ (m : Y ⟶ X), D m →
        ∃ t : K.X₁.val.obj (op Y), K.toCycles.val.app (op Y) t =
          K.cycles.val.map m.op ((show K.cycles.val.obj (op X) from
            K.cycles.val.map j.op (a i hi)) - (show K.cycles.val.obj (op X) from
              K.cycles.val.map k.op (a l hl)))) :
    ∃! s : K.homology.val.obj (op U), ∀ ⦃V : C⦄ (i : V ⟶ U) (hi : S i),
      K.homology.val.map i.op s =
        ((moduleSheafEquivalence J R).inverse.map K.homologyπ).hom.hom.app (op V) (a i hi) := by
  let E := (moduleSheafEquivalence J R).inverse
  let P := (E.obj K.homology).X.obj
  have hgen := (E.obj K.homology).X.property.isSheafFor _ hS
  have hsheaf : Presieve.IsSheafFor P S :=
    (Presieve.isSheafFor_iff_generate (P := P) S).mpr hgen
  let sections : Presieve.FamilyOfElements P S := fun V i hi ↦ K.homologyπ.val.app (op V) (a i hi)
  have hmatch : sections.Compatible := by
    intro V W X j k i l hi hl hjk
    let x : K.cycles.val.obj (op X) := K.cycles.val.map j.op (a i hi)
    let y : K.cycles.val.obj (op X) := K.cycles.val.map k.op (a l hl)
    have hz := (internalHomologyπ_eq_zero_iff_local_boundaries J R K X (x - y)).2
      (h j k hi hl hjk)
    change K.homologyπ.val.app (op X) (x - y) = 0 at hz
    have he := sub_eq_zero.mp ((map_sub (K.homologyπ.val.app (op X)).hom x y).symm.trans hz)
    exact (PresheafOfModules.naturality_apply K.homologyπ.val j.op (a i hi)).symm.trans
      (he.trans (PresheafOfModules.naturality_apply K.homologyπ.val k.op (a l hl)))
  exact hsheaf sections hmatch

end CategoryTheory.ModuleObj
