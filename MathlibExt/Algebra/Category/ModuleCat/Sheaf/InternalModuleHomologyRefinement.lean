/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal

/-!
# Common boundary refinements of local homology representatives

Two families of cycles on covering sieves representing the same homology section have
restrictions whose difference is a boundary on a common covering refinement. Each refined
arrow factors through an arrow in both original sieves; the boundary is a section on the
refined domain, not a global boundary or a choice of a global cycle.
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

/-- Two families of local representatives of a section of homology agree modulo actual
boundaries on a common covering refinement. The representatives on the overlap need not
be restrictions of global cycles or even be compatible within each family. -/
theorem internalHomologyπ_common_boundary_refinement {U : C}
    (s : K.homology.val.obj (op U)) (S T : Sieve U) (hS : S ∈ J U) (hT : T ∈ J U)
    (a : ∀ ⦃W : C⦄ (i : W ⟶ U), S i → K.cycles.val.obj (op W))
    (b : ∀ ⦃W : C⦄ (i : W ⟶ U), T i → K.cycles.val.obj (op W))
    (ha : ∀ ⦃W : C⦄ (i : W ⟶ U) (hi : S i),
      ((moduleSheafEquivalence J R).inverse.map K.homologyπ).hom.hom.app (op W) (a i hi) =
        K.homology.val.map i.op s)
    (hb : ∀ ⦃W : C⦄ (i : W ⟶ U) (hi : T i),
      ((moduleSheafEquivalence J R).inverse.map K.homologyπ).hom.hom.app (op W) (b i hi) =
        K.homology.val.map i.op s) :
    ∃ D : Sieve U, D ∈ J U ∧ D ≤ S ⊓ T ∧
      ∀ ⦃V : C⦄ (k : V ⟶ U), D k →
        ∃ (W : C) (i : W ⟶ U) (j : V ⟶ W) (hiS : S i) (hiT : T i)
          (t : K.X₁.val.obj (op V)),
          j ≫ i = k ∧ K.toCycles.val.app (op V) t =
            K.cycles.val.map j.op (a i hiS) - K.cycles.val.map j.op (b i hiT) := by
  classical
  have localBoundary {W : C} (i : W ⟶ U) (hi : (S ⊓ T) i) :
      ∃ D : Sieve W, D ∈ J W ∧ ∀ ⦃V : C⦄ (j : V ⟶ W), D j →
        ∃ t : K.X₁.val.obj (op V), K.toCycles.val.app (op V) t =
          K.cycles.val.map j.op (a i hi.1 - b i hi.2) := by
    apply (internalHomologyπ_eq_zero_iff_local_boundaries J R K W _).1
    change K.homologyπ.val.app (op W) (a i hi.1 - b i hi.2) = 0
    exact (map_sub (K.homologyπ.val.app (op W)).hom _ _).trans
      (sub_eq_zero.mpr ((ha i hi.1).trans (hb i hi.2).symm))
  let B : ∀ ⦃W : C⦄ ⦃i : W ⟶ U⦄, (S ⊓ T) i → Sieve W :=
    fun _ i hi ↦ (localBoundary i hi).choose
  let D := Sieve.bind (S ⊓ T).arrows B
  refine ⟨D, J.bind_covering (J.intersection_covering hS hT)
    (fun _ i hi ↦ (localBoundary i hi).choose_spec.1), ?_, ?_⟩
  · rintro V _ ⟨W, j, i, hi, hj, rfl⟩
    exact (S ⊓ T).downward_closed hi j
  · rintro V _ ⟨W, j, i, hi, hj, rfl⟩
    obtain ⟨t, ht⟩ := (localBoundary i hi).choose_spec.2 j hj
    exact ⟨W, i, j, hi.1, hi.2, t, rfl,
      ht.trans (map_sub (K.cycles.val.map j.op).hom _ _)⟩

end CategoryTheory.ModuleObj
