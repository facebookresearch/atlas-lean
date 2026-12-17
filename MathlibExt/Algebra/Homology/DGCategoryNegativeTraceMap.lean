/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels

/-!
# The negative-cyclic map induced by a trace map of DG categories

A trace map `F` between the mixed traces `M` and `N` of two DG categories commutes with the
trace differentials and the Connes maps. Applied coefficientwise to the completed products, it
therefore commutes with the negative-cyclic product differentials `d + u ε`
(`differential_termMap`). Transported along the comparison isomorphisms of two negative-cyclic
models `P` and `Q`, it gives the cochain map `dg_category_negative_trace_map`, keeping the full
name of the wanted definition it provides (hence `nolint defsWithUnderscore` on it).
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCategoryNegativeTraceMap

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D}
  {M : TraceMixedModel C} {N : TraceMixedModel D}

/-- The coefficientwise map of a trace map commutes with the negative-cyclic product
differentials `d + u ε` of the two mixed traces. -/
theorem differential_termMap (F : TraceMapModel f M N) (n : ℤ) :
    differential (mixedTrace M) 0 n ≫ termMap (traceMixedMap F) 0 (n + 1) =
      termMap (traceMixedMap F) 0 n ≫ differential (mixedTrace N) 0 n := by
  ext x
  funext i
  rcases i with _ | j
  · change (F.map.f _) ((M.total.complex.d _ _) (x 0) + 0) =
      (N.total.complex.d _ _) ((F.map.f _) (x 0)) + 0
    rw [add_zero, add_zero]
    exact (ConcreteCategory.congr_hom (F.map.comm _ _) (x 0)).symm
  · change (F.map.f _) ((M.total.complex.d _ _) (x (j + 1)) +
        (eqToHom (rfl : M.total.complex.X (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) = _)).hom
          ((M.connes.v _ _ _).hom (x j))) =
      (N.total.complex.d _ _) ((F.map.f _) (x (j + 1))) +
        (eqToHom (rfl : N.total.complex.X (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) = _)).hom
          ((N.connes.v _ _ _).hom ((F.map.f _) (x j)))
    rw [eqToHom_refl, eqToHom_refl, map_add]
    congr 1
    · exact (ConcreteCategory.congr_hom (F.map.comm _ _) (x (j + 1))).symm
    · exact (ConcreteCategory.congr_hom (F.connes_comm _ _ _) (x j)).symm

end MathlibExt.Algebra.Homology.DGCategoryNegativeTraceMap

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.DGCategoryNegativeTraceMap

universe u

/-- Complete the corresponding native map on every negative-cyclic coefficient. -/
@[nolint defsWithUnderscore]
def dg_category_negative_trace_map (k : Type u) [Field k] (C D : DGCat k)
    (f : C ⟶ D) (M : TraceMixedModel C) (N : TraceMixedModel D)
    (F : TraceMapModel f M N) (P : NegativeTraceModel M) (Q : NegativeTraceModel N) :
  NegativeTraceMapModel F P Q where
  map :=
    { f := fun n => (P.termIso n).hom ≫ termMap (traceMixedMap F) 0 n ≫ (Q.termIso n).inv
      comm' := by
        rintro i j rfl
        have hQ : (Q.termIso i).inv ≫ Q.complex.d i (i + 1) =
            differential (mixedTrace N) 0 i ≫ (Q.termIso (i + 1)).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, ← Q.differential_eq, Category.assoc,
            Iso.hom_inv_id, Category.comp_id]
        change ((P.termIso i).hom ≫ termMap (traceMixedMap F) 0 i ≫ (Q.termIso i).inv) ≫
            Q.complex.d i (i + 1) =
          P.complex.d i (i + 1) ≫ (P.termIso (i + 1)).hom ≫
            termMap (traceMixedMap F) 0 (i + 1) ≫ (Q.termIso (i + 1)).inv
        rw [Category.assoc, Category.assoc, hQ, ← Category.assoc (termMap _ 0 i),
          ← differential_termMap, ← Category.assoc (P.complex.d i (i + 1)),
          P.differential_eq]
        simp only [Category.assoc] }
  normalized n := by
    change ((P.termIso n).hom ≫ termMap (traceMixedMap F) 0 n ≫ (Q.termIso n).inv) ≫
      (Q.termIso n).hom = (P.termIso n).hom ≫ termMap (traceMixedMap F) 0 n
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
