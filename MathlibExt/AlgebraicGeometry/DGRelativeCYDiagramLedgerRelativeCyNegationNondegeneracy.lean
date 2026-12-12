/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYCospanGluing

/-!
# Negation preserves relative Calabi–Yau nondegeneracy

For a DG functor over a field, fix the relative cyclic and cone data and a relative
Calabi–Yau map model. If a model for the opposite class negates each of its three
vertical module maps, either both models satisfy the relative Calabi–Yau condition
or neither does. The smoothness conditions are the same, and each negated cochain
component is the original component followed by the target's negation isomorphism.

## References

* Christopher Brav and Tobias Dyckerhoff, *Relative Calabi–Yau structures*,
  Compositio Mathematica 155 (2019), no. 2, 372–412.
  https://doi.org/10.1112/S0010437X19007024
  The result isolates the sign change in the composition of Calabi–Yau cospans
  (§6.2, Theorem 6.2) using the three-map criterion for a relative left
  Calabi–Yau structure (Definition 4.11).
-/

open CategoryTheory Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.RelativeCyclicGluing

universe u

namespace MathlibExt.CategoryTheory.DGModuleUniversalConeModels

/-- **Component of a negated DG-module map.** Over a field, the negation of a map of right DG
modules evaluates at each object of the opposite DG category to the original component followed by
the negation isomorphism of the target cochain complex. -/
public theorem negatedModuleMap_component {k : Type u} [Field k] {C : DGCat k}
    {M N : RightModule k C} (a : M ⟶ N) (x : Cᵒᵖ) :
    moduleComponent (negatedModuleMap a) x = moduleComponent a x ≫ (negationIso _).hom := by
  rw [negationIso, Preadditive.comp_neg, Category.comp_id]
  ext1 r
  simp only [HomologicalComplex.neg_f_apply, moduleComponent, Cocycle.homOf, Cocycle.mk,
    DGNatTrans.dgApp_eq_dgClosedHom, ← DGFunctor.dgApp_homEquivDGCycles_apply,
    negatedModuleMap, Equiv.apply_symm_apply, Submodule.coe_neg, map_neg]
  exact Cochain.neg_v _ _ _ _

/-- **Component of a negated DG-module identity.** Over a field, the negation of the identity
of a right DG module evaluates at each object of the opposite DG category to minus the identity
of the module's cochain complex at that object. -/
public theorem moduleComponent_negatedModuleMap_id {k : Type u} [Field k] {C : DGCat k}
    (M : RightModule k C) (x : Cᵒᵖ) :
    moduleComponent (negatedModuleMap (𝟙 M)) x = -(𝟙 (M.toEnrichedFunctor.obj x)) := by
  have hid : moduleComponent (𝟙 M) x = 𝟙 _ := (moduleEvaluationFunctor x).map_id M
  rw [negatedModuleMap_component, hid, Category.id_comp, negationIso]

private theorem quasiIso_negatedModuleMap {k : Type u} [Field k] {C : DGCat k}
    {M N : RightModule k C} (a : M ⟶ N) (x : Cᵒᵖ) :
    QuasiIso (moduleComponent (negatedModuleMap a) x) ↔ QuasiIso (moduleComponent a x) := by
  rw [negatedModuleMap_component]
  exact quasiIso_iff_comp_right _ _

end MathlibExt.CategoryTheory.DGModuleUniversalConeModels

namespace MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedger

/-- **Negation preserves relative Calabi–Yau nondegeneracy.** For a DG functor over a field,
fix the trace, category and cone data. Given a map model `M` for the relative class `a` and a
negated model `N : NegatedRelativeCYMaps M` for `-a`, `N.negated` is relative Calabi–Yau if and
only if `M` is. The theorem assumes the negated model is given; it does not construct one. -/
public theorem relative_cy_negation_nondegeneracy (k : Type u) [Field k] (A B : DGCat k)
    (S : NegativeTraceSystem k) (f : A ⟶ B) (DA : CYCategoryData S A) (DB : CYCategoryData S B)
    (F : RelativeCYContext S f DA DB) (n : ℤ) (a : RelativeNegativeClass S f n)
    (C : RelativeConeContext F n) (M : RelativeCYMapModel F n a C) (N : NegatedRelativeCYMaps M) :
  IsRelativeCalabiYau N.negated ↔ IsRelativeCalabiYau M := by
  simp only [IsRelativeCalabiYau, N.left_eq, N.middle_eq, N.right_eq, quasiIso_negatedModuleMap]

end MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedger
