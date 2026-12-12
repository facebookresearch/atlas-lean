/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleBiproductModels

/-! # Block maps of right DG modules

The block map between two specified biproducts is the sum of its two diagonal branches. The
normalizations of the projections and inclusions identify these branches at every object.
For the direct-sum identities see the Stacks Project, *Homological Algebra*, §12.3.
For the DG-module setting see Brav–Dyckerhoff, *Relative Calabi–Yau structures*, §2.1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open CochainComplex.HomComplex

universe u

variable {k : Type u} [Field k] {C : DGCat k}

private theorem sumComponent_naturality {M N : RightModule k C} (a b : M ⟶ N)
    {x y : Cᵒᵖ} (n : ℤ) (f : DGHom k n x y) :
    dgComp k (M.toEnrichedFunctor.dgMap n f) (a.dgApp y + b.dgApp y) (add_zero n) =
      dgComp k (a.dgApp x + b.dgApp x) (N.toEnrichedFunctor.dgMap n f) (zero_add n) := by
  simp only [dgComp_add, add_dgComp, a.dgComp_dgMap_dgApp f, b.dgComp_dgMap_dgApp f]

private def addMaps {M N : RightModule k C} (a b : M ⟶ N) : M ⟶ N :=
  DGNatTrans.ofDGApp (fun x ↦ a.dgApp x + b.dgApp x)
    (fun x ↦ (dgCycles k _ _).add_mem (a.dgApp_mem_dgCycles x) (b.dgApp_mem_dgCycles x))
    (sumComponent_naturality a b)

private theorem component_addMaps {M N : RightModule k C} (a b : M ⟶ N) (x : Cᵒᵖ) :
    moduleComponent (addMaps a b) x = moduleComponent a x + moduleComponent b x := by
  ext1 i
  change ((addMaps a b).dgApp x : Cochain _ _ 0).v i i _ = _
  have hx : (addMaps a b).dgApp x = a.dgApp x + b.dgApp x :=
    DGNatTrans.dgApp_ofDGApp _ _ (sumComponent_naturality a b) x
  rw [hx]
  rfl

private theorem eq_of_components {M N : RightModule k C} {a b : M ⟶ N}
    (h : ∀ x : Cᵒᵖ, moduleComponent a x = moduleComponent b x) : a = b := by
  apply DGNatTrans.ext_dgApp
  intro x
  apply Cochain.ext₀
  intro i
  exact congrArg (fun f ↦ HomologicalComplex.Hom.f f i) (h x)

namespace MathlibExt.CategoryTheory.DGModuleBiproductModels

/-- **Sum of DG-module maps.** Over a field, the componentwise sum of two maps of right DG
modules is a map of right DG modules. -/
def moduleMapSum {M N : RightModule k C} (a b : M ⟶ N) : M ⟶ N := addMaps a b

/-- **Components of a sum of DG-module maps.** At every object the component of
`moduleMapSum a b` is the sum of the components of `a` and `b`. -/
theorem moduleComponent_moduleMapSum {M N : RightModule k C} (a b : M ⟶ N) (x : Cᵒᵖ) :
    moduleComponent (moduleMapSum a b) x = moduleComponent a x + moduleComponent b x :=
  component_addMaps a b x

/-- **DG-module maps are determined by their components.** Over a field, two maps of right DG
modules with the same component at every object are equal. -/
theorem moduleMap_ext_of_components {M N : RightModule k C} {a b : M ⟶ N}
    (h : ∀ x : Cᵒᵖ, moduleComponent a x = moduleComponent b x) : a = b :=
  eq_of_components h

end MathlibExt.CategoryTheory.DGModuleBiproductModels

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- The map of actual biproducts is normalized by both source inclusions. -/
def dg_module_biproduct_map (k : Type u) [Field k] (C : DGCat k)
    (M N M' N' : RightModule k C) (P : ModuleBiproductModel M N)
    (Q : ModuleBiproductModel M' N') (f : M ⟶ M') (g : N ⟶ N') :
    ModuleBiproductMapModel P Q f g where
  map := addMaps (P.fst ≫ f ≫ Q.inl) (P.snd ≫ g ≫ Q.inr)
  inl_eq := by
    apply eq_of_components
    intro x
    simp only [moduleComponent_comp, component_addMaps, Preadditive.comp_add, P.fst_eq, P.snd_eq,
      ← Category.assoc, P.inl_eq, biprod.inl_fst, biprod.inl_snd, Category.id_comp,
      zero_comp, add_zero]
  inr_eq := by
    apply eq_of_components
    intro x
    simp only [moduleComponent_comp, component_addMaps, Preadditive.comp_add, P.fst_eq, P.snd_eq,
      ← Category.assoc, P.inr_eq, biprod.inr_fst, biprod.inr_snd, Category.id_comp,
      zero_comp, zero_add]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
