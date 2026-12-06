/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Filtered.Final
import MathlibExt.CategoryTheory.Sites.ConnectedComponents

/-! # Tests for connected components of sheaves -/

namespace CategoryTheory.ConnectedComponentsTests

open Limits Opposite

private abbrev trivialNat : GrothendieckTopology ℕ := ⊥

private instance : trivialNat.IsLocallyConnectedSite where
  isConnected_of_mem := by
    intro X S hS
    have htop := GrothendieckTopology.bot_covering.mp hS
    subst S
    let anchor := (⊤ : Sieve X).arrows.categoryMk (𝟙 X) trivial
    apply isConnected_of_isTerminal (x := anchor)
    refine IsTerminal.ofUniqueHom (fun arrow ↦ ⟨Over.homMk arrow.obj.hom (Category.comp_id _)⟩) ?_
    intro arrow f
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- The presheaf has two sections over zero and one over one; restriction along zero to one
includes the latter as the section of index zero. -/
private def shrinking : ℕᵒᵖ ⥤ Type where
  obj X := Fin (2 - X.unop)
  map f := TypeCat.ofHom (Fin.castLE (Nat.sub_le_sub_left (leOfHom f.unop) 2))
  map_id _ := by ext element; rfl
  map_comp _ _ := by ext element; rfl

private def F : Sheaf trivialNat (Type 0) := ⟨shrinking, Presheaf.isSheaf_bot shrinking⟩

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)

private def sectionOne : F.obj.obj (op 1) := (0 : Fin 1)

private def label : F ⟶ (Sheaf.constantOfConnectedCovers trivialNat).obj ℕ :=
  ⟨{ app := fun X ↦ TypeCat.ofHom (fun element : Fin (2 - X.unop) ↦ 10 + element.val)
     naturality := by
       intro X Y f
       ext element
       rfl }⟩

-- The restriction is not surjective. In particular this is not just a constant-sheaf client.
example : ¬ Function.Surjective (fun element ↦ F.obj.map step.op element) := by
  intro h
  obtain ⟨element, equation⟩ := h (1 : Fin 2)
  have hzero : (element : Fin 1).val = 0 := Nat.lt_one_iff.mp (element : Fin 1).isLt
  have hone : (element : Fin 1).val = 1 := congrArg (fun value : Fin 2 ↦ value.val) equation
  exact Nat.zero_ne_one (hzero.symm.trans hone)

-- The unit identifies the sections related by the nonidentity restriction.
example :
    ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 0) (F.obj.map step.op sectionOne) =
      ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 1) sectionOne := by
  simp only [Sheaf.π₀Adj_unit_app_app]
  exact ConcreteCategory.congr_hom (colimit.w F.obj step.op) sectionOne

-- The forward hom map is evaluated at a section away from the least object.
example (f : (Sheaf.π₀ trivialNat).obj F ⟶ ℕ) :
    ((Sheaf.π₀Adj trivialNat).homEquiv F ℕ f).hom.app (op 1) sectionOne =
      f (((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 0)
        (F.obj.map step.op sectionOne)) := by
  rw [Sheaf.π₀Adj_homEquiv_app, Sheaf.π₀Adj_unit_app_app]
  exact congrArg f (ConcreteCategory.congr_hom (colimit.w F.obj step.op) sectionOne).symm

-- The reverse hom map evaluates the cocone morphism at the same nontrivial section.
example :
    ((Sheaf.π₀Adj trivialNat).homEquiv F ℕ).symm label (colimit.ι F.obj (op 1) sectionOne) = 10 := by
  rw [Sheaf.π₀Adj_homEquiv_symm]
  calc
    _ = label.hom.app (op 1) sectionOne :=
      ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, label.hom⟩ (op 1)) sectionOne
    _ = _ := rfl

-- Applying the counit after the image of that section under the labelled sheaf map
-- recovers its label. This tests the canonical map, not just an isomorphic value type.
example :
    (Sheaf.π₀Adj trivialNat).counit.app ℕ
      ((Sheaf.π₀ trivialNat).map label (colimit.ι F.obj (op 1) sectionOne)) = (10 : ℕ) := by
  rw [Sheaf.π₀Adj_counit_app]
  have h := ConcreteCategory.congr_hom (colimit.ι_map label.hom (op 1)) sectionOne
  change colim.map label.hom (colimit.ι F.obj (op 1) sectionOne) =
    colimit.ι ((Functor.const ℕᵒᵖ).obj ℕ) (op 1) (label.hom.app (op 1) sectionOne) at h
  let constant := (Functor.const ℕᵒᵖ).obj ℕ
  change colimit.desc constant ⟨ℕ, 𝟙 constant⟩
    (colim.map label.hom (colimit.ι F.obj (op 1) sectionOne)) = (10 : ℕ)
  rw [h]
  calc
    _ = label.hom.app (op 1) sectionOne := ConcreteCategory.congr_hom
      (colimit.ι_desc (⟨ℕ, 𝟙 constant⟩ : Cocone constant) (op 1)) (label.hom.app (op 1) sectionOne)
    _ = _ := rfl

example [HasSheafify trivialNat (Type 0)] (A : Type) :
    ((Sheaf.constantOfConnectedCoversIso trivialNat).hom.app A).hom =
      toSheafify trivialNat ((Functor.const ℕᵒᵖ).obj A) :=
  Sheaf.constantOfConnectedCoversIso_hom_app trivialNat A

example [HasSheafify trivialNat (Type 0)] :
    Nonempty (Sheaf.π₀ trivialNat ⊣ constantSheaf trivialNat (Type 0)) :=
  ⟨Sheaf.π₀ConstantSheafAdj trivialNat⟩

-- In the opposite site, zero is terminal, hence the indexing category is sifted. The
-- underlying-presheaf colimit preserves products for any choice of topology on this site.
example (J : GrothendieckTopology ℕ) (G H : Sheaf J (Type 0)) :
    Nonempty ((Sheaf.colimUnderlyingPresheaf J).obj (G ⨯ H) ≅
      (Sheaf.colimUnderlyingPresheaf J).obj G ⨯ (Sheaf.colimUnderlyingPresheaf J).obj H) := by
  let : HasTerminal ℕᵒᵖ := (IsTerminal.ofUniqueHom (X := op (0 : ℕ))
    (fun X ↦ (homOfLE (Nat.zero_le X.unop)).op)
    (fun _ _ ↦ Subsingleton.elim _ _)).hasTerminal
  let : IsSifted ℕᵒᵖ := IsFiltered.isSifted
  exact ⟨PreservesLimitPair.iso (Sheaf.colimUnderlyingPresheaf J) G H⟩

end CategoryTheory.ConnectedComponentsTests
