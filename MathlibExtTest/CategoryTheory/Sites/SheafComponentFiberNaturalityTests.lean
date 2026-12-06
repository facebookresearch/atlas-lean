/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import MathlibExt.CategoryTheory.Sites.SheafComponentFiberNaturality

/-! # Tests for naturality of component fibers -/

namespace CategoryTheory.SheafComponentFiberNaturalityTests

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

private def shrinking : ℕᵒᵖ ⥤ Type where
  obj X := Fin (2 - X.unop)
  map f := TypeCat.ofHom (Fin.castLE (Nat.sub_le_sub_left (leOfHom f.unop) 2))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private def F : Sheaf trivialNat (Type 0) := ⟨shrinking, Presheaf.isSheaf_bot shrinking⟩
private abbrev G : Sheaf trivialNat (Type 0) := (Sheaf.constantOfConnectedCovers trivialNat).obj Bool

-- The sheaf morphism sends the zero-labelled sections to true and the one-labelled sections
-- to false. In particular it is not a map that identifies the two labels.
private def flags : F ⟶ G :=
  ⟨{ app := fun X ↦ TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦ decide (x.val = 0))
     naturality := by intro X Y f; ext x; rfl }⟩

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def zeroAtOne : F.obj.obj (op 1) := (0 : Fin 1)
private def zeroAtZero : F.obj.obj (op 0) := (0 : Fin 2)
private def oneAtZero : F.obj.obj (op 0) := (1 : Fin 2)

private noncomputable def zeroComponent : (Sheaf.π₀ trivialNat).obj F :=
  colimit.ι F.obj (op 0) zeroAtZero
private noncomputable def oneComponent : (Sheaf.π₀ trivialNat).obj F :=
  colimit.ι F.obj (op 0) oneAtZero

private theorem zeroAtOne_component :
    ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 1) zeroAtOne = zeroComponent := by
  rw [Sheaf.π₀Adj_unit_app_app]
  exact (ConcreteCategory.congr_hom (colimit.w F.obj step.op) zeroAtOne).symm

private theorem oneAtZero_component :
    ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 0) oneAtZero = oneComponent := by
  rw [Sheaf.π₀Adj_unit_app_app]
  rfl

private noncomputable def liftZero :
    (Sheaf.componentFiber trivialNat F zeroComponent).obj.obj (op 1) :=
  (Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).symm
    ⟨zeroAtOne, zeroAtOne_component⟩

private noncomputable def liftOne :
    (Sheaf.componentFiber trivialNat F oneComponent).obj.obj (op 0) :=
  (Sheaf.componentFiberSectionEquiv trivialNat F oneComponent (op 0)).symm
    ⟨oneAtZero, oneAtZero_component⟩

private theorem liftZero_ι :
    (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero = zeroAtOne :=
  congrArg Subtype.val
    ((Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).apply_symm_apply
      ⟨zeroAtOne, zeroAtOne_component⟩)

private theorem liftOne_ι :
    (Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) liftOne = oneAtZero :=
  congrArg Subtype.val
    ((Sheaf.componentFiberSectionEquiv trivialNat F oneComponent (op 0)).apply_symm_apply
      ⟨oneAtZero, oneAtZero_component⟩)

private noncomputable abbrev targetIndex (a : (Sheaf.π₀ trivialNat).obj F) :=
  (Sheaf.π₀ trivialNat).map flags a

-- The actual images of the two indices remain distinct.
example : targetIndex zeroComponent ≠ targetIndex oneComponent := by
  intro h
  have h₀ : targetIndex zeroComponent = colimit.ι G.obj (op 0) true :=
    ConcreteCategory.congr_hom (colimit.ι_map flags.hom (op 0)) zeroAtZero
  have h₁ : targetIndex oneComponent = colimit.ι G.obj (op 0) false :=
    ConcreteCategory.congr_hom (colimit.ι_map flags.hom (op 0)) oneAtZero
  let read := colimit.desc G.obj ⟨Bool, 𝟙 G.obj⟩
  have ht : read (colimit.ι G.obj (op 0) true) = true :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨Bool, 𝟙 G.obj⟩ (op 0)) true
  have hf : read (colimit.ι G.obj (op 0) false) = false :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨Bool, 𝟙 G.obj⟩ (op 0)) false
  exact Bool.false_ne_true ((hf.symm.trans (congrArg read (h₁.symm.trans (h.symm.trans h₀)))).trans ht)

-- Compute the target projection after an actual restriction in the source fiber.
example :
    (Sheaf.componentFiberι trivialNat G (targetIndex zeroComponent)).hom.app (op 0)
      ((Sheaf.componentFiberMap trivialNat flags zeroComponent).hom.app (op 0)
        ((Sheaf.componentFiber trivialNat F zeroComponent).obj.map step.op liftZero)) = true := by
  let s := (Sheaf.componentFiber trivialNat F zeroComponent).obj.map step.op liftZero
  have sourceRestriction :
      (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 0) s = zeroAtZero := by
    calc
      _ = F.obj.map step.op
          ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero) :=
        ConcreteCategory.congr_hom
          ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.naturality step.op) liftZero
      _ = _ := by rw [liftZero_ι]; rfl
  have projected := congrArg
    (fun k : Sheaf.componentFiber trivialNat F zeroComponent ⟶ G ↦ (k.hom.app (op 0) s : Bool))
    (Sheaf.componentFiberMap_ι trivialNat flags zeroComponent)
  change _ = flags.hom.app (op 0)
    ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 0) s) at projected
  rw [sourceRestriction] at projected
  exact projected

example : (Sheaf.componentFiberι trivialNat G (targetIndex oneComponent)).hom.app (op 0)
      ((Sheaf.componentFiberMap trivialNat flags oneComponent).hom.app (op 0) liftOne) = false := by
  have projected := congrArg
    (fun k : Sheaf.componentFiber trivialNat F oneComponent ⟶ G ↦
      (k.hom.app (op 0) liftOne : Bool)) (Sheaf.componentFiberMap_ι trivialNat flags oneComponent)
  change _ = flags.hom.app (op 0)
    ((Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) liftOne) at projected
  rw [liftOne_ι] at projected
  exact projected

attribute [local instance] Sheaf.hasCoproductComponentFibers

-- The actual coproduct map followed by the natural comparison reads true at the first fiber.
example :
    ((Sheaf.componentFiberCoproductNatIso trivialNat).hom.app G).hom.app (op 1)
      (((Sheaf.componentFiberCoproductFunctor trivialNat).map flags).hom.app (op 1)
        ((Sigma.ι (Sheaf.componentFiber trivialNat F) zeroComponent).hom.app (op 1) liftZero)) =
      true := by
  have h : Sigma.ι (Sheaf.componentFiber trivialNat F) zeroComponent ≫
        (Sheaf.componentFiberCoproductFunctor trivialNat).map flags ≫
        (Sheaf.componentFiberCoproductNatIso trivialNat).hom.app G =
      Sheaf.componentFiberι trivialNat F zeroComponent ≫ flags := by
    change _ ≫ Sheaf.componentFiberCoproductMap trivialNat flags ≫
      (Sheaf.componentFiberCoproductIso trivialNat G).hom = _
    simp
  have atSection := congrArg
    (fun k : Sheaf.componentFiber trivialNat F zeroComponent ⟶ G ↦
      (k.hom.app (op 1) liftZero : Bool)) h
  change _ = flags.hom.app (op 1)
    ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero) at atSection
  rw [liftZero_ι] at atSection
  exact atSection

end CategoryTheory.SheafComponentFiberNaturalityTests
