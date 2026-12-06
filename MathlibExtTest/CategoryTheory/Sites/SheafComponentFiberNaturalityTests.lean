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

private noncomputable abbrev coproductComparison :=
  (Sheaf.componentFiberCoproductNatIso trivialNat).app F

private theorem inverse_on_inclusion (a : (Sheaf.π₀ trivialNat).obj F) :
    Sheaf.componentFiberι trivialNat F a ≫ coproductComparison.inv =
      Sigma.ι (Sheaf.componentFiber trivialNat F) a := by
  change _ ≫ (Sheaf.componentFiberCoproductIso trivialNat F).inv = _
  rw [Iso.comp_inv_eq]
  exact (Sheaf.ι_componentFiberCoproductIso_hom trivialNat F a).symm

-- The actual inverse recovers the native summand and the literal lift at each label.
example : coproductComparison.inv.hom.app (op 1) zeroAtOne =
    (Sigma.ι (Sheaf.componentFiber trivialNat F) zeroComponent).hom.app (op 1) liftZero := by
  have h := congrArg
    (fun k : Sheaf.componentFiber trivialNat F zeroComponent ⟶
      (Sheaf.componentFiberCoproductFunctor trivialNat).obj F ↦ k.hom.app (op 1) liftZero)
    (inverse_on_inclusion zeroComponent)
  exact (congrArg (coproductComparison.inv.hom.app (op 1)) liftZero_ι.symm).trans h

example : coproductComparison.inv.hom.app (op 0) oneAtZero =
    (Sigma.ι (Sheaf.componentFiber trivialNat F) oneComponent).hom.app (op 0) liftOne := by
  have h := congrArg
    (fun k : Sheaf.componentFiber trivialNat F oneComponent ⟶
      (Sheaf.componentFiberCoproductFunctor trivialNat).obj F ↦ k.hom.app (op 0) liftOne)
    (inverse_on_inclusion oneComponent)
  exact (congrArg (coproductComparison.inv.hom.app (op 0)) liftOne_ι.symm).trans h

private noncomputable def identityTransport :
    Sheaf.componentFiber trivialNat F ((Sheaf.π₀ trivialNat).map (𝟙 F) zeroComponent) ⟶
      Sheaf.componentFiber trivialNat F zeroComponent :=
  eqToHom (congrArg (Sheaf.componentFiber trivialNat F)
    (ConcreteCategory.congr_hom ((Sheaf.π₀ trivialNat).map_id F) zeroComponent))

-- Evaluate the transported identity fiber map at the lifted section over one.
example : identityTransport.hom.app (op 1)
    ((Sheaf.componentFiberMap trivialNat (𝟙 F) zeroComponent).hom.app (op 1) liftZero) = liftZero :=
  congrArg (fun k : Sheaf.componentFiber trivialNat F zeroComponent ⟶
    Sheaf.componentFiber trivialNat F zeroComponent ↦ k.hom.app (op 1) liftZero)
    (Sheaf.componentFiberMap_id trivialNat F zeroComponent)

private def complement : G ⟶ G :=
  (Sheaf.constantOfConnectedCovers trivialNat).map (TypeCat.ofHom Bool.not)

example : complement ≠ 𝟙 G := by
  intro h
  exact Bool.false_ne_true (congrArg (fun k : G ⟶ G ↦ (k.hom.app (op 0) true : Bool)) h)

private noncomputable def compTransport :
    Sheaf.componentFiber trivialNat G ((Sheaf.π₀ trivialNat).map (flags ≫ complement) zeroComponent) ⟶
      Sheaf.componentFiber trivialNat G ((Sheaf.π₀ trivialNat).map complement
        (targetIndex zeroComponent)) :=
  eqToHom (congrArg (Sheaf.componentFiber trivialNat G)
    (ConcreteCategory.congr_hom ((Sheaf.π₀ trivialNat).map_comp flags complement) zeroComponent))

-- Transport the composite fiber map to the iterated index before taking the actual projection.
-- Complement changes the previous true readback at this lift to false.
example :
    (Sheaf.componentFiberι trivialNat G
      ((Sheaf.π₀ trivialNat).map complement (targetIndex zeroComponent))).hom.app (op 1)
      (compTransport.hom.app (op 1)
        ((Sheaf.componentFiberMap trivialNat (flags ≫ complement) zeroComponent).hom.app
          (op 1) liftZero)) = false := by
  have hcomp : Sheaf.componentFiberMap trivialNat (flags ≫ complement) zeroComponent ≫
      compTransport = Sheaf.componentFiberMap trivialNat flags zeroComponent ≫
        Sheaf.componentFiberMap trivialNat complement (targetIndex zeroComponent) :=
    Sheaf.componentFiberMap_comp trivialNat flags complement zeroComponent
  have projected :
      (Sheaf.componentFiberMap trivialNat (flags ≫ complement) zeroComponent ≫ compTransport) ≫
        Sheaf.componentFiberι trivialNat G
          ((Sheaf.π₀ trivialNat).map complement (targetIndex zeroComponent)) =
      Sheaf.componentFiberι trivialNat F zeroComponent ≫ flags ≫ complement := by
    rw [hcomp]
    simp
  have atLift := congrArg (fun k : Sheaf.componentFiber trivialNat F zeroComponent ⟶ G ↦
    (k.hom.app (op 1) liftZero : Bool)) projected
  change _ = complement.hom.app (op 1) (flags.hom.app (op 1)
    ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero)) at atLift
  rw [liftZero_ι] at atLift
  exact atLift

end CategoryTheory.SheafComponentFiberNaturalityTests
