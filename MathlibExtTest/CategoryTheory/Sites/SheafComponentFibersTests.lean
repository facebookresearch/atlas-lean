/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import MathlibExt.CategoryTheory.Sites.SheafComponentFibers

/-! # Tests for sheaf component fibers -/

namespace CategoryTheory.SheafComponentFibersTests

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

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def zeroAtOne : F.obj.obj (op 1) := (0 : Fin 1)
private def zeroAtZero : F.obj.obj (op 0) := (0 : Fin 2)
private def oneAtZero : F.obj.obj (op 0) := (1 : Fin 2)

-- The restriction is not surjective, so this is not a constant diagram.
example : ¬ Function.Surjective (fun x ↦ F.obj.map step.op x) := by
  intro h
  obtain ⟨x, hx⟩ := h oneAtZero
  have hzero : (x : Fin 1).val = 0 := Nat.lt_one_iff.mp (x : Fin 1).isLt
  have hone : (x : Fin 1).val = 1 := congrArg (fun y : Fin 2 ↦ y.val) hx
  exact Nat.zero_ne_one (hzero.symm.trans hone)

private noncomputable def zeroComponent : (Sheaf.π₀ trivialNat).obj F :=
  colimit.ι F.obj (op 0) zeroAtZero

private noncomputable def oneComponent : (Sheaf.π₀ trivialNat).obj F :=
  colimit.ι F.obj (op 0) oneAtZero

private def labels : F ⟶ (Sheaf.constantOfConnectedCovers trivialNat).obj ℕ :=
  ⟨{ app := fun X ↦ TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦ x.val)
     naturality := by
       intro X Y f
       ext x
       rfl }⟩

-- The two indices of the coproduct really differ.
example : zeroComponent ≠ oneComponent := by
  intro h
  let readLabel := colimit.desc F.obj ⟨ℕ, labels.hom⟩
  have h₀ : readLabel zeroComponent = 0 :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, labels.hom⟩ (op 0)) zeroAtZero
  have h₁ : readLabel oneComponent = 1 :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, labels.hom⟩ (op 0)) oneAtZero
  exact Nat.zero_ne_one (h₀.symm.trans ((congrArg readLabel h).trans h₁))

private theorem unitZeroAtOne :
    ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 1) zeroAtOne = zeroComponent := by
  rw [Sheaf.π₀Adj_unit_app_app]
  exact (ConcreteCategory.congr_hom (colimit.w F.obj step.op) zeroAtOne).symm

private theorem unitOneAtZero :
    ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 0) oneAtZero = oneComponent := by
  rw [Sheaf.π₀Adj_unit_app_app]
  rfl

private noncomputable def liftZero :
    (Sheaf.componentFiber trivialNat F zeroComponent).obj.obj (op 1) :=
  (Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).symm
    ⟨zeroAtOne, unitZeroAtOne⟩

private noncomputable def liftOne :
    (Sheaf.componentFiber trivialNat F oneComponent).obj.obj (op 0) :=
  (Sheaf.componentFiberSectionEquiv trivialNat F oneComponent (op 0)).symm
    ⟨oneAtZero, unitOneAtZero⟩

private theorem liftZero_ι :
    (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero = zeroAtOne :=
  congrArg Subtype.val
    ((Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).apply_symm_apply
      ⟨zeroAtOne, unitZeroAtOne⟩)

private theorem liftOne_ι :
    (Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) liftOne = oneAtZero :=
  congrArg Subtype.val
    ((Sheaf.componentFiberSectionEquiv trivialNat F oneComponent (op 0)).apply_symm_apply
      ⟨oneAtZero, unitOneAtZero⟩)

-- Restricting in the actual pullback and reading its first projection recovers the old restriction.
example : (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 0)
    ((Sheaf.componentFiber trivialNat F zeroComponent).obj.map step.op liftZero) = zeroAtZero := by
  have h := ConcreteCategory.congr_hom
    ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.naturality step.op) liftZero
  calc
    _ = F.obj.map step.op ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app
        (op 1) liftZero) := h
    _ = _ := by rw [liftZero_ι]; rfl

private noncomputable def labeledCofan : Cofan (Sheaf.componentFiber trivialNat F) :=
  Cofan.mk ((Sheaf.constantOfConnectedCovers trivialNat).obj ℕ)
    (fun a ↦ Sheaf.componentFiberι trivialNat F a ≫ labels)

private noncomputable def combinedLabel :=
  (Sheaf.componentFiberCofanIsColimit trivialNat F).desc labeledCofan

-- Descending through the actual coproduct recovers the prescribed labels on each chosen lift.
example : combinedLabel.hom.app (op 1) zeroAtOne = (0 : ℕ) := by
  have h := (Sheaf.componentFiberCofanIsColimit trivialNat F).fac labeledCofan ⟨zeroComponent⟩
  have hU := congrArg
    (fun f : Sheaf.componentFiber trivialNat F zeroComponent ⟶ labeledCofan.pt ↦
      (f.hom.app (op 1) liftZero : ℕ)) h
  have incl : (combinedLabel.hom.app (op 1) zeroAtOne : ℕ) =
      (combinedLabel.hom.app (op 1)
        ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero) : ℕ) :=
    congrArg (fun x : F.obj.obj (op 1) ↦ (combinedLabel.hom.app (op 1) x : ℕ)) liftZero_ι.symm
  have readback : (labels.hom.app (op 1)
      ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero) : ℕ) = (0 : ℕ) := by
    rw [liftZero_ι]
    rfl
  exact incl.trans (hU.trans readback)

example : combinedLabel.hom.app (op 0) oneAtZero = (1 : ℕ) := by
  have h := (Sheaf.componentFiberCofanIsColimit trivialNat F).fac labeledCofan ⟨oneComponent⟩
  have hU := congrArg
    (fun f : Sheaf.componentFiber trivialNat F oneComponent ⟶ labeledCofan.pt ↦
      (f.hom.app (op 0) liftOne : ℕ)) h
  have incl : (combinedLabel.hom.app (op 0) oneAtZero : ℕ) =
      (combinedLabel.hom.app (op 0)
        ((Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) liftOne) : ℕ) :=
    congrArg (fun x : F.obj.obj (op 0) ↦ (combinedLabel.hom.app (op 0) x : ℕ)) liftOne_ι.symm
  have readback : (labels.hom.app (op 0)
      ((Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) liftOne) : ℕ) = (1 : ℕ) := by
    rw [liftOne_ι]
    rfl
  exact incl.trans (hU.trans readback)

example : Nonempty (IsTerminal ((Sheaf.π₀ trivialNat).obj
    (Sheaf.componentFiber trivialNat F zeroComponent))) :=
  ⟨Sheaf.isTerminalπ₀ComponentFiber trivialNat F zeroComponent⟩

-- These are the literal classes represented by the chosen sections of the two pullbacks.
private noncomputable def zeroFiberClass :
    (Sheaf.π₀ trivialNat).obj (Sheaf.componentFiber trivialNat F zeroComponent) :=
  colimit.ι (Sheaf.componentFiber trivialNat F zeroComponent).obj (op 1) liftZero

private noncomputable def oneFiberClass :
    (Sheaf.π₀ trivialNat).obj (Sheaf.componentFiber trivialNat F oneComponent) :=
  colimit.ι (Sheaf.componentFiber trivialNat F oneComponent).obj (op 0) liftOne

-- The terminal arrow picks the literal class over one, whose image is the zero component
-- represented after restriction to zero.
example :
    (Sheaf.isTerminalπ₀ComponentFiber trivialNat F zeroComponent).from (PUnit : Type) PUnit.unit =
        zeroFiberClass ∧
      (Sheaf.π₀ trivialNat).map (Sheaf.componentFiberι trivialNat F zeroComponent)
        zeroFiberClass = zeroComponent := by
  let terminal := Sheaf.isTerminalπ₀ComponentFiber trivialNat F zeroComponent
  constructor
  · exact ConcreteCategory.congr_hom
      (terminal.hom_ext (terminal.from (PUnit : Type)) (TypeCat.ofHom fun _ ↦ zeroFiberClass))
      PUnit.unit
  · calc
      _ = colimit.ι F.obj (op 1)
          ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero) :=
        ConcreteCategory.congr_hom
          (colimit.ι_map (Sheaf.componentFiberι trivialNat F zeroComponent).hom (op 1)) liftZero
      _ = zeroComponent := by
        rw [liftZero_ι]
        exact (ConcreteCategory.congr_hom (colimit.w F.obj step.op) zeroAtOne).symm

-- The other fiber's terminal arrow and inclusion recover the one-labelled class over zero.
example :
    (Sheaf.isTerminalπ₀ComponentFiber trivialNat F oneComponent).from (PUnit : Type) PUnit.unit =
        oneFiberClass ∧
      (Sheaf.π₀ trivialNat).map (Sheaf.componentFiberι trivialNat F oneComponent)
        oneFiberClass = oneComponent := by
  let terminal := Sheaf.isTerminalπ₀ComponentFiber trivialNat F oneComponent
  constructor
  · exact ConcreteCategory.congr_hom
      (terminal.hom_ext (terminal.from (PUnit : Type)) (TypeCat.ofHom fun _ ↦ oneFiberClass))
      PUnit.unit
  · calc
      _ = colimit.ι F.obj (op 0)
          ((Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) liftOne) :=
        ConcreteCategory.congr_hom
          (colimit.ι_map (Sheaf.componentFiberι trivialNat F oneComponent).hom (op 0)) liftOne
      _ = oneComponent := congrArg (colimit.ι F.obj (op 0)) liftOne_ι

end CategoryTheory.SheafComponentFibersTests
