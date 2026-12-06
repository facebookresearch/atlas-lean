/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import MathlibExt.CategoryTheory.Sites.ComponentFiberHomClassification

/-! # Tests for gluing sheaf morphisms from component fibers -/

namespace CategoryTheory.ComponentFiberHomClassificationTests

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

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def zeroAtOne : F.obj.obj (op 1) := (0 : Fin 1)
private def zeroAtZero : F.obj.obj (op 0) := (0 : Fin 2)
private def oneAtZero : F.obj.obj (op 0) := (1 : Fin 2)

private noncomputable def zeroComponent : (Sheaf.π₀ trivialNat).obj F :=
  colimit.ι F.obj (op 0) zeroAtZero
private noncomputable def oneComponent : (Sheaf.π₀ trivialNat).obj F :=
  colimit.ι F.obj (op 0) oneAtZero

private def sectionLabels : F.obj ⟶ (Functor.const ℕᵒᵖ).obj ℕ where
  app X := TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦ x.val)
  naturality := by intro X Y f; ext x; rfl

private noncomputable def readLabel : colimit F.obj ⟶ ℕ :=
  colimit.desc F.obj ⟨ℕ, sectionLabels⟩

private noncomputable def flag (a : (Sheaf.π₀ trivialNat).obj F) : Bool := decide (readLabel a = 0)

private theorem flag_zero : flag zeroComponent = true := by
  have h : readLabel zeroComponent = 0 :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, sectionLabels⟩ (op 0)) zeroAtZero
  simp [flag, h]

private theorem flag_one : flag oneComponent = false := by
  have h : readLabel oneComponent = 1 :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, sectionLabels⟩ (op 0)) oneAtZero
  simp [flag, h]

-- Define the index function and the maps into the target fibers before gluing any map F ⟶ G.
private noncomputable def index (a : (Sheaf.π₀ trivialNat).obj F) : (Sheaf.π₀ trivialNat).obj G :=
  colimit.ι G.obj (op 0) (flag a)

private noncomputable def pointLabel (a : (Sheaf.π₀ trivialNat).obj F) :
    (Sheaf.constantOfConnectedCovers trivialNat).obj (PUnit : Type) ⟶ G :=
  (Sheaf.constantOfConnectedCovers trivialNat).map (TypeCat.ofHom (fun _ ↦ flag a))

private theorem pointLabel_component (a : (Sheaf.π₀ trivialNat).obj F) :
    pointLabel a ≫ (Sheaf.π₀Adj trivialNat).unit.app G =
      Sheaf.componentPoint trivialNat G (index a) := by
  apply Sheaf.hom_ext
  ext U p
  change ((Sheaf.π₀Adj trivialNat).unit.app G).hom.app U (flag a) = index a
  rw [Sheaf.π₀Adj_unit_app_app]
  exact (ConcreteCategory.congr_hom (colimit.w G.obj (homOfLE (Nat.zero_le U.unop)).op)
    (flag a)).symm

private noncomputable def specifiedFiberMap (a : (Sheaf.π₀ trivialNat).obj F) :
    Sheaf.componentFiber trivialNat F a ⟶ Sheaf.componentFiber trivialNat G (index a) := by
  refine pullback.lift (f := (Sheaf.π₀Adj trivialNat).unit.app G)
    (g := Sheaf.componentPoint trivialNat G (index a))
    (Sheaf.componentFiberToPoint trivialNat F a ≫ pointLabel a)
    (Sheaf.componentFiberToPoint trivialNat F a) ?_
  rw [Category.assoc, pointLabel_component]

private theorem specifiedFiberMap_ι (a : (Sheaf.π₀ trivialNat).obj F) :
    specifiedFiberMap a ≫ Sheaf.componentFiberι trivialNat G (index a) =
      Sheaf.componentFiberToPoint trivialNat F a ≫ pointLabel a :=
  pullback.lift_fst _ _ _

private noncomputable def specifiedData : Sheaf.ComponentFiberHomData trivialNat F G :=
  ⟨index, specifiedFiberMap⟩

private noncomputable def glued : F ⟶ G :=
  (Sheaf.componentFiberHomEquiv trivialNat F G).symm specifiedData

private theorem glued_at_fiber (a : (Sheaf.π₀ trivialNat).obj F) (U : ℕᵒᵖ)
    (s : (Sheaf.componentFiber trivialNat F a).obj.obj U) :
    glued.hom.app U ((Sheaf.componentFiberι trivialNat F a).hom.app U s) = flag a := by
  have h : Sheaf.componentFiberι trivialNat F a ≫ glued =
      Sheaf.componentFiberToPoint trivialNat F a ≫ pointLabel a :=
    (Sheaf.ι_componentFiberHomDataGlue trivialNat specifiedData a).trans (specifiedFiberMap_ι a)
  exact congrArg (fun g : Sheaf.componentFiber trivialNat F a ⟶ G ↦ (g.hom.app U s : Bool)) h

private theorem zeroAtOne_component :
    ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 1) zeroAtOne = zeroComponent := by
  rw [Sheaf.π₀Adj_unit_app_app]
  exact (ConcreteCategory.congr_hom (colimit.w F.obj step.op) zeroAtOne).symm

private noncomputable def liftZero :
    (Sheaf.componentFiber trivialNat F zeroComponent).obj.obj (op 1) :=
  (Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).symm
    ⟨zeroAtOne, zeroAtOne_component⟩

-- Restrict a literal lift inside its source pullback and read the glued map on the restriction.
example : glued.hom.app (op 0) (F.obj.map step.op zeroAtOne) = true := by
  have hi : (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero = zeroAtOne :=
    congrArg Subtype.val
      ((Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).apply_symm_apply
        ⟨zeroAtOne, zeroAtOne_component⟩)
  let s := (Sheaf.componentFiber trivialNat F zeroComponent).obj.map step.op liftZero
  have h : (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 0) s =
      F.obj.map step.op zeroAtOne := by
    exact (ConcreteCategory.congr_hom
      ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.naturality step.op) liftZero).trans
        (congrArg (F.obj.map step.op) hi)
  exact (congrArg (glued.hom.app (op 0)) h.symm).trans
    ((glued_at_fiber zeroComponent (op 0) s).trans flag_zero)

-- The other independently specified fiber map yields the opposite Boolean label.
example : glued.hom.app (op 0) oneAtZero = false := by
  have hc : ((Sheaf.π₀Adj trivialNat).unit.app F).hom.app (op 0) oneAtZero = oneComponent := by
    rw [Sheaf.π₀Adj_unit_app_app]
    rfl
  let e := Sheaf.componentFiberSectionEquiv trivialNat F oneComponent (op 0)
  let s := e.symm ⟨oneAtZero, hc⟩
  have hi : (Sheaf.componentFiberι trivialNat F oneComponent).hom.app (op 0) s = oneAtZero :=
    congrArg Subtype.val (e.apply_symm_apply ⟨oneAtZero, hc⟩)
  exact (congrArg (glued.hom.app (op 0)) hi.symm).trans
    ((glued_at_fiber oneComponent (op 0) s).trans flag_one)

-- Classifying the glued map recovers the independently specified index at the other component.
example : (Sheaf.componentFiberHomEquiv trivialNat F G glued).1 oneComponent =
    colimit.ι G.obj (op 0) false := by
  have h := congrArg (fun data : Sheaf.ComponentFiberHomData trivialNat F G ↦ data.1 oneComponent)
    ((Sheaf.componentFiberHomEquiv trivialNat F G).apply_symm_apply specifiedData)
  exact h.trans (congrArg (colimit.ι G.obj (op 0)) flag_one)

-- Reading the recovered fiber map itself gives the independently specified target label.
example :
    (((Sheaf.componentFiberHomEquiv trivialNat F G glued).2 zeroComponent) ≫
      Sheaf.componentFiberι trivialNat G
        ((Sheaf.componentFiberHomEquiv trivialNat F G glued).1 zeroComponent)).hom.app
          (op 1) liftZero = true := by
  have h := congrArg
    (fun data : Sheaf.ComponentFiberHomData trivialNat F G ↦
      ((data.2 zeroComponent ≫ Sheaf.componentFiberι trivialNat G
        (data.1 zeroComponent)).hom.app (op 1) liftZero : Bool))
    ((Sheaf.componentFiberHomEquiv trivialNat F G).apply_symm_apply specifiedData)
  have hlabel := congrArg
    (fun f : Sheaf.componentFiber trivialNat F zeroComponent ⟶ G ↦
      (f.hom.app (op 1) liftZero : Bool)) (specifiedFiberMap_ι zeroComponent)
  exact h.trans (hlabel.trans flag_zero)

-- Start instead from a morphism defined on sections, not from component data. It gives the
-- opposite Boolean labels to the morphism obtained from the independently specified fibers.
private def directMap : F ⟶ G :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun x : Fin (2 - U.unop) ↦ decide (x.val = 1))
     naturality := by intro U V f; ext x; rfl }⟩

example : ¬ Function.Surjective (fun x ↦ directMap.hom.app (op 1) x) := by
  intro h
  obtain ⟨x, hx⟩ := h true
  have hzero : (x : Fin 1).val = 0 := Nat.lt_one_iff.mp (x : Fin 1).isLt
  change decide ((x : Fin 1).val = 1) = true at hx
  simp [hzero] at hx

private noncomputable def classifiedThenGlued : F ⟶ G :=
  (Sheaf.componentFiberHomEquiv trivialNat F G).symm
    (Sheaf.componentFiberHomEquiv trivialNat F G directMap)

private theorem classifiedThenGlued_eq : classifiedThenGlued = directMap :=
  (Sheaf.componentFiberHomEquiv trivialNat F G).symm_apply_apply directMap

-- The sheaf-map round trip reads false on the restriction of the actual lift over one.
example : classifiedThenGlued.hom.app (op 0)
    ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 0)
      ((Sheaf.componentFiber trivialNat F zeroComponent).obj.map step.op liftZero)) = false := by
  have hi : (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 1) liftZero = zeroAtOne :=
    congrArg Subtype.val
      ((Sheaf.componentFiberSectionEquiv trivialNat F zeroComponent (op 1)).apply_symm_apply
        ⟨zeroAtOne, zeroAtOne_component⟩)
  let s := (Sheaf.componentFiberι trivialNat F zeroComponent).hom.app (op 0)
    ((Sheaf.componentFiber trivialNat F zeroComponent).obj.map step.op liftZero)
  have hs : s = zeroAtZero := by
    exact (ConcreteCategory.congr_hom
      ((Sheaf.componentFiberι trivialNat F zeroComponent).hom.naturality step.op) liftZero).trans
        (congrArg (F.obj.map step.op) hi)
  have readback := congrArg (fun f : F ⟶ G ↦ (f.hom.app (op 0) s : Bool)) classifiedThenGlued_eq
  exact readback.trans (congrArg (fun x : F.obj.obj (op 0) ↦ (directMap.hom.app (op 0) x : Bool)) hs)

-- The other section over zero retains the distinct label true after the same round trip.
example : classifiedThenGlued.hom.app (op 0) oneAtZero = true :=
  congrArg (fun f : F ⟶ G ↦ (f.hom.app (op 0) oneAtZero : Bool)) classifiedThenGlued_eq

end CategoryTheory.ComponentFiberHomClassificationTests
