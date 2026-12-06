/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import MathlibExt.CategoryTheory.Sites.ComponentsOfPointwiseSheafCoproducts

/-! # Tests for components of pointwise coproducts -/

namespace CategoryTheory.ComponentsOfPointwiseSheafCoproductsTests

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

private abbrev shrinking : ℕᵒᵖ ⥤ Type where
  obj X := Fin (2 - X.unop)
  map f := TypeCat.ofHom (Fin.castLE (Nat.sub_le_sub_left (leOfHom f.unop) 2))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private abbrev summands (_ : Bool) : Sheaf trivialNat (Type 0) :=
  ⟨shrinking, Presheaf.isSheaf_bot shrinking⟩

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def zeroAtOne : Fin (2 - (1 : ℕ)) := 0
private def zeroAtZero : Fin (2 - (0 : ℕ)) := 0
private def oneAtZero : Fin (2 - (0 : ℕ)) := 1

-- In the false-labelled summand, read the class over one at the actual restriction over zero.
example :
    Sheaf.pointwiseSumComponentsEquiv summands
      (colimit.ι (Sheaf.pointwiseSum summands).obj (op 1) ⟨false, zeroAtOne⟩) =
    ⟨false, colimit.ι (summands false).obj (op 0) zeroAtZero⟩ := by
  rw [Sheaf.pointwiseSumComponentsEquiv_ι]
  exact congrArg (Sigma.mk false)
    (ConcreteCategory.congr_hom (colimit.w (summands false).obj step.op) zeroAtOne).symm

-- Use the inverse comparison on the other label and a different underlying value.
example :
    (Sheaf.pointwiseSumComponentsEquiv summands).symm
      ⟨true, colimit.ι (summands true).obj (op 0) oneAtZero⟩ =
    colimit.ι (Sheaf.pointwiseSum summands).obj (op 0) ⟨true, oneAtZero⟩ :=
  Sheaf.pointwiseSumComponentsEquiv_symm_ι summands (op 0) true oneAtZero

private def sectionLabels (i : Bool) : (summands i).obj ⟶ (Functor.const ℕᵒᵖ).obj ℕ where
  app X := TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦ x.val)
  naturality := by intro X Y f; ext x; rfl

-- Even within a single family label, the comparison distinguishes different components.
example :
    Sheaf.pointwiseSumComponentsEquiv summands
      (colimit.ι (Sheaf.pointwiseSum summands).obj (op 0) ⟨false, zeroAtZero⟩) ≠
    Sheaf.pointwiseSumComponentsEquiv summands
      (colimit.ι (Sheaf.pointwiseSum summands).obj (op 0) ⟨false, oneAtZero⟩) := by
  intro h
  rw [Sheaf.pointwiseSumComponentsEquiv_ι, Sheaf.pointwiseSumComponentsEquiv_ι] at h
  have he : colimit.ι (summands false).obj (op 0) zeroAtZero =
      colimit.ι (summands false).obj (op 0) oneAtZero := eq_of_heq (Sigma.mk.inj h).2
  let read := colimit.desc (summands false).obj ⟨ℕ, sectionLabels false⟩
  have h₀ : read (colimit.ι (summands false).obj (op 0) zeroAtZero) = 0 :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, sectionLabels false⟩ (op 0)) zeroAtZero
  have h₁ : read (colimit.ι (summands false).obj (op 0) oneAtZero) = 1 :=
    ConcreteCategory.congr_hom (colimit.ι_desc ⟨ℕ, sectionLabels false⟩ (op 0)) oneAtZero
  exact Nat.zero_ne_one (h₀.symm.trans ((congrArg read he).trans h₁))

private def targets (_ : Bool) : Sheaf trivialNat (Type 0) :=
  (Sheaf.constantOfConnectedCovers trivialNat).obj Bool

private def flags (i : Bool) : summands i ⟶ targets i :=
  ⟨{ app := fun X ↦ TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦
       if i then decide (x.val = 1) else decide (x.val = 0))
     naturality := by intro X Y f; ext x; rfl }⟩

-- Natural transport by an actual family of morphisms changes the value but keeps the tag.
example : Sheaf.pointwiseSumComponentsEquiv targets
      ((Sheaf.π₀ trivialNat).map (Sheaf.pointwiseSumMap flags)
        (colimit.ι (Sheaf.pointwiseSum summands).obj (op 1) ⟨false, zeroAtOne⟩)) =
    ⟨false, colimit.ι (targets false).obj (op 1) true⟩ := by
  rw [Sheaf.pointwiseSumComponentsEquiv_natural, Sheaf.pointwiseSumComponentsEquiv_ι]
  exact congrArg (Sigma.mk false)
    (ConcreteCategory.congr_hom (colimit.ι_map (flags false).hom (op 1)) zeroAtOne)

-- The same section at the true label uses a different map, keeping its own tag.
example : Sheaf.pointwiseSumComponentsEquiv targets
      ((Sheaf.π₀ trivialNat).map (Sheaf.pointwiseSumMap flags)
        (colimit.ι (Sheaf.pointwiseSum summands).obj (op 1) ⟨true, zeroAtOne⟩)) =
    ⟨true, colimit.ι (targets true).obj (op 1) false⟩ := by
  rw [Sheaf.pointwiseSumComponentsEquiv_natural, Sheaf.pointwiseSumComponentsEquiv_ι]
  exact congrArg (Sigma.mk true)
    (ConcreteCategory.congr_hom (colimit.ι_map (flags true).hom (op 1)) zeroAtOne)

private noncomputable def readTarget (a : Σ i, (Sheaf.π₀ trivialNat).obj (targets i)) : Bool × Bool :=
  (a.1, colimit.desc (targets a.1).obj ⟨Bool, 𝟙 _⟩ a.2)

-- The naturality comparison preserves each label and the constant-colimit reader separates
-- the target values obtained from the same input section.
example (i : Bool) : readTarget (Sheaf.pointwiseSumComponentsEquiv targets
      ((Sheaf.π₀ trivialNat).map (Sheaf.pointwiseSumMap flags)
        (colimit.ι (Sheaf.pointwiseSum summands).obj (op 1) ⟨i, zeroAtOne⟩))) = (i, !i) := by
  rw [Sheaf.pointwiseSumComponentsEquiv_natural, Sheaf.pointwiseSumComponentsEquiv_ι]
  apply congrArg (Prod.mk i)
  have hm := ConcreteCategory.congr_hom (colimit.ι_map (flags i).hom (op 1)) zeroAtOne
  have hr := ConcreteCategory.congr_hom
    (colimit.ι_desc (⟨Bool, 𝟙 _⟩ : Cocone (targets i).obj) (op 1))
      ((flags i).hom.app (op 1) zeroAtOne)
  exact (congrArg (colimit.desc (targets i).obj ⟨Bool, 𝟙 _⟩) hm).trans
    (hr.trans (show (flags i).hom.app (op 1) zeroAtOne = !i by cases i <;> rfl))

private def taggedLabels : (Sheaf.pointwiseSum summands).obj ⟶
    (Functor.const ℕᵒᵖ).obj (Bool × ℕ) where
  app U := TypeCat.ofHom (fun (x : Σ _ : Bool, Fin (2 - U.unop)) ↦ (x.1, x.2.val))
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    rfl

private noncomputable def readTagged : colimit (Sheaf.pointwiseSum summands).obj ⟶ Bool × ℕ :=
  colimit.desc _ ⟨Bool × ℕ, taggedLabels⟩

-- The inverse lands in a class whose tag and value can both be read from the actual colimit.
example : readTagged ((Sheaf.pointwiseSumComponentsEquiv summands).symm
      ⟨false, colimit.ι (summands false).obj (op 1) zeroAtOne⟩) = (false, 0) :=
  (congrArg readTagged
    (Sheaf.pointwiseSumComponentsEquiv_symm_ι summands (op 1) false zeroAtOne)).trans
    (ConcreteCategory.congr_hom (colimit.ι_desc ⟨Bool × ℕ, taggedLabels⟩ (op 1))
      ⟨false, zeroAtOne⟩)

example : readTagged ((Sheaf.pointwiseSumComponentsEquiv summands).symm
      ⟨true, colimit.ι (summands true).obj (op 0) oneAtZero⟩) = (true, 1) :=
  (congrArg readTagged
    (Sheaf.pointwiseSumComponentsEquiv_symm_ι summands (op 0) true oneAtZero)).trans
    (ConcreteCategory.congr_hom (colimit.ι_desc ⟨Bool × ℕ, taggedLabels⟩ (op 0))
      ⟨true, oneAtZero⟩)

private abbrev singletons (_ : Bool) : Sheaf trivialNat (Type 0) :=
  (Sheaf.constantOfConnectedCovers trivialNat).obj (PUnit : Type)

private noncomputable def singletonComponents (i : Bool) :
    IsTerminal ((Sheaf.π₀ trivialNat).obj (singletons i)) := by
  let terminal : IsTerminal (op (0 : ℕ)) := IsTerminal.ofUniqueHom
    (fun X ↦ (homOfLE (Nat.zero_le X.unop)).op) (fun _ _ ↦ Subsingleton.elim _ _)
  let : IsConnected ℕᵒᵖ := isConnected_of_isTerminal ℕᵒᵖ terminal
  exact Types.isTerminalPUnit.ofIso (Types.colimitConstPUnitIsoPUnit.{0} ℕᵒᵖ).symm

-- In the connected-summand case, the specialized equivalence reads the original label.
example (i : Bool) : Sheaf.pointwiseSumComponentIndexEquiv singletons singletonComponents
    (colimit.ι (Sheaf.pointwiseSum singletons).obj (op 1) ⟨i, PUnit.unit⟩) = i :=
  Sheaf.pointwiseSumComponentIndexEquiv_ι singletons singletonComponents (op 1) i PUnit.unit

end CategoryTheory.ComponentsOfPointwiseSheafCoproductsTests
