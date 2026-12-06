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
  ⟨{ app := fun X ↦ TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦ decide (x.val = 0))
     naturality := by intro X Y f; ext x; rfl }⟩

-- Natural transport by an actual family of morphisms changes the value but keeps the tag.
example : Sheaf.pointwiseSumComponentsEquiv targets
      ((Sheaf.π₀ trivialNat).map (Sheaf.pointwiseSumMap flags)
        (colimit.ι (Sheaf.pointwiseSum summands).obj (op 1) ⟨false, zeroAtOne⟩)) =
    ⟨false, colimit.ι (targets false).obj (op 1) true⟩ := by
  rw [Sheaf.pointwiseSumComponentsEquiv_natural, Sheaf.pointwiseSumComponentsEquiv_ι]
  exact congrArg (Sigma.mk false)
    (ConcreteCategory.congr_hom (colimit.ι_map (flags false).hom (op 1)) zeroAtOne)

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
