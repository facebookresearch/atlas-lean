/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

import MathlibExt.Topology.Sheaves.AlexandrovExactLimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Tactic.NormNum

/-!
# Alexandrov diagram clients

The first client obtains enough injectives from the existing trivial-site machinery
and transports them along the Alexandrov equivalence. The second uses a constant
integer-pair diagram to compute a nonscalar action on actual global sections.
-/

noncomputable section

universe v

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Alexandrov

example (P : Type v) [Preorder P] :
    EnoughInjectives
      (TopCat.Sheaf AddCommGrpCat.{v} (TopCat.of (WithUpperSet P))) := by
  let B := Sheaf (⊥ : GrothendieckTopology Pᵒᵖ) AddCommGrpCat.{v}
  haveI : IsGrothendieckAbelian.{v} B := inferInstance
  haveI : EnoughInjectives B := inferInstance
  let e : B ≌ (P ⥤ AddCommGrpCat.{v}) :=
    (sheafBotEquivalence AddCommGrpCat.{v}).trans (opOpEquivalence P).congrLeft
  haveI : EnoughInjectives (P ⥤ AddCommGrpCat.{v}) :=
    EnoughInjectives.of_equivalence e.inverse
  exact EnoughInjectives.of_equivalence
    (upperSetSheafDiagramEquivalence (P := P) (C := AddCommGrpCat.{v})).functor

namespace Concrete

private def integerPairs : AddCommGrpCat := AddCommGrpCat.of (ℤ × ℤ)

private def diagonal : integerPairs ⟶ integerPairs :=
  AddCommGrpCat.ofHom {
    toFun := fun a => (2 * a.1, 3 * a.2)
    map_zero' := by simp
    map_add' := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      ext <;> simp [mul_add]
  }

private def point : AddCommGrpCat.of ℤ ⟶ integerPairs :=
  AddCommGrpCat.ofHom {
    toFun := fun n => (n, 2 * n)
    map_zero' := by simp
    map_add' := by
      intro a b
      ext <;> simp [mul_add]
  }

variable (X : Type) [TopologicalSpace X] [Preorder X] [Topology.IsUpperSet X]

private def pairDiagram : X ⥤ AddCommGrpCat := (Functor.const X).obj integerPairs

private def diagonalNatTrans : pairDiagram X ⟶ pairDiagram X where
  app _ := diagonal
  naturality := by intro x y f; simp [pairDiagram]

private def pointCone : Cone (pairDiagram X) where
  pt := AddCommGrpCat.of ℤ
  π := {
    app := fun _ => point
    naturality := by intro x y f; simp [pairDiagram]
  }

private def pointLimit : AddCommGrpCat.of ℤ ⟶ limit (pairDiagram X) :=
  limit.lift _ (pointCone X)

private lemma pointLimit_π (x : X) :
    pointLimit X ≫ limit.π (pairDiagram X) x = point :=
  limit.lift_π (pointCone X) x

private lemma point_diagonal_π (x : X) :
    (((pointLimit X ≫ limMap (diagonalNatTrans X)) ≫
      limit.π (pairDiagram X) x) 1) = (2, 6) := by
  rw [Category.assoc, limMap_π, ← Category.assoc, pointLimit_π]
  rfl

private def sections : TopCat.Sheaf AddCommGrpCat (TopCat.of X) ⥤ AddCommGrpCat :=
  TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)

example (x : X) :
    (sections X).map
      ((sheafDiagramEquivalence X AddCommGrpCat).inverse.map (diagonalNatTrans X)) ≠ 𝟙 _ := by
  intro h
  let M := (sheafDiagramEquivalence X AddCommGrpCat).inverse ⋙
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of X) ⋙
      (evaluation ((Opens X)ᵒᵖ) AddCommGrpCat).obj (op ⊤))
  let γ := (diagramGlobalSectionsNatIsoLimit X AddCommGrpCat).app (pairDiagram X)
  have hm : M.map (diagonalNatTrans X) = 𝟙 (M.obj (pairDiagram X)) := h
  have hn := (diagramGlobalSectionsNatIsoLimit X AddCommGrpCat).hom.naturality
    (diagonalNatTrans X)
  have hn' : γ.hom = γ.hom ≫ limMap (diagonalNatTrans X) :=
    (Category.id_comp γ.hom).symm.trans
      ((congrArg (fun k : M.obj (pairDiagram X) ⟶ M.obj (pairDiagram X) ↦ k ≫ γ.hom)
        hm).symm.trans hn)
  have hd : limMap (diagonalNatTrans X) = 𝟙 (limit (pairDiagram X)) := by
    apply (cancel_epi γ.hom).1
    exact hn'.symm.trans (Category.comp_id γ.hom).symm
  have hv := congrArg
    (fun k : limit (pairDiagram X) ⟶ limit (pairDiagram X) =>
      (((pointLimit X ≫ k) ≫ limit.π (pairDiagram X) x) 1)) hd
  simp only [Category.comp_id] at hv
  rw [point_diagonal_π, pointLimit_π] at hv
  have hfirst : (2 : ℤ) = 1 := congrArg Prod.fst hv
  norm_num at hfirst

end Concrete
