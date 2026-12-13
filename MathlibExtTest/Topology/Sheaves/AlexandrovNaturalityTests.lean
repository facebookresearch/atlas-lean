/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

import MathlibExt.Topology.Sheaves.AlexandrovNaturality
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Tactic.NormNum

/-!
# Monotone-map Alexandrov clients

The map from a one-point space to the lower point of the two-point upper Alexandrov
space is continuous and is not open. Its direct image has a zero upper value despite
the nonzero source coefficients. Inverse image transports a genuine integer-pair
diagonal map through the canonical principal-value comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace Alexandrov.MonotoneClients

private abbrev P := WithUpperSet (Fin 1)
private abbrev Q := WithUpperSet Bool

private def p : P := WithUpperSet.toUpperSet (0 : Fin 1)
private def qFalse : Q := WithUpperSet.toUpperSet false
private def qTrue : Q := WithUpperSet.toUpperSet true

private def inclusion : P →o Q where
  toFun _ := qFalse
  monotone' := by intro x y h; exact le_refl _

private def integerPairs : AddCommGrpCat := AddCommGrpCat.of (ℤ × ℤ)
private def sourceDiagram : P ⥤ AddCommGrpCat := (Functor.const P).obj integerPairs
private def targetDiagram : Q ⥤ AddCommGrpCat := (Functor.const Q).obj integerPairs

private def sourceSheaf : TopCat.Sheaf AddCommGrpCat (TopCat.of P) :=
  (sheafDiagramEquivalence P AddCommGrpCat).inverse.obj sourceDiagram

private def targetSheaf : TopCat.Sheaf AddCommGrpCat (TopCat.of Q) :=
  (sheafDiagramEquivalence Q AddCommGrpCat).inverse.obj targetDiagram

private lemma inclusion_not_open : ¬ IsOpenMap (continuousMap inclusion) := by
  intro hf
  have hOpen := hf (Set.univ : Set P) isOpen_univ
  have hUpper := Topology.IsUpperSet.isOpen_iff_isUpperSet.1 hOpen
  have hFalse : qFalse ∈ (continuousMap inclusion) '' (Set.univ : Set P) :=
    ⟨p, Set.mem_univ p, rfl⟩
  have hTrue := hUpper (by decide : qFalse ≤ qTrue) hFalse
  obtain ⟨x, hx, h⟩ := hTrue
  exact (by decide : qFalse ≠ qTrue) h

private lemma preimage_true_eq_bot :
    (Opens.map (continuousMap inclusion)).obj (principalOpen qTrue) = ⊥ := by
  ext x
  change ((true : Bool) ≤ false) ↔ False
  decide

private lemma integerPairs_not_isZero : ¬ IsZero integerPairs := by
  intro h
  have hi := h.eq_of_src (𝟙 integerPairs) 0
  have hv := congrArg (fun k : integerPairs ⟶ integerPairs => k (1, 0)) hi
  have hfirst : (1 : ℤ) = 0 := congrArg Prod.fst hv
  norm_num at hfirst

example : ¬ IsOpenMap (continuousMap inclusion) ∧
    IsZero ((inclusion.toFunctor.ran.obj sourceDiagram).obj qTrue) ∧
    ¬ IsZero integerPairs := by
  refine ⟨inclusion_not_open, ?_, integerPairs_not_isZero⟩
  have hPush : IsZero
      (((TopCat.Sheaf.pushforward AddCommGrpCat (continuousMap inclusion)).obj sourceSheaf).obj.obj
        (op (principalOpen qTrue))) := by
    change IsZero (sourceSheaf.obj.obj
      (op ((Opens.map (continuousMap inclusion)).obj (principalOpen qTrue))))
    rw [preimage_true_eq_bot]
    apply (IsZero.iff_id_eq_zero _).2
    exact (TopCat.Sheaf.isTerminalOfEmpty sourceSheaf).hom_ext _ _
  have hRan := hPush.of_iso ((directImageIsoRightKan inclusion sourceSheaf).app qTrue).symm
  let e := (inclusion.toFunctor.ran.mapIso
    ((sheafDiagramEquivalence P AddCommGrpCat).counitIso.app sourceDiagram)).app qTrue
  exact hRan.of_iso e.symm

private def diagonal : integerPairs ⟶ integerPairs :=
  AddCommGrpCat.ofHom {
    toFun := fun a => (2 * a.1, 3 * a.2)
    map_zero' := by simp
    map_add' := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      ext <;> simp [mul_add]
  }

private def diagonalNatTrans : targetDiagram ⟶ targetDiagram where
  app _ := diagonal
  naturality := by intro x y h; simp [targetDiagram]

private def sourceEndomorphism : targetSheaf ⟶ targetSheaf :=
  (sheafDiagramEquivalence Q AddCommGrpCat).inverse.map diagonalNatTrans

private def inverseImage :
    TopCat.Sheaf AddCommGrpCat (TopCat.of Q) ⥤ TopCat.Sheaf AddCommGrpCat (TopCat.of P) :=
  (Opens.map (continuousMap inclusion)).sheafPullback AddCommGrpCat
    (Opens.grothendieckTopology Q) (Opens.grothendieckTopology P)

private def pulledPairIso :
    (inverseImage.obj targetSheaf).obj.obj (op (principalOpen p)) ≅ integerPairs :=
  (((pullbackDiagramNatIsoPrecomp AddCommGrpCat inclusion).app targetSheaf).app p) ≪≫
    (((sheafDiagramEquivalence Q AddCommGrpCat).counitIso.app targetDiagram).app qFalse)

private def pulledDiagonal :
    (inverseImage.obj targetSheaf).obj.obj (op (principalOpen p)) ⟶
      (inverseImage.obj targetSheaf).obj.obj (op (principalOpen p)) :=
  (inverseImage.map sourceEndomorphism).hom.app (op (principalOpen p))

example : (((pulledPairIso.inv ≫ pulledDiagonal) ≫ pulledPairIso.hom) (1, 2)) = (2, 6) := by
  let b := ((pullbackDiagramNatIsoPrecomp AddCommGrpCat inclusion).app targetSheaf).app p
  let e := ((sheafDiagramEquivalence Q AddCommGrpCat).counitIso.app targetDiagram).app qFalse
  have hb : pulledDiagonal ≫ b.hom = b.hom ≫
      ((sheafDiagramEquivalence Q AddCommGrpCat).functor.map sourceEndomorphism).app qFalse :=
    congr_app ((pullbackDiagramNatIsoPrecomp AddCommGrpCat inclusion).hom.naturality
      sourceEndomorphism) p
  have he :
      ((sheafDiagramEquivalence Q AddCommGrpCat).functor.map sourceEndomorphism).app qFalse ≫
        e.hom = e.hom ≫ diagonal :=
    congr_app ((sheafDiagramEquivalence Q AddCommGrpCat).counitIso.hom.naturality
      diagonalNatTrans) qFalse
  have h : pulledDiagonal ≫ pulledPairIso.hom = pulledPairIso.hom ≫ diagonal := by
    change pulledDiagonal ≫ (b.hom ≫ e.hom) = (b.hom ≫ e.hom) ≫ diagonal
    rw [← Category.assoc, hb, Category.assoc, he, Category.assoc]
  have hc : (pulledPairIso.inv ≫ pulledDiagonal) ≫ pulledPairIso.hom = diagonal := by
    rw [Category.assoc, h, ← Category.assoc, pulledPairIso.inv_hom_id, Category.id_comp]
  rw [hc]
  rfl

end Alexandrov.MonotoneClients
