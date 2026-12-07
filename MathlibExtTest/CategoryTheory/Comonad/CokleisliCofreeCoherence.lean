/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Comonad.CokleisliCofreeCoherence

/-!
# Coherent cofree transport for two noncommuting environment relabelings

Swapping two Boolean labels and flipping just the first label do not commute. Their inverse
comparisons are read on carriers along each of the two routes in the horizontal square.
-/

open CategoryTheory CategoryTheory.Comonad CategoryTheory.Comonad.StrongCoEMBaseChange

namespace CokleisliCofreeCoherenceTests

private abbrev Bits := Bool × Bool

private def envFunctor : Type ⥤ Type where
  obj X := Bits × X
  map f := ↾fun p ↦ (p.1, f p.2)

private def env : Comonad Type where
  toFunctor := envFunctor
  ε := { app X := ↾fun p ↦ p.2, naturality _ _ f := by ext p; rfl }
  δ := { app X := ↾fun p ↦ (p.1, p), naturality _ _ f := by ext p; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

private def relabelIso (e : Bits ≃ Bits) : env.toFunctor ⋙ (𝟭 Type) ≅ (𝟭 Type) ⋙ env.toFunctor :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ↾fun p ↦ (e p.1, p.2)
        inv := ↾fun p ↦ (e.symm p.1, p.2)
        hom_inv_id := by
          ext p
          exact congrArg (fun b ↦ (b, p.2)) (e.symm_apply_apply p.1)
        inv_hom_id := by
          ext p
          exact congrArg (fun b ↦ (b, p.2)) (e.apply_symm_apply p.1) })
    (by intro X Y f; ext p; rfl)

private def relabel (e : Bits ≃ Bits) : StrongCoEMBaseChange env env (𝟭 Type) where
  toCoEMBaseChange :=
    { comparison := (relabelIso e).hom
      counit_app X := by ext p; rfl
      comultiplication_app X := by ext p; rfl }
  comparison_isIso := inferInstanceAs (IsIso (relabelIso e).hom)

private def flipFirst : Bits ≃ Bits where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv := by rintro ⟨b, c⟩; cases b <;> rfl
  right_inv := by rintro ⟨b, c⟩; cases b <;> rfl

private abbrev flip := relabel flipFirst
private abbrev swap := relabel (Equiv.prodComm Bool Bool)
private abbrev X := Cokleisli.mk env ℕ
private abbrev probe : Bits × ℕ := ((true, false), 3)
private abbrev expected : Bits × ℕ := ((true, true), 3)

private theorem relabel_inv_read (e : Bits ≃ Bits) (p : Bits × ℕ) :
    (relabel e).comparisonIso.inv.app ℕ p = (e.symm p.1, p.2) := by
  obtain ⟨labels, value⟩ := p
  have h := congrArg (fun f : Bits × ℕ ⟶ Bits × ℕ ↦ f (e.symm labels, value))
    ((relabel e).comparisonIso.hom_inv_id_app ℕ)
  change (relabel e).comparisonIso.inv.app ℕ (e (e.symm labels), value) =
    (e.symm labels, value) at h
  simpa only [Equiv.apply_symm_apply] using h

private theorem composite_inv_read :
    (flip.comp swap).comparisonIso.inv.app ℕ probe = expected := by
  have h := congrArg (fun f : Bits × ℕ ⟶ Bits × ℕ ↦ f expected)
    ((flip.comp swap).comparisonIso.hom_inv_id_app ℕ)
  change (flip.comp swap).comparisonIso.inv.app ℕ probe = expected at h
  exact h

/-- The first path in the identity square is computed using the native inverse mate. -/
example : (((StrongCoEMBaseChange.id env).cokleisliToCofreeCoalgebraIso.inv ≫
    Functor.whiskerLeft (cokleisliToCofreeCoalgebra env)
      (CoEMBaseChange.liftIdIso env).hom).app X).f probe = probe := by
  change (StrongCoEMBaseChange.id env).comparisonIso.inv.app ℕ probe = probe
  exact congrArg (fun f : Bits × ℕ ⟶ Bits × ℕ ↦ f probe)
    ((StrongCoEMBaseChange.id env).comparisonIso.hom_inv_id_app ℕ)

/-- The other identity path is the cofree map of the actual co-Kleisli identity. -/
example : ((Functor.whiskerRight (cokleisliFunctorIdIso env).hom
    (cokleisliToCofreeCoalgebra env)).app X).f probe = probe := rfl

/-- The composite inverse followed by the inherited coalgebra compositor. -/
example : (((flip.comp swap).cokleisliToCofreeCoalgebraIso.inv ≫
    Functor.whiskerLeft (cokleisliToCofreeCoalgebra env)
      (flip.toCoEMBaseChange.liftCompIso swap.toCoEMBaseChange).hom).app X).f probe =
      expected := by
  change (flip.comp swap).comparisonIso.inv.app ℕ probe = expected
  exact composite_inv_read

/-- The other horizontal path is computed using the two individual inverse comparisons. -/
example : ((Functor.whiskerRight (flip.cokleisliFunctorCompIso swap).hom
      (cokleisliToCofreeCoalgebra env) ≫
    Functor.whiskerLeft flip.toCokleisliBaseChange.functor swap.cokleisliToCofreeCoalgebraIso.inv ≫
    Functor.whiskerRight flip.cokleisliToCofreeCoalgebraIso.inv swap.lift).app X).f probe =
      expected := by
  change flip.comparisonIso.inv.app ℕ (swap.comparisonIso.inv.app ℕ probe) = expected
  rw [relabel_inv_read, relabel_inv_read]
  rfl

/-- Swapping the order of the individual inverse comparisons changes the value. -/
example : swap.comparisonIso.inv.app ℕ (flip.comparisonIso.inv.app ℕ probe) ≠ expected := by
  change (relabel (Equiv.prodComm Bool Bool)).comparisonIso.inv.app ℕ
    ((relabel flipFirst).comparisonIso.inv.app ℕ probe) ≠ expected
  rw [relabel_inv_read, relabel_inv_read]
  intro h
  exact (by decide : false ≠ true) (congrArg (fun p : Bits × ℕ ↦ p.1.1) h)

private def readSecond : X ⟶ Cokleisli.mk env Bool := ⟨↾fun p ↦ p.1.2⟩

/-- The literal co-Kleisli map along composite strong base change reads the transported bit. -/
example : (((flip.comp swap).toCokleisliBaseChange.functor.map readSecond).of probe) = true := by
  change ((flip.comp swap).comparisonIso.inv.app ℕ probe).1.2 = true
  rw [composite_inv_read]

/-- The iterated transport reads the same bit by the original independent map formulas. -/
example : (((flip.toCokleisliBaseChange.functor ⋙ swap.toCokleisliBaseChange.functor).map
    readSecond).of probe) = true := by
  change (flip.comparisonIso.inv.app ℕ (swap.comparisonIso.inv.app ℕ probe)).1.2 = true
  rw [relabel_inv_read, relabel_inv_read]
  rfl

example := cokleisliToCofreeCoalgebraIso_inv_id env
example := cokleisliToCofreeCoalgebraIso_inv_comp flip swap

/-! The payload flag is moved and flipped by a carrier 2-cell, independently of the
strong comparisons, which flip an environment label. -/

private def flagFirst : Type ⥤ Type where
  obj A := Bool × A
  map f := ↾fun p ↦ (p.1, f p.2)

private def flagLast : Type ⥤ Type where
  obj A := A × Bool
  map f := ↾fun p ↦ (f p.1, p.2)

private def flagFirstIso : env.toFunctor ⋙ flagFirst ≅ flagFirst ⋙ env.toFunctor :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ↾fun p : Bool × (Bits × A) ↦ (flipFirst p.2.1, (p.1, p.2.2))
        inv := ↾fun p : Bits × (Bool × A) ↦ (p.2.1, (flipFirst.symm p.1, p.2.2))
        hom_inv_id := by
          ext p
          obtain ⟨flag, labels, value⟩ := p
          exact congrArg (fun b ↦ (flag, (b, value))) (flipFirst.symm_apply_apply labels)
        inv_hom_id := by
          ext p
          obtain ⟨labels, flag, value⟩ := p
          exact congrArg (fun b ↦ (b, (flag, value))) (flipFirst.apply_symm_apply labels) })
    (by intro A B f; ext p; rfl)

private def flagLastIso : env.toFunctor ⋙ flagLast ≅ flagLast ⋙ env.toFunctor :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ↾fun p : (Bits × A) × Bool ↦ (flipFirst p.1.1, (p.1.2, p.2))
        inv := ↾fun p : Bits × (A × Bool) ↦ ((flipFirst.symm p.1, p.2.1), p.2.2)
        hom_inv_id := by
          ext p
          obtain ⟨⟨labels, value⟩, flag⟩ := p
          exact congrArg (fun b ↦ ((b, value), flag)) (flipFirst.symm_apply_apply labels)
        inv_hom_id := by
          ext p
          obtain ⟨labels, value, flag⟩ := p
          exact congrArg (fun b ↦ (b, (value, flag))) (flipFirst.apply_symm_apply labels) })
    (by intro A B f; ext p; rfl)

private def firstChange : StrongCoEMBaseChange env env flagFirst where
  toCoEMBaseChange :=
    { comparison := flagFirstIso.hom
      counit_app A := by ext p; rfl
      comultiplication_app A := by ext p; rfl }
  comparison_isIso := inferInstanceAs (IsIso flagFirstIso.hom)

private def lastChange : StrongCoEMBaseChange env env flagLast where
  toCoEMBaseChange :=
    { comparison := flagLastIso.hom
      counit_app A := by ext p; rfl
      comultiplication_app A := by ext p; rfl }
  comparison_isIso := inferInstanceAs (IsIso flagLastIso.hom)

private def toggleFlag : flagFirst ⟶ flagLast where
  app A := ↾fun p ↦ (p.2, !p.1)
  naturality _ _ f := by ext p; rfl

private def flagCell : CoEMBaseChange.TwoCell firstChange.toCoEMBaseChange
    lastChange.toCoEMBaseChange where
  carrier := toggleFlag
  compatibility_app A := by ext p; rfl

private abbrev flagProbe : Bits × (Bool × ℕ) := ((true, false), (false, 3))
private abbrev toggleValue : Bits × (ℕ × Bool) := ((true, false), (3, true))
private abbrev inverseValue : Bool × (Bits × ℕ) := (false, ((false, false), 3))
private abbrev flagResult : (Bits × ℕ) × Bool := (((false, false), 3), true)

private noncomputable abbrev transportedCell :=
  Functor.whiskerRight (toCokleisliTwoCell flagCell).natTrans (cokleisliToCofreeCoalgebra env)
private abbrev liftedCell := (cokleisliToCofreeCoalgebra env).whiskerLeft flagCell.lift

private theorem transported_cell_read : (transportedCell.app X).f flagProbe = toggleValue := rfl

private theorem original_first_inverse_read :
    (firstChange.cokleisliToCofreeCoalgebraIso.inv.app X).f flagProbe = inverseValue := by
  have h := congrArg (fun f : Bool × (Bits × ℕ) ⟶ Bool × (Bits × ℕ) ↦ f inverseValue)
    (firstChange.comparisonIso.hom_inv_id_app ℕ)
  exact h

private theorem original_last_inverse_read :
    (lastChange.cokleisliToCofreeCoalgebraIso.inv.app X).f toggleValue = flagResult := by
  have h := congrArg (fun f : (Bits × ℕ) × Bool ⟶ (Bits × ℕ) × Bool ↦ f flagResult)
    (lastChange.comparisonIso.hom_inv_id_app ℕ)
  exact h

private theorem lifted_cell_read : (liftedCell.app X).f inverseValue = flagResult := rfl

/-- The cofree map of the transported 2-cell moves and flips the flag, but leaves the
first environment label unchanged. The following inverse comparison flips that label. -/
example : ((transportedCell ≫ lastChange.cokleisliToCofreeCoalgebraIso.inv).app X).f
    flagProbe = flagResult := by
  let f : Bits × (ℕ × Bool) → (Bits × ℕ) × Bool :=
    fun p ↦ (lastChange.cokleisliToCofreeCoalgebraIso.inv.app X).f p
  change f ((transportedCell.app X).f flagProbe) = flagResult
  exact (congrArg f transported_cell_read).trans original_last_inverse_read

/-- The other path first flips the environment label by the original inverse and then
moves and flips the flag by the lifted carrier 2-cell. -/
example : ((firstChange.cokleisliToCofreeCoalgebraIso.inv ≫ liftedCell).app X).f
    flagProbe = flagResult := by
  let f : Bool × (Bits × ℕ) → (Bits × ℕ) × Bool := fun p ↦ (liftedCell.app X).f p
  change f ((firstChange.cokleisliToCofreeCoalgebraIso.inv.app X).f flagProbe) = flagResult
  exact (congrArg f original_first_inverse_read).trans lifted_cell_read

/-- Omitting the inverse comparison gives a different environment label. -/
example : ((transportedCell.app X).f flagProbe).1.1 ≠ flagResult.1.1.1 := by
  have h := congrArg (fun p : Bits × (ℕ × Bool) ↦ p.1.1) transported_cell_read
  exact fun eq ↦ (by decide : true ≠ false) (h.symm.trans eq)

/-- Omitting the carrier 2-cell leaves the original flag, not the resulting flag. -/
example : ((firstChange.cokleisliToCofreeCoalgebraIso.inv.app X).f flagProbe).1 ≠
    flagResult.2 := by
  have h := congrArg (fun p : Bool × (Bits × ℕ) ↦ p.1) original_first_inverse_read
  exact fun eq ↦ (by decide : false ≠ true) (h.symm.trans eq)

/-- The abstract inverse naturality law is applied to the same compatible 2-cell. -/
example : transportedCell ≫ lastChange.cokleisliToCofreeCoalgebraIso.inv =
    firstChange.cokleisliToCofreeCoalgebraIso.inv ≫ liftedCell :=
  cokleisliToCofreeCoalgebraIso_inv_naturality flagCell

end CokleisliCofreeCoherenceTests
