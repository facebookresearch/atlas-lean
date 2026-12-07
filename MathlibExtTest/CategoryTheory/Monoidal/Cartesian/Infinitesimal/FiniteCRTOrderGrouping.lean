/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FiniteCRTOrderGrouping
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FiniteCRTOrderStrata
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! The blocks contain moduli `(8,25)`, `(9)`, and `()`. The two stages reduce modulo
`200`, `9`, and `1` before reading the three original labels. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimals
open scoped MonObj RingObj

namespace FiniteCRTOrderGroupingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Slots (i : Fin 3) := Fin ((![2, 1, 0] : Fin 3 → ℕ) i)
private abbrev Labels := Sigma Slots
private def moduli (s : Labels) : ℕ :=
  if s.1 = 0 then if s.2.val = 0 then 8 else 25 else 9

private abbrev slotEight : Slots 0 := ⟨0, by decide⟩
private abbrev slotTwentyFive : Slots 0 := ⟨1, by decide⟩
private abbrev slotNine : Slots 1 := ⟨0, by decide⟩
private abbrev eight : Labels := ⟨0, slotEight⟩
private abbrev twentyFive : Labels := ⟨0, slotTwentyFive⟩
private abbrev nine : Labels := ⟨1, slotNine⟩

private theorem coprime : Pairwise fun s t ↦ (moduli s).Coprime (moduli t) := by
  show ∀ s t : Labels, s ≠ t → (moduli s).Coprime (moduli t)
  decide

private abbrev D (r : ℕ) := higherInfinitesimals (ZMod r) 2
private abbrev coord (r : ℕ) := higherInfinitesimals.ι (ZMod r) 2
private abbrev B := crtBlockModulus moduli
private abbrev total := ∏ s, moduli s
private abbrev nestedTotal := ∏ i, B i
private abbrev flat : D total ≅ ∏ᶜ fun s ↦ D (moduli s) :=
  finiteCRTOrderIso moduli (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) coprime 2
private abbrev grouped : D total ≅ ∏ᶜ fun s ↦ D (moduli s) :=
  groupedCRTOrderIso (fun _ ↦ inferInstance) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) moduli coprime 2

private theorem powAt {T S : Type} [CommRing S] (f : T ⟶ S) (k : ℕ) (t : T) :
    (f ^ (k + 1)) t = (f t) ^ (k + 1) := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ]
    change (f ^ (k + 1)) t * f t = (f t) ^ (k + 1 + 1)
    exact (congrArg (fun a : S ↦ a * f t) ih).trans (pow_succ (f t) (k + 1)).symm

private def thirty : PUnit ⟶ D total :=
  lift (ZMod total) 2 (↾fun _ ↦ 30) (ConcreteCategory.ext_apply fun t ↦ by
    rw [powAt]
    change (30 : ZMod total) ^ 3 = 0
    decide)

private theorem thirtyCoord : coord total (thirty PUnit.unit) = 30 :=
  ConcreteCategory.congr_hom (lift_ι (ZMod total) 2 _ _) PUnit.unit

private theorem readCRT {L : Type} [Fintype L] (a : L → ℕ)
    (h : Pairwise fun s t ↦ (a s).Coprime (a t))
    (x : D (∏ s, a s)) (i : L) :
    coord (a i) (Pi.π (fun s ↦ D (a s)) i
      ((finiteCRTOrderIso a (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) h 2).hom x)) =
      ZMod.prodEquivPi a h (coord (∏ s, a s) x) i := by
  unfold finiteCRTOrderIso
  rw [Types.pi_lift_π_apply]
  have hread : forward a (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) h 2 i ≫ coord (a i) =
        (↾fun z ↦ ZMod.prodEquivPi a h (coord (∏ s, a s) z) i) := lift_ι (ZMod (a i)) 2 _ _
  exact ConcreteCategory.congr_hom hread x

private theorem flatRead (s : Labels) :
    coord (moduli s) (Pi.π (fun t ↦ D (moduli t)) s (flat.hom (thirty PUnit.unit))) =
      (30 : ZMod (moduli s)) := by
  rw [show _ = _ from readCRT moduli coprime (thirty PUnit.unit) s,
    thirtyCoord, ZMod.prodEquivPi_apply]
  exact map_natCast _ 30

private abbrev move : D total ≅ D nestedTotal := eqToIso (congrArg D (crtBlockModulus_prod moduli))
private abbrev outer : D nestedTotal ≅ ∏ᶜ fun i ↦ D (B i) :=
  finiteCRTOrderIso B (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (crtBlockModulus_pairwise moduli coprime) 2
private abbrev blockPoint (i : Fin 3) :=
  Pi.π (fun j ↦ D (B j)) i (outer.hom (move.hom (thirty PUnit.unit)))

private theorem moveNat {a b : ℕ} (h : a = b) (x : D a) (z : ℕ) (hx : coord a x = (z : ZMod a)) :
    coord b ((eqToIso (congrArg D h)).hom x) = (z : ZMod b) := by
  subst b
  exact hx

private theorem blockRead (i : Fin 3) : coord (B i) (blockPoint i) = (30 : ZMod (B i)) := by
  unfold blockPoint outer
  rw [readCRT, ZMod.prodEquivPi_apply]
  have h : coord nestedTotal (move.hom (thirty PUnit.unit)) = 30 :=
    moveNat (crtBlockModulus_prod moduli) (thirty PUnit.unit) 30 thirtyCoord
  rw [h]
  exact map_natCast _ 30

example : (coord (B 0) (blockPoint 0)).val = 30 ∧ (coord (B 1) (blockPoint 1)).val = 3 ∧
    B 2 = 1 ∧ coord (B 2) (blockPoint 2) = 0 := by
  rw [blockRead, blockRead, blockRead]
  decide

private theorem groupedRead (i : Fin 3) (j : Slots i) :
    coord (moduli ⟨i, j⟩) (Pi.π (fun t ↦ D (moduli t)) ⟨i, j⟩
      (grouped.hom (thirty PUnit.unit))) = (30 : ZMod (moduli ⟨i, j⟩)) := by
  let inner := finiteCRTOrderIso (fun j : Slots i ↦ moduli ⟨i, j⟩)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (withinBlock coprime i) 2
  have hπ : grouped.hom ≫ Pi.π (fun t ↦ D (moduli t)) ⟨i, j⟩ =
      move.hom ≫ outer.hom ≫ Pi.π (fun i ↦ D (B i)) i ≫ inner.hom ≫
        Pi.π (fun j : Slots i ↦ D (moduli ⟨i, j⟩)) j := by
    simp only [grouped, groupedCRTOrderIso, Iso.trans_hom, Category.assoc, Limits.piPiIso,
      Pi.lift_comp_π]
    rw [Limits.Pi.mapIso_hom_π_assoc]
  have h := ConcreteCategory.congr_hom hπ (thirty PUnit.unit)
  change Pi.π (fun t ↦ D (moduli t)) ⟨i, j⟩ (grouped.hom (thirty PUnit.unit)) =
    Pi.π (fun j : Slots i ↦ D (moduli ⟨i, j⟩)) j (inner.hom (blockPoint i)) at h
  rw [h]
  have hi := readCRT (fun j : Slots i ↦ moduli ⟨i, j⟩) (withinBlock coprime i) (blockPoint i) j
  refine hi.trans ?_
  change ZMod.prodEquivPi (fun j : Slots i ↦ moduli ⟨i, j⟩) (withinBlock coprime i)
    (coord (B i) (blockPoint i)) j = _
  rw [blockRead, ZMod.prodEquivPi_apply]
  exact map_natCast _ 30

private abbrev readAt (e : D total ≅ ∏ᶜ fun s ↦ D (moduli s)) (s : Labels) : ℕ :=
  (coord (moduli s) (Pi.π (fun t ↦ D (moduli t)) s (e.hom (thirty PUnit.unit)))).val

-- The final projections retain the original labels in each computation.
example : readAt flat eight = 6 ∧ readAt flat twentyFive = 5 ∧ readAt flat nine = 3 :=
  ⟨(congrArg ZMod.val (flatRead eight)).trans (by decide),
    (congrArg ZMod.val (flatRead twentyFive)).trans (by decide),
    (congrArg ZMod.val (flatRead nine)).trans (by decide)⟩

example : readAt grouped eight = 6 ∧ readAt grouped twentyFive = 5 ∧ readAt grouped nine = 3 :=
  ⟨(congrArg ZMod.val (groupedRead 0 slotEight)).trans (by decide),
    (congrArg ZMod.val (groupedRead 0 slotTwentyFive)).trans (by decide),
    (congrArg ZMod.val (groupedRead 1 slotNine)).trans (by decide)⟩

example : B 0 = 200 ∧ B 1 = 9 ∧ B 2 = 1 := by decide

-- Swapping the last slot of the first block with the next block changes the readback.
example : readAt flat twentyFive ≠ readAt flat nine ∧
    readAt grouped twentyFive ≠ readAt grouped nine := by
  have h₁ : readAt flat twentyFive = 5 :=
    (congrArg ZMod.val (flatRead twentyFive)).trans (by decide)
  have h₂ : readAt flat nine = 3 := (congrArg ZMod.val (flatRead nine)).trans (by decide)
  have h₃ : readAt grouped twentyFive = 5 :=
    (congrArg ZMod.val (groupedRead 0 slotTwentyFive)).trans (by decide)
  have h₄ : readAt grouped nine = 3 :=
    (congrArg ZMod.val (groupedRead 1 slotNine)).trans (by decide)
  rw [h₁, h₂, h₃, h₄]
  decide

example : flat = grouped :=
  finiteCRTOrderIso_eq_grouped (fun _ ↦ inferInstance) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) moduli coprime 2

end FiniteCRTOrderGroupingTest
