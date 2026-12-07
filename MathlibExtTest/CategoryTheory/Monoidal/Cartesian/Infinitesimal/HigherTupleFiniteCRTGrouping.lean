/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteCRTGrouping
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin

/-!
The dependent blocks have sizes two, one, and zero, with moduli `(8,27)`, `(125)`,
and no moduli. The block moduli are `216`, `125`, and `1`. The original pair
`(30,210)` and the independently supplied residues for `(8130,15270)` give separate
forward and reconstruction examples with nonzero quadratic mixed words.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleFiniteCRTGroupingTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev I := Fin 3
private abbrev J (i : I) := Fin ((![2, 1, 0] : I → ℕ) i)
private def m (s : Sigma J) : ℕ :=
  if s.1 = 0 then if s.2.val = 0 then 8 else 27 else 125
private theorem cp : Pairwise fun s t ↦ (m s).Coprime (m t) := by
  show ∀ s t : Sigma J, s ≠ t → (m s).Coprime (m t)
  decide

private abbrev block := finiteCRTBlockModulus m
private abbrev total := ∏ s, m s
private abbrev blockTotal := ∏ i, block i
private abbrev slice (i : I) (j : J i) : ℕ := m ⟨i, j⟩
private abbrev U := 𝟙_ Type
private abbrev D (q : ℕ) := higherInfinitesimalsTuple (ZMod q) 2 2
private abbrev facts (i : I) := fun j : J i ↦ D (slice i j)
private abbrev flatFacts := fun s : Sigma J ↦ D (m s)
private abbrev blocks := fun i : I ↦ D (block i)
private abbrev nested := fun i : I ↦ ∏ᶜ facts i
private abbrev flat := finiteCRTHigherTupleIso m cp 2 2
private abbrev model (q : ℕ) : CommRingObj (C := Type) (ZMod q) := inferInstance
private abbrev grouped := groupedCRTHigherTupleIso model m cp
  (fun _ ↦ inferInstance) (fun _ _ ↦ inferInstance) 2 2
private abbrev outer := finiteCRTHigherTupleIso block (finiteCRTBlockCoprime m cp) 2 2
private abbrev inner (i : I) := finiteCRTHigherTupleIso (slice i) (withinBlock cp i) 2 2
private abbrev flatten := piPiIso J (fun i j ↦ D (slice i j))
private abbrev align := transport model (Fintype.prod_sigma m) 2 2
private abbrev entry (q : ℕ) (j : Fin 2) := coord (ZMod q) 2 2 j

private def point (q : ℕ) (a : Fin 2 → ZMod q)
    (ha : ∀ i j k, a i * a j * a k = 0) : U ⟶ D q :=
  lift (ZMod q) 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.ext_apply (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_read (q : ℕ) (a : Fin 2 → ZMod q)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    entry q j (point q a ha PUnit.unit) = a j :=
  ConcreteCategory.congr_hom (lift_coord (ZMod q) 2 2 _ _ j) PUnit.unit

private def original (j : Fin 2) : ℕ := ![30, 210] j
private def source : U ⟶ D total := point total (fun j ↦ (original j : ZMod total)) (by decide)

private def flatRead (s : Sigma J) (j : Fin 2) : ZMod (m s) :=
  entry (m s) j (Pi.π flatFacts s (flat.hom (source PUnit.unit)))

private def groupedRead (s : Sigma J) (j : Fin 2) : ZMod (m s) :=
  entry (m s) j (Pi.π flatFacts s (grouped.hom (source PUnit.unit)))

private theorem flat_read (s : Sigma J) (j : Fin 2) : flatRead s j = (original j : ZMod (m s)) := by
  have h := finiteCRTHigherTupleIso_hom_coord m cp 2 2 s j (source PUnit.unit)
  change flatRead s j = _ at h
  rw [h, show entry total j (source PUnit.unit) = _ from point_read _ _ _ j, map_natCast]

private theorem grouped_read (i : I) (s : J i) (j : Fin 2) :
    groupedRead ⟨i, s⟩ j = (original j : ZMod (slice i s)) := by
  have hp : grouped.hom ≫ Pi.π flatFacts ⟨i, s⟩ = align.hom ≫ outer.hom ≫
      Pi.π blocks i ≫ (inner i).hom ≫ Pi.π (facts i) s := by
    simp only [grouped, groupedCRTHigherTupleIso, Iso.trans_hom, Category.assoc, piPiIso,
      Pi.lift_comp_π]
    rw [Pi.mapIso_hom_π_assoc]
  let x := source PUnit.unit
  let y := align.hom x
  let z := Pi.π blocks i (outer.hom y)
  change entry (slice i s) j ((grouped.hom ≫ Pi.π flatFacts ⟨i, s⟩) x) = _
  rw [hp]
  change entry (slice i s) j (Pi.π (facts i) s ((inner i).hom z)) = _
  rw [finiteCRTHigherTupleIso_hom_coord]
  have h := finiteCRTHigherTupleIso_hom_coord block (finiteCRTBlockCoprime m cp) 2 2 i j y
  change entry (block i) j z = _ at h
  rw [h]
  dsimp only [y, align, x]
  rw [transport_coord, show entry total j (source PUnit.unit) = _ from point_read _ _ _ j]
  simp only [map_natCast]

private abbrev a₀ : Sigma J := ⟨0, ⟨0, by decide⟩⟩
private abbrev a₁ : Sigma J := ⟨0, ⟨1, by decide⟩⟩
private abbrev a₂ : Sigma J := ⟨1, ⟨0, by decide⟩⟩

/-- The three factors read nonzero, different mixed words on the original point. -/
example : flatRead a₀ 0 * flatRead a₀ 1 = 4 ∧ flatRead a₁ 0 * flatRead a₁ 1 = 9 ∧
    flatRead a₂ 0 * flatRead a₂ 1 = 50 := by
  simp only [flat_read]
  decide

example : groupedRead a₀ 0 * groupedRead a₀ 1 = 4 ∧ groupedRead a₁ 0 * groupedRead a₁ 1 = 9 ∧
    groupedRead a₂ 0 * groupedRead a₂ 1 = 50 := by
  rw [grouped_read a₀.1 a₀.2 0, grouped_read a₀.1 a₀.2 1, grouped_read a₁.1 a₁.2 0,
    grouped_read a₁.1 a₁.2 1, grouped_read a₂.1 a₂.2 0, grouped_read a₂.1 a₂.2 1]
  decide

private def suppliedValue (s : Sigma J) (j : Fin 2) : ZMod (m s) :=
  if s.1 = 0 then (if s.2.val = 0 then (![2, 6] : Fin 2 → ℕ) j else (![3, 15] : Fin 2 → ℕ) j)
  else (![5, 20] : Fin 2 → ℕ) j
private theorem suppliedWords : ∀ s i j k,
    suppliedValue s i * suppliedValue s j * suppliedValue s k = 0 := by decide
private def supplied : U ⟶ ∏ᶜ flatFacts :=
  Pi.lift (fun s ↦ point (m s) (suppliedValue s) (suppliedWords s))

private theorem reconstruct {K : Type} [Fintype K] (q : K → ℕ)
    [∀ i, IsRingHom (↾(ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) _)
      : ZMod (∏ i, q i) ⟶ ZMod (q i))]
    (h : Pairwise fun s t ↦ (q s).Coprime (q t))
    (x : ∏ᶜ fun i ↦ D (q i)) (j : Fin 2) (v : ℕ)
    (residues : ∀ i, entry (q i) j (Pi.π (fun i ↦ D (q i)) i x) = (v : ZMod (q i))) :
    entry (∏ i, q i) j ((finiteCRTHigherTupleIso q h 2 2).inv x) = (v : ZMod (∏ i, q i)) := by
  rw [finiteCRTHigherTupleIso_inv_coord]
  apply (ZMod.prodEquivPi q h).injective
  rw [RingEquiv.apply_symm_apply]
  funext i
  rw [ZMod.prodEquivPi_apply, map_natCast]
  exact residues i

private def blockValue (i : I) (j : Fin 2) : ℕ :=
  if i = 0 then (![138, 150] : Fin 2 → ℕ) j else if i = 1 then (![5, 20] : Fin 2 → ℕ) j else 0

private abbrev blockInput (i : I) := Pi.π nested i (flatten.inv (supplied PUnit.unit))
private abbrev restoredBlock (i : I) := (inner i).inv (blockInput i)

private theorem restored_block (i : I) (j : Fin 2) :
    entry (block i) j (restoredBlock i) = (blockValue i j : ZMod (block i)) := by
  apply reconstruct (slice i) (withinBlock cp i)
  intro s
  have hπ : flatten.inv ≫ Pi.π nested i ≫ Pi.π (facts i) s = Pi.π flatFacts ⟨i, s⟩ := by
    simp only [flatten, piPiIso, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  have hx := ConcreteCategory.congr_hom hπ (supplied PUnit.unit)
  change Pi.π (facts i) s (blockInput i) = Pi.π flatFacts ⟨i, s⟩ (supplied PUnit.unit) at hx
  rw [hx]
  change entry (m ⟨i, s⟩) j (Pi.π flatFacts ⟨i, s⟩ (supplied PUnit.unit)) = _
  rw [supplied, Types.pi_lift_π_apply, point_read]
  exact (by decide : ∀ (a : Sigma J) (j : Fin 2),
    suppliedValue a j = (blockValue a.1 j : ZMod (m a))) ⟨i, s⟩ j

example : block 2 = 1 ∧ entry (block 2) 0 (restoredBlock 2) = 0 := by
  rw [restored_block]
  decide

example : entry (block 0) 0 (restoredBlock 0) = 138 ∧
    entry (block 0) 1 (restoredBlock 0) = 150 ∧ entry (block 1) 1 (restoredBlock 1) = 20 := by
  simp only [restored_block]
  decide

private def reconstructed (j : Fin 2) : ℕ := ![8130, 15270] j
private abbrev outerInput := (Pi.mapIso inner).inv (flatten.inv (supplied PUnit.unit))

private theorem staged_inverse (j : Fin 2) :
    entry total j (grouped.inv (supplied PUnit.unit)) = (reconstructed j : ZMod total) := by
  have h := reconstruct block (finiteCRTBlockCoprime m cp) outerInput j (reconstructed j) (by
    intro i
    have hi := ConcreteCategory.congr_hom (Pi.mapIso_inv_π inner i)
      (flatten.inv (supplied PUnit.unit))
    change Pi.π blocks i outerInput = restoredBlock i at hi
    rw [hi, restored_block]
    exact (by decide : ∀ i j, (blockValue i j : ZMod (block i)) =
      (reconstructed j : ZMod (block i))) i j)
  change entry total j (align.inv (outer.inv outerInput)) = _
  change entry total j ((transport model (Fintype.prod_sigma m).symm 2 2).hom
    (outer.inv outerInput)) = _
  rw [transport_coord, h, map_natCast]

/-- The actual two-stage inverse reconstructs the independently prescribed tuple. -/
example : entry total 0 (grouped.inv (supplied PUnit.unit)) = 8130 ∧
    entry total 1 (grouped.inv (supplied PUnit.unit)) = 15270 :=
  ⟨staged_inverse 0, staged_inverse 1⟩

private theorem flat_inverse (j : Fin 2) :
    entry total j (flat.inv (supplied PUnit.unit)) = (reconstructed j : ZMod total) := by
  apply reconstruct m cp
  intro s
  rw [supplied, Types.pi_lift_π_apply, point_read]
  exact (by decide : ∀ (a : Sigma J) (v : Fin 2),
    suppliedValue a v = (reconstructed v : ZMod (m a))) s j

example : entry total 0 (flat.inv (supplied PUnit.unit)) = 8130 ∧
    entry total 1 (flat.inv (supplied PUnit.unit)) = 15270 := ⟨flat_inverse 0, flat_inverse 1⟩

example : entry total 0 (grouped.inv (supplied PUnit.unit)) *
    entry total 1 (grouped.inv (supplied PUnit.unit)) *
      entry total 0 (grouped.inv (supplied PUnit.unit)) = 0 := by
  have h := prod_coord (ZMod total) 2 2 (supplied ≫ grouped.inv) (![0, 1, 0] : Fin 3 → Fin 2)
  rw [Fin.prod_univ_three] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

example : flat = grouped :=
  finiteCRTHigherTupleIso_eq_grouped model m cp (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ _ ↦ inferInstance) 2 2

end HigherTupleFiniteCRTGroupingTests
