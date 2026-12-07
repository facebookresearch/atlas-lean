/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRT
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.BigOperators.Fin

/-!
The star on moduli 8, 24, 40 and 9 omits the edge from 8 to 40. Its center
retains every prime power shared by distinct factors. Deleting the edge from
24 to 40 and routing it through 9 still permits a mismatch modulo 8.
-/


noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev J := Fin 4
private def moduli : J → ℕ := ![8, 24, 40, 9]
private abbrev L := ZMod (Finset.univ.lcm moduli)
private theorem nonzero : ∀ i, moduli i ≠ 0 := by decide
private abbrev residue (i : J) : L →+* ZMod (moduli i) :=
  ZMod.castHom (Finset.dvd_lcm (Finset.mem_univ i)) _
private abbrev gcdLeft (i j : J) :=
  ZMod.castHom (Nat.gcd_dvd_left (moduli i) (moduli j)) (ZMod (Nat.gcd (moduli i) (moduli j)))
private abbrev gcdRight (i j : J) :=
  ZMod.castHom (Nat.gcd_dvd_right (moduli i) (moduli j)) (ZMod (Nat.gcd (moduli i) (moduli j)))

private def point {S : Type} [CommRing S] (a : Fin 2 → S) (h : ∀ i j l, a i * a j * a l = 0) :
    T ⟶ D S := lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.ext_apply fun _ ↦ h (w 0) (w 1) (w 2))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (h : ∀ i j l, a i * a j * a l = 0) (c : Fin 2) :
    (point a h ≫ coord S 2 2 c) PUnit.unit = a c :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ c) PUnit.unit

private abbrev star (i j : J) : Prop := i = 1 ∧ j ≠ 1
private abbrev broken (i j : J) : Prop :=
  (star i j ∧ j ≠ 2) ∨ (i = 3 ∧ j = 2)

private theorem gcd_dvd_center : ∀ i j : J, i ≠ j →
    Nat.gcd (moduli i) (moduli j) ∣ moduli 1 := by decide

private theorem connected : CRTPrimePowerConnected moduli star := by
  intro p e _ _ i j hi hj
  by_cases eij : i = j
  · subst j
    exact .refl
  have hc : p ^ e ∣ moduli 1 := (Nat.dvd_gcd hi hj).trans (gcd_dvd_center i j eij)
  by_cases h₀ : i = 1
  · exact .single ⟨Or.inl ⟨h₀, fun hj' ↦ eij (h₀.trans hj'.symm)⟩, hi, hj⟩
  by_cases h₁ : j = 1
  · exact .single ⟨Or.inr ⟨h₁, h₀⟩, hi, hj⟩
  have path : Relation.ReflTransGen
      (fun a b ↦ (star a b ∨ star b a) ∧ p ^ e ∣ moduli a ∧ p ^ e ∣ moduli b) i 1 :=
    .single ⟨Or.inr ⟨rfl, h₀⟩, hi, hc⟩
  exact path.tail ⟨Or.inl ⟨rfl, h₁⟩, hc, hj⟩

private abbrev e := finiteNoncoprimeCRTSparseTupleEquiv (T := T) moduli star 2 2 nonzero connected
private abbrev dense := finiteNoncoprimeCRTTupleEquiv (T := T) moduli 2 2 nonzero
private def inputs : ∀ i : J, Fin 2 → ZMod (moduli i) :=
  Fin.cases ![6, 6] (Fin.cases ![6, 6] (Fin.cases ![30, 30] (fun _ ↦ ![6, 3])))
private theorem inputWords (i : J) : ∀ a b c, inputs i a * inputs i b * inputs i c = 0 := by
  have h : ∀ i a b c, inputs i a * inputs i b * inputs i c = 0 := by decide
  exact h i

local notation "g₁[" i "," j "]" =>
  (CommRingObjCat.Hom.mk (↾(gcdLeft i j)) :
    CommRingObjCat.mk (ZMod (moduli i)) ⟶ CommRingObjCat.mk (ZMod (Nat.gcd (moduli i) (moduli j))))
local notation "g₂[" i "," j "]" =>
  (CommRingObjCat.Hom.mk (↾(gcdRight i j)) :
    CommRingObjCat.mk (ZMod (moduli j)) ⟶ CommRingObjCat.mk (ZMod (Nat.gcd (moduli i) (moduli j))))

private theorem agree_iff (a : ∀ i : J, Fin 2 → ZMod (moduli i))
    (words : ∀ i j k l, a i j * a i k * a i l = 0) (i j : J) :
    point (a i) (words i) ≫ map 2 2 g₁[i,j] = point (a j) (words j) ≫ map 2 2 g₂[i,j] ↔
      ∀ c, gcdLeft i j (a i c) = gcdRight i j (a j c) := by
  constructor
  · intro h c
    have eq := congrArg (fun z : T ⟶ D (ZMod (Nat.gcd (moduli i) (moduli j))) ↦
      z ≫ coord (ZMod (Nat.gcd (moduli i) (moduli j))) 2 2 c) h
    rw [Category.assoc, Category.assoc, map_coord, map_coord,
      ← Category.assoc, ← Category.assoc] at eq
    have h' := ConcreteCategory.congr_hom eq PUnit.unit
    change gcdLeft i j ((point (a i) (words i) ≫ coord (ZMod (moduli i)) 2 2 c) PUnit.unit) =
      gcdRight i j ((point (a j) (words j) ≫ coord (ZMod (moduli j)) 2 2 c) PUnit.unit) at h'
    rw [point_read, point_read] at h'
    exact h'
  · intro h
    apply hom_ext (ZMod (Nat.gcd (moduli i) (moduli j))) 2 2
    intro c
    apply ConcreteCategory.ext_apply
    intro t
    cases t
    rw [Category.assoc, Category.assoc, map_coord, map_coord, ← Category.assoc, ← Category.assoc]
    change gcdLeft i j ((point (a i) (words i) ≫ coord (ZMod (moduli i)) 2 2 c) PUnit.unit) =
      gcdRight i j ((point (a j) (words j) ≫ coord (ZMod (moduli j)) 2 2 c) PUnit.unit)
    rw [point_read, point_read]
    exact h c

private theorem agreesOnStar : ∀ i j c, star i j → gcdLeft i j (inputs i c) =
    gcdRight i j (inputs j c) := by decide
private def supplied : FiniteCRTSparseTupleFamily moduli star 2 2 T :=
  ⟨fun i ↦ point (inputs i) (inputWords i), fun i j edge ↦
    (agree_iff inputs inputWords i j).mpr (fun c ↦ agreesOnStar i j c edge)⟩

/-- The omitted edge really has gcd eight, and both of its native maps agree. -/
example : ¬star 0 2 ∧ Nat.gcd (moduli 0) (moduli 2) = 8 ∧
    supplied.val 0 ≫ map 2 2 g₁[0,2] = supplied.val 2 ≫ map 2 2 g₂[0,2] :=
  ⟨by decide, by decide, (agree_iff inputs inputWords 0 2).mpr (by decide)⟩

private def answer : Fin 2 → L := ![150, 30]
private theorem answerReads : ∀ i c, residue i (answer c) = inputs i c := by decide
private def src : Fin 2 → L := ![30, 90]
private theorem srcWords : ∀ i j l, src i * src j * src l = 0 := by decide
private abbrev source := point src srcWords

private theorem forward_read (i : J) (c : Fin 2) :
    ((e source).val i ≫ coord (ZMod (moduli i)) 2 2 c) PUnit.unit = residue i (src c) := by
  let f : CommRingObjCat.mk L ⟶ CommRingObjCat.mk (ZMod (moduli i)) :=
    CommRingObjCat.Hom.mk (↾(residue i))
  change ((source ≫ map 2 2 f) ≫ coord (ZMod (moduli i)) 2 2 c) PUnit.unit = _
  rw [Category.assoc, map_coord, ← Category.assoc]
  change residue i ((source ≫ coord L 2 2 c) PUnit.unit) = _
  rw [point_read]

example : ((e source).val 0 ≫ coord (ZMod (moduli 0)) 2 2 0) PUnit.unit = 6 ∧
    ((e source).val 2 ≫ coord (ZMod (moduli 2)) 2 2 1) PUnit.unit = 10 := by
  rw [forward_read 0 0, forward_read 2 1]
  decide

private def completed : FiniteCRTTupleFamily moduli 2 2 T :=
  ⟨supplied.val, (finiteCRTTuple_pairwise_iff_edges moduli star 2 2 nonzero connected
    supplied.val).mpr supplied.property⟩

private theorem inverse_read (c : Fin 2) :
    (e.symm supplied ≫ coord L 2 2 c) PUnit.unit = answer c := by
  change (dense.symm completed ≫ coord L 2 2 c) PUnit.unit = _
  unfold dense finiteNoncoprimeCRTTupleEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord]
  apply finite_residue_ext moduli nonzero
  intro i
  let x (j : J) : ZMod (moduli j) := (completed.val j ≫ coord (ZMod (moduli j)) 2 2 c) PUnit.unit
  have h : ∃ z : L, ∀ j, residue j z = x j := by
    refine ⟨answer c, fun j ↦ (answerReads j c).trans ?_⟩
    exact (point_read (inputs j) (inputWords j) c).symm
  change residue i h.choose = residue i (answer c)
  exact (h.choose_spec i).trans
    ((point_read (inputs i) (inputWords i) c).trans (answerReads i c).symm)

example : (e.symm supplied ≫ coord L 2 2 0) PUnit.unit = 150 ∧
    (e.symm supplied ≫ coord L 2 2 1) PUnit.unit = 30 := by
  rw [inverse_read 0, inverse_read 1]
  decide

private def altered : ∀ i : J, Fin 2 → ZMod (moduli i) :=
  Fin.cases ![6, 6] (Fin.cases ![6, 6] (Fin.cases ![10, 30] (fun _ ↦ ![6, 3])))
private theorem alteredWords (i : J) : ∀ a b c, altered i a * altered i b * altered i c = 0 := by
  have h : ∀ i a b c, altered i a * altered i b * altered i c = 0 := by decide
  exact h i
private theorem agreesOnBroken : ∀ i j c, broken i j → gcdLeft i j (altered i c) =
    gcdRight i j (altered j c) := by decide
private def incompatible : FiniteCRTSparseTupleFamily moduli broken 2 2 T :=
  ⟨fun i ↦ point (altered i) (alteredWords i), fun i j edge ↦
    (agree_iff altered alteredWords i j).mpr (fun c ↦ agreesOnBroken i j c edge)⟩

/-- Rerouting through modulus nine permits different residues modulo eight. -/
example : incompatible.val 0 ≫ map 2 2 g₁[0,2] ≠ incompatible.val 2 ≫ map 2 2 g₂[0,2] := by
  intro h
  have hc := (agree_iff altered alteredWords 0 2).mp h 0
  exact (by decide : gcdLeft 0 2 (altered 0 0) ≠ gcdRight 0 2 (altered 2 0)) hc

/-- The unrestricted path from modulus eight to forty runs through twenty-four and nine.
The replacement edge from nine to forty has gcd one. -/
example : Nat.gcd (moduli 3) (moduli 2) = 1 ∧
    Relation.ReflTransGen (fun i j ↦ broken i j ∨ broken j i) (0 : J) 2 := by
  refine ⟨by decide, ?_⟩
  let step (i j : J) : Prop := broken i j ∨ broken j i
  have first : Relation.ReflTransGen step 0 1 :=
    .single (Or.inr (by decide : broken 1 0))
  have second : Relation.ReflTransGen step 0 3 :=
    first.tail (Or.inl (by decide : broken 1 3))
  exact second.tail (Or.inl (by decide : broken 3 2))

private abbrev supportEdge (i j : J) : Prop :=
  (broken i j ∨ broken j i) ∧ 2 ^ 3 ∣ moduli i ∧ 2 ^ 3 ∣ moduli j

/-- No path from modulus eight to forty stays inside the support of eight. -/
private theorem noSupportPath : ¬Relation.ReflTransGen supportEdge 0 2 := by
  intro path
  have noIncoming : ∀ i : J, ¬supportEdge i 2 := by decide
  have avoid (j : J) (p : Relation.ReflTransGen supportEdge 0 j) : j ≠ 2 := by
    cases p with
    | refl => decide
    | tail _ last =>
      intro eq
      exact noIncoming _ (eq ▸ last)
  exact avoid 2 path rfl

example : ¬CRTPrimePowerConnected moduli broken := by
  intro h
  exact noSupportPath (h 2 3 Nat.prime_two (by decide) 0 2 (by decide) (by decide))

example : ((e source).val 0 ≫ coord (ZMod (moduli 0)) 2 2 0) PUnit.unit *
      ((e source).val 0 ≫ coord (ZMod (moduli 0)) 2 2 1) PUnit.unit = 4 ∧
    ((e source).val 2 ≫ coord (ZMod (moduli 2)) 2 2 0) PUnit.unit *
      ((e source).val 2 ≫ coord (ZMod (moduli 2)) 2 2 1) PUnit.unit = 20 := by
  rw [forward_read 0 0, forward_read 0 1, forward_read 2 0, forward_read 2 1]
  decide

example : (e.symm supplied ≫ coord L 2 2 0) PUnit.unit *
    (e.symm supplied ≫ coord L 2 2 1) PUnit.unit = 180 := by
  rw [inverse_read 0, inverse_read 1]
  decide

end HigherTupleSparseCRTTests
