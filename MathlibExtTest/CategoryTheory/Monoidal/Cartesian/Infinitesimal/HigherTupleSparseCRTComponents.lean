/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
At `4`, the edge between `12` and `20` identifies two vertices, whereas `8` remains
isolated. At `8`, only the isolated vertex survives. The primes `3` and `5` recover
additional CRT coordinates at the first two vertices.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTComponentsTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev J := Fin 3
private def moduli : J → ℕ := ![12, 20, 8]
private abbrev edge (i j : J) := i = 0 ∧ j = 1
private abbrev D (m : ℕ) := higherInfinitesimalsTuple (ZMod m) 3 2
private abbrev point {m : ℕ} (a : Fin 2 → ℕ)
    (words : ∀ w : Fin 4 → Fin 2, m ∣ ∏ j, a (w j)) : PUnit ⟶ D m :=
  lift (ZMod m) 3 2 (fun c ↦ ↾fun _ ↦ (a c : ZMod m)) fun w ↦ by
    apply ConcreteCategory.ext_apply
    rintro ⟨⟩
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr (words w)
    rw [Nat.cast_prod] at h
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_zero] at h ⊢
    exact h

private abbrev castMap {m n : ℕ} (h : n ∣ m) : D m ⟶ D n :=
  map 3 2 (CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod n))) :
    CommRingObjCat.mk (ZMod m) ⟶ CommRingObjCat.mk (ZMod n))

private theorem point_cast {m n : ℕ} (h : n ∣ m) (a : Fin 2 → ℕ)
    (words : ∀ w : Fin 4 → Fin 2, m ∣ ∏ j, a (w j)) :
    point a words ≫ castMap h = point a (fun w ↦ h.trans (words w)) := by
  apply hom_ext (ZMod n) 3 2
  intro c
  rw [Category.assoc, map_coord, ← Category.assoc, lift_coord, lift_coord]
  exact ConcreteCategory.ext_apply fun _ ↦ map_natCast (ZMod.castHom h (ZMod n)) _

private def seeds (i : J) : Fin 2 → ℕ := if i = 2 then ![4, 2] else ![30, 0]
private def inverseSeeds (i : J) : Fin 2 → ℕ := if i = 2 then ![0, 6] else ![90, 0]
private theorem seedWords : ∀ i (w : Fin 4 → Fin 2), moduli i ∣ ∏ j, seeds i (w j) := by decide
private theorem invWords : ∀ i (w : Fin 4 → Fin 2),
    moduli i ∣ ∏ j, inverseSeeds i (w j) := by decide
private theorem hm : ∀ i, moduli i ≠ 0 := by decide

private abbrev supplied : FiniteCRTSparseTupleFamily moduli edge 3 2 PUnit :=
  ⟨fun i ↦ point (seeds i) (seedWords i), by
    rintro i j ⟨rfl, rfl⟩
    change point (seeds 0) (seedWords 0) ≫ castMap (Nat.gcd_dvd_left (moduli 0) (moduli 1)) =
      point (seeds 1) (seedWords 1) ≫ castMap (Nat.gcd_dvd_right (moduli 0) (moduli 1))
    rw [point_cast, point_cast]
    rfl⟩

private abbrev rings (m : ℕ) : CommRingObj (C := Type) (ZMod m) := inferInstance
private theorem casts (a b : ℕ) (h : b ∣ a) :
    IsRingHom (↾(ZMod.castHom h (ZMod b)) : ZMod a ⟶ ZMod b) := inferInstance
private abbrev compare := crtSparseTupleComponentsEquiv moduli edge rings casts 3 2 PUnit hm
private abbrev two : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
private abbrev three : {p : ℕ // p.Prime} := ⟨3, Nat.prime_three⟩
private abbrev classOf (q : ℕ) (i : J) (h : q ∣ moduli i) : CRTSupportComponents moduli edge q :=
  Quot.mk _ ⟨i, h⟩

example : classOf 4 0 (by decide) = classOf 4 1 (by decide) := Quot.sound (by decide)
example : ∀ i : J, 8 ∣ moduli i ↔ i = 2 := by decide

example : classOf 4 0 (by decide) ≠ classOf 4 2 (by decide) := by
  let g : CRTSupportComponents moduli edge 4 → Bool :=
    Quot.lift (fun i : {i : J // 4 ∣ moduli i} ↦ decide (i.val = 2)) (by
      intro i j (e : edge i.val j.val)
      rw [e.1, e.2]
      decide)
  intro h
  exact (by decide : g (classOf 4 0 (by decide)) ≠ g (classOf 4 2 (by decide))) (congrArg g h)

private theorem projected (p : {p : ℕ // p.Prime}) (e : ℕ) (i : J) (h : p.val ^ e ∣ moduli i) :
    (compare supplied).value p e (classOf _ i h) = supplied.val i ≫ castMap h := rfl

private theorem forward_read (p : {p : ℕ // p.Prime}) (e : ℕ)
    (i : J) (h : p.val ^ e ∣ moduli i) (c : Fin 2) :
    ((compare supplied).value p e (classOf _ i h) ≫ coord (ZMod (p.val ^ e)) 3 2 c) PUnit.unit =
      (seeds i c : ZMod (p.val ^ e)) := by
  rw [projected]
  change ((point (seeds i) (seedWords i) ≫ castMap h) ≫ coord _ 3 2 c) PUnit.unit = _
  rw [point_cast, lift_coord]
  rfl

example : (((compare supplied).value two 2 (classOf 4 0 (by decide))) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    (((compare supplied).value two 2 (classOf 4 1 (by decide))) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    (((compare supplied).value two 2 (classOf 4 2 (by decide))) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 0 ∧
    (((compare supplied).value three 1 (classOf 3 0 (by decide))) ≫
      coord (ZMod 3) 3 2 0) PUnit.unit = 0 :=
  ⟨(forward_read two 2 0 (by decide) 0).trans (by decide),
    (forward_read two 2 1 (by decide) 0).trans (by decide),
    (forward_read two 2 2 (by decide) 0).trans (by decide),
    (forward_read three 1 0 (by decide) 0).trans (by decide)⟩

example : ((compare supplied).value two 3 (classOf 8 2 (by decide)) ≫
    coord (ZMod 8) 3 2 0) PUnit.unit = 4 :=
  (forward_read two 3 2 (by decide) 0).trans (by decide)

private def values (q : ℕ) : CRTSupportComponents moduli edge q → (PUnit ⟶ D q) :=
  Quot.lift (fun i : {i : J // q ∣ moduli i} ↦
    point (inverseSeeds i.val) (fun w ↦ i.property.trans (invWords i.val w))) (by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ (h : edge i j)
    rcases h with ⟨rfl, rfl⟩
    rfl)

private def choices : CRTSupportTupleData moduli edge rings casts 3 2 PUnit where
  value p e := values (p.val ^ e)
  reduce p a b h i hi := by
    let le := pow_dvd_pow p.val h
    change point (inverseSeeds i) (fun w ↦ hi.trans (invWords i w)) ≫ castMap le =
      point (inverseSeeds i) (fun w ↦ le.trans (hi.trans (invWords i w)))
    rw [point_cast]

private theorem inverse_read (i : J) (c : Fin 2) :
    ((compare.symm choices).val i ≫ coord (ZMod (moduli i)) 3 2 c) PUnit.unit =
      (inverseSeeds i c : ZMod (moduli i)) := by
  change (vertexTuple rings casts 3 2 PUnit (hm i) (fun p ↦
    choices.value ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
      ((moduli i).factorization p.val) (classOf _ i (Nat.ordProj_dvd _ _))) ≫ _) PUnit.unit = _
  unfold vertexTuple
  rw [lift_coord]
  apply (ZMod.equivPi (moduli i) (hm i)).injective
  change (ZMod.equivPi (moduli i) (hm i)) ((ZMod.equivPi (moduli i) (hm i)).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  funext p
  rw [equivPi_cast (hm i) p, map_natCast (ZMod.castHom (Nat.ordProj_dvd (moduli i) p.val) _)]
  change (point (inverseSeeds i) (fun w ↦ (Nat.ordProj_dvd _ p.val).trans (invWords i w)) ≫
    coord _ 3 2 c) PUnit.unit = _
  rw [lift_coord]
  rfl

example : ((compare.symm choices).val 1 ≫ coord (ZMod 20) 3 2 0) PUnit.unit = 10 ∧
    ((compare.symm choices).val 2 ≫ coord (ZMod 8) 3 2 1) PUnit.unit = 6 := by
  exact ⟨(inverse_read 1 0).trans (by change (90 : ZMod 20) = 10; decide),
    (inverse_read 2 1).trans (by change (6 : ZMod 8) = 6; decide)⟩

private def mismatch (i : J) : Fin 2 → ℕ := if i = 1 then ![0, 0] else seeds i
private theorem badWords : ∀ i (w : Fin 4 → Fin 2), moduli i ∣ ∏ j, mismatch i (w j) := by decide

example : ¬ ∃ x : FiniteCRTSparseTupleFamily moduli edge 3 2 PUnit,
    x.val = fun i ↦ point (mismatch i) (badWords i) := by
  rintro ⟨x, hx⟩
  have he := x.property 0 1 (by decide)
  change x.val 0 ≫ castMap (Nat.gcd_dvd_left (moduli 0) (moduli 1)) =
    x.val 1 ≫ castMap (Nat.gcd_dvd_right (moduli 0) (moduli 1)) at he
  rw [hx, point_cast, point_cast] at he
  have h := congrArg (fun z : PUnit ⟶ D (Nat.gcd (moduli 0) (moduli 1)) ↦
    (z ≫ coord _ 3 2 0) PUnit.unit) he
  rw [lift_coord, lift_coord] at h
  exact (by decide : (30 : ZMod (Nat.gcd (moduli 0) (moduli 1))) ≠ 0) h

private abbrev upperEight : PUnit ⟶ D 8 := point ![2, 0] (by decide)
private abbrev lowerFour : PUnit ⟶ D 4 := point ![0, 0] (by decide)
private theorem four_dvd_eight : 4 ∣ 8 := by decide

private theorem transition_read :
    ((upperEight ≫ castMap four_dvd_eight) ≫ coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    (lowerFour ≫ coord (ZMod 4) 3 2 0) PUnit.unit = 0 := by
  rw [point_cast]
  simp only [lowerFour, lift_coord]
  decide

/-- The isolated vertex cannot carry these two independently admissible choices together. -/
example : ¬ ∃ y : CRTSupportTupleData moduli edge rings casts 3 2 PUnit,
    y.value two 3 (classOf 8 2 (by decide)) = upperEight ∧
    y.value two 2 (classOf 4 2 (by decide)) = lowerFour := by
  rintro ⟨y, hi, lo⟩
  have h : y.value two 3 (classOf 8 2 (by decide)) ≫ castMap four_dvd_eight =
      y.value two 2 (classOf 4 2 (by decide)) := y.reduce two 2 3 (by decide) 2 (by decide)
  have he : upperEight ≫ castMap four_dvd_eight = lowerFour :=
    (congrArg (fun f : PUnit ⟶ D 8 ↦ f ≫ castMap four_dvd_eight) hi.symm).trans (h.trans lo)
  have hc := congrArg (fun f : PUnit ⟶ D 4 ↦ (f ≫ coord (ZMod 4) 3 2 0) PUnit.unit) he
  exact (by decide : (2 : ZMod 4) ≠ 0) (transition_read.1.symm.trans (hc.trans transition_read.2))

private abbrev oneModulus (_ : Unit) : ℕ := 1
private abbrev oneEdges (_ _ : Unit) : Prop := False
private abbrev oneCompare :=
  crtSparseTupleComponentsEquiv oneModulus oneEdges rings casts 3 2 PUnit (fun _ ↦ one_ne_zero)

private theorem zero_words (m : ℕ) :
    ∀ w : Fin 4 → Fin 2, m ∣ ∏ j, ((![0, 0] : Fin 2 → ℕ) (w j)) := by
  have hn : ∀ c : Fin 2, (![0, 0] : Fin 2 → ℕ) c = 0 := by decide
  simp only [hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zero_pow (by decide : 4 ≠ 0)]
  exact fun _ ↦ dvd_zero m

private def oneChoices : CRTSupportTupleData oneModulus oneEdges rings casts 3 2 PUnit where
  value p e _ := point ![0, 0] (zero_words (p.val ^ e))
  reduce p _ b h _ _ :=
    point_cast (pow_dvd_pow p.val h) ![0, 0] (zero_words (p.val ^ b))

private theorem one_inverse_read (c : Fin 2) :
    ((oneCompare.symm oneChoices).val () ≫ coord (ZMod 1) 3 2 c) PUnit.unit = 0 := by
  change (vertexTuple rings casts 3 2 PUnit (m := 1) one_ne_zero
    (fun p ↦ point ![0, 0] (zero_words (p.val ^ (1 : ℕ).factorization p.val))) ≫
      coord (ZMod 1) 3 2 c) PUnit.unit = 0
  unfold vertexTuple
  rw [lift_coord]
  apply (ZMod.equivPi 1 one_ne_zero).injective
  change (ZMod.equivPi 1 one_ne_zero) ((ZMod.equivPi 1 one_ne_zero).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  funext p
  have hp := p.property
  simp at hp

/-- Even though the vertex has no prime factors, it contributes a native tuple at exponent zero. -/
example :
    ((oneCompare (oneCompare.symm oneChoices)).value two 0 (Quot.mk _ ⟨(), dvd_rfl⟩) ≫
      coord (ZMod 1) 3 2 1) PUnit.unit = 0 := by
  change (((oneCompare.symm oneChoices).val () ≫ castMap (dvd_rfl : 1 ∣ 1)) ≫
    coord (ZMod 1) 3 2 1) PUnit.unit = 0
  rw [Category.assoc, map_coord, ← Category.assoc]
  change ZMod.castHom (dvd_rfl : 1 ∣ 1) (ZMod 1)
    (((oneCompare.symm oneChoices).val () ≫ coord (ZMod 1) 3 2 1) PUnit.unit) = 0
  rw [one_inverse_read, map_zero]

end HigherTupleSparseCRTComponentsTests
