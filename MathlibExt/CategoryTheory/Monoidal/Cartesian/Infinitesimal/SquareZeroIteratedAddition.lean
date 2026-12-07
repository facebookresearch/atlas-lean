/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAdditionDomain

/-!
# The two domains of iterated addition on a square-zero disk

Being able to add the first two coordinates and then the third is generally different from
being able to add the last two and then the first. The common domain kills each doubled
mixed product. On that domain the two sums agree by associativity in the carrier ring.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit lift_fst_assoc lift_snd_assoc)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)]

local notation "D" => firstOrderInfinitesimals R
local notation "P" => additionDomain R
local notation "d[" x "," y "]" => (x * y + x * y)

/-- The pair underlying a point of the native disk addition domain. -/
abbrev additionDomainPair : P ⟶ D ⊗ D :=
  pullback.fst (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)

variable {T : C}

local notation "c[" r "," x "]" => (x ≫ ι r)

/-- At a stage, a binary sum is defined when the given pair lifts to the native addition
pullback. The lift retains both input coordinates. -/
def AdditionDomainLift (x y : T ⟶ D) :=
  {p : T ⟶ P // p ≫ additionDomainPair R = CartesianMonoidalCategory.lift x y}

/-- A binary pair belongs to the native addition domain exactly when its doubled mixed
product is zero. -/
theorem nonempty_additionDomainLift_iff (x y : T ⟶ D) :
    Nonempty (AdditionDomainLift R x y) ↔ d[c[R,x],c[R,y]] = 0 := by
  have hp : CartesianMonoidalCategory.lift x y ≫ doubledProductCoord R = d[c[R,x],c[R,y]] := by
    simp only [doubledProductCoord, AddMonObj.comp_add, multiply_ι, MonObj.comp_mul,
      lift_fst_assoc, lift_snd_assoc]
  constructor
  · rintro ⟨p, h⟩
    rw [← hp, ← h, assoc, pullback.condition, AddMonObj.comp_zero, AddMonObj.comp_zero]
  · intro h
    have hh : CartesianMonoidalCategory.lift x y ≫ doubledProductCoord R = toUnit T ≫ 0 := by
      rw [hp, h, AddMonObj.comp_zero]
    exact ⟨⟨pullback.lift (CartesianMonoidalCategory.lift x y) (toUnit T) hh,
      pullback.lift_fst _ _ _⟩⟩

/-- A pair lift followed by the native addition arrow has as coordinate the carrier sum. -/
theorem additionDomainLift_coord {x y : T ⟶ D} (p : AdditionDomainLift R x y) :
    p.val ≫ additionDomainAdd R ≫ ι R = c[R,x] + c[R,y] := by
  rw [additionDomainAdd_ι, ← assoc, p.property]
  simp only [carrierSum, AddMonObj.comp_add, lift_fst_assoc, lift_snd_assoc]

/-- A point in the left nested domain consists of a lift of `(x,y)` to the native
addition pullback and a lift of its sum paired with `z` to the same pullback. -/
def LeftAdditionLift (x y z : T ⟶ D) :=
  Σ p : AdditionDomainLift R x y, AdditionDomainLift R (p.val ≫ additionDomainAdd R) z

/-- A point in the right nested domain consists of a lift of `(y,z)` to the native
addition pullback and a lift of `x` paired with its sum to the same pullback. -/
def RightAdditionLift (x y z : T ⟶ D) :=
  Σ p : AdditionDomainLift R y z, AdditionDomainLift R x (p.val ≫ additionDomainAdd R)

/-- The left nested domain is given by the two left-associated doubled-product equations. -/
theorem nonempty_leftAdditionLift_iff (x y z : T ⟶ D) :
    Nonempty (LeftAdditionLift R x y z) ↔
      d[c[R,x],c[R,y]] = 0 ∧ d[c[R,x],c[R,z]] + d[c[R,y],c[R,z]] = 0 := by
  have h (p : AdditionDomainLift R x y) :
      d[c[R,p.val ≫ additionDomainAdd R],c[R,z]] = d[c[R,x],c[R,z]] + d[c[R,y],c[R,z]] := by
    rw [assoc, additionDomainLift_coord, add_mul]
    ac_rfl
  constructor
  · rintro ⟨p, q⟩
    exact ⟨(nonempty_additionDomainLift_iff R x y).1 ⟨p⟩,
      (h p).symm.trans ((nonempty_additionDomainLift_iff R _ _).1 ⟨q⟩)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨p⟩ := (nonempty_additionDomainLift_iff R x y).2 h₁
    obtain ⟨q⟩ := (nonempty_additionDomainLift_iff R _ _).2 ((h p).trans h₂)
    exact ⟨⟨p, q⟩⟩

/-- The right nested domain is given by the two right-associated doubled-product equations. -/
theorem nonempty_rightAdditionLift_iff (x y z : T ⟶ D) :
    Nonempty (RightAdditionLift R x y z) ↔
      d[c[R,y],c[R,z]] = 0 ∧ d[c[R,x],c[R,y]] + d[c[R,x],c[R,z]] = 0 := by
  have h (p : AdditionDomainLift R y z) :
      d[c[R,x],c[R,p.val ≫ additionDomainAdd R]] = d[c[R,x],c[R,y]] + d[c[R,x],c[R,z]] := by
    rw [assoc, additionDomainLift_coord, mul_add]
    ac_rfl
  constructor
  · rintro ⟨p, q⟩
    exact ⟨(nonempty_additionDomainLift_iff R y z).1 ⟨p⟩,
      (h p).symm.trans ((nonempty_additionDomainLift_iff R _ _).1 ⟨q⟩)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨p⟩ := (nonempty_additionDomainLift_iff R y z).2 h₁
    obtain ⟨q⟩ := (nonempty_additionDomainLift_iff R _ _).2 ((h p).trans h₂)
    exact ⟨⟨p, q⟩⟩

/-- Both bracketings are defined precisely when each doubled mixed product vanishes. -/
theorem nonempty_bothAdditionLifts_iff (x y z : T ⟶ D) :
    (Nonempty (LeftAdditionLift R x y z) ∧ Nonempty (RightAdditionLift R x y z)) ↔
      d[c[R,x],c[R,y]] = 0 ∧ d[c[R,x],c[R,z]] = 0 ∧ d[c[R,y],c[R,z]] = 0 := by
  rw [nonempty_leftAdditionLift_iff, nonempty_rightAdditionLift_iff]
  constructor
  · rintro ⟨⟨hxy, hsum⟩, ⟨hyz, _⟩⟩
    exact ⟨hxy, by simpa only [hyz, add_zero] using hsum, hyz⟩
  · rintro ⟨hxy, hxz, hyz⟩
    simp only [hxy, hxz, hyz, add_zero, and_self]

/-- On the common domain the two native iterated sums agree, as maps to the disk. -/
theorem leftAdditionLift_add_eq_rightAdditionLift_add {x y z : T ⟶ D}
    (p : LeftAdditionLift R x y z) (q : RightAdditionLift R x y z) :
    p.2.val ≫ additionDomainAdd R = q.2.val ≫ additionDomainAdd R := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [assoc, additionDomainLift_coord]
  exact add_assoc _ _ _

section Domains

variable [leftPB : HasPullback (additionDomainAdd R ▷ firstOrderInfinitesimals R)
    (additionDomainPair R)]
  [rightPB : HasPullback (firstOrderInfinitesimals R ◁ additionDomainAdd R) (additionDomainPair R)]

local notation "a" => additionDomainAdd R
local notation "i" => additionDomainPair R
local notation "pair" => CartesianMonoidalCategory.lift

/-- The left iterated domain pulls back admissibility of the second pair along the first sum. -/
abbrev leftAdditionDomain : C := pullback (additionDomainAdd R ▷ D) (additionDomainPair R)

/-- The right iterated domain pulls back admissibility of the second pair along the first sum. -/
abbrev rightAdditionDomain : C := pullback (D ◁ additionDomainAdd R) (additionDomainPair R)

/-- Forgetting the two admission conditions in the left domain retains the three inputs. -/
def leftAdditionTriple : leftAdditionDomain R ⟶ (D ⊗ D) ⊗ D :=
  pullback.fst (a ▷ D) i ≫ (i ▷ D)

/-- Forgetting the two admission conditions in the right domain retains the three inputs. -/
def rightAdditionTriple : rightAdditionDomain R ⟶ D ⊗ (D ⊗ D) :=
  pullback.fst (D ◁ a) i ≫ (D ◁ i)

open _root_.CategoryTheory.CartesianMonoidalCategory (lift_whiskerRight lift_whiskerLeft
  whiskerRight_fst whiskerRight_snd whiskerLeft_fst whiskerLeft_snd)

omit rightPB in
/-- The left lift data are precisely admission of the given triple to the iterated pullback. -/
theorem exists_leftAdditionTriple_iff (x y z : T ⟶ D) :
    (∃ q : T ⟶ leftAdditionDomain R, q ≫ leftAdditionTriple R = pair (pair x y) z) ↔
      Nonempty (LeftAdditionLift R x y z) := by
  constructor
  · rintro ⟨q, hq⟩
    let m := q ≫ pullback.fst (a ▷ D) i
    have hm : m ≫ (i ▷ D) = pair (pair x y) z := by
      simpa only [m, leftAdditionTriple, assoc] using hq
    let p : AdditionDomainLift R x y := ⟨m ≫ fst P D, by
      have h := congrArg (· ≫ fst (D ⊗ D) D) hm
      simpa only [assoc, whiskerRight_fst, CartesianMonoidalCategory.lift_fst] using h⟩
    have hn : m = pair p.val z := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [p]
      · have h := congrArg (· ≫ snd (D ⊗ D) D) hm
        simpa only [assoc, whiskerRight_snd, CartesianMonoidalCategory.lift_snd] using h
    refine ⟨⟨p, ⟨q ≫ pullback.snd (a ▷ D) i, ?_⟩⟩⟩
    calc
      _ = m ≫ (a ▷ D) := by simp only [m, assoc, pullback.condition]
      _ = _ := by rw [hn, lift_whiskerRight]
  · rintro ⟨⟨p, q⟩⟩
    have h : pair p.val z ≫ (a ▷ D) = q.val ≫ i := by rw [lift_whiskerRight, q.property]
    refine ⟨pullback.lift (pair p.val z) q.val h, ?_⟩
    rw [leftAdditionTriple, pullback.lift_fst_assoc, lift_whiskerRight, p.property]

omit leftPB in
/-- The right lift data are precisely admission of the given triple to the iterated pullback. -/
theorem exists_rightAdditionTriple_iff (x y z : T ⟶ D) :
    (∃ q : T ⟶ rightAdditionDomain R, q ≫ rightAdditionTriple R = pair x (pair y z)) ↔
      Nonempty (RightAdditionLift R x y z) := by
  constructor
  · rintro ⟨q, hq⟩
    let m := q ≫ pullback.fst (D ◁ a) i
    have hm : m ≫ (D ◁ i) = pair x (pair y z) := by
      simpa only [m, rightAdditionTriple, assoc] using hq
    let p : AdditionDomainLift R y z := ⟨m ≫ snd D P, by
      have h := congrArg (· ≫ snd D (D ⊗ D)) hm
      simpa only [assoc, whiskerLeft_snd, CartesianMonoidalCategory.lift_snd] using h⟩
    have hn : m = pair x p.val := by
      apply CartesianMonoidalCategory.hom_ext
      · have h := congrArg (· ≫ fst D (D ⊗ D)) hm
        simpa only [assoc, whiskerLeft_fst, CartesianMonoidalCategory.lift_fst] using h
      · simp [p]
    refine ⟨⟨p, ⟨q ≫ pullback.snd (D ◁ a) i, ?_⟩⟩⟩
    calc
      _ = m ≫ (D ◁ a) := by simp only [m, assoc, pullback.condition]
      _ = _ := by rw [hn, lift_whiskerLeft]
  · rintro ⟨⟨p, q⟩⟩
    have h : pair x p.val ≫ (D ◁ a) = q.val ≫ i := by rw [lift_whiskerLeft, q.property]
    refine ⟨pullback.lift (pair x p.val) q.val h, ?_⟩
    rw [rightAdditionTriple, pullback.lift_fst_assoc, lift_whiskerLeft, p.property]

end Domains

end CategoryTheory.firstOrderInfinitesimals
