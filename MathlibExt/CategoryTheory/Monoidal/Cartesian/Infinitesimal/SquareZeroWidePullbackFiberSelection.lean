/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber

/-!
# Selection and maps of factors in a fixed base fiber

A supplied ring map between two wide pullback rings acts on the choices of lifts over a
fixed base point. A target factor can use any source factor, followed by a ring map over
the base. Repeated source factors yield repeated choices, with the specified map applied
separately at each target factor.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w x

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A
local notation "disk[" g "]" => map (RingObjCat.Hom.hom g)

private theorem disk_composite_eq {P Q R B : RingObjCat C}
    [HasDisk[P.X]] [HasDisk[Q.X]] [HasDisk[R.X]] [HasDisk[B.X]]
    {f : P ⟶ Q} {g : Q ⟶ B} {k : P ⟶ R} {l : R ⟶ B} (comm : f ≫ g = k ≫ l) :
    disk[f] ≫ disk[g] = disk[k] ≫ disk[l] :=
  (map_comp f.hom g.hom).symm.trans
    ((congrArg (fun m : P ⟶ B ↦ disk[m]) comm).trans (map_comp k.hom l.hom))

/-- A ring morphism over a fixed base induces postcomposition in the fiber over a
prescribed generalized base point. -/
def diskFiberMap {P Q B : RingObjCat C} [HasDisk[P.X]] [HasDisk[Q.X]] [HasDisk[B.X]]
    {b : P ⟶ B} {c : Q ⟶ B} (m : P ⟶ Q) (hm : m ≫ c = b)
    {T : C} {a : T ⟶ D[B.X]} :
    {p : T ⟶ D[P.X] // p ≫ disk[b] = a} → {q : T ⟶ D[Q.X] // q ≫ disk[c] = a} :=
  fun p ↦ ⟨p.val ≫ disk[m], by
    rw [Category.assoc, ← map_comp]
    exact (congrArg (fun g : P ⟶ B ↦ p.val ≫ disk[g]) hm).trans p.property⟩

section Wide

variable {I : Type w} {J : Type x} {B P Q : RingObjCat C}
  {R : I → RingObjCat C} {S : J → RingObjCat C}
  [HasDisk[B.X]] [HasDisk[P.X]] [HasDisk[Q.X]]
  [∀ i, HasDisk[(R i).X]] [∀ j, HasDisk[(S j).X]]
  {f : ∀ i, R i ⟶ B} {g : ∀ j, S j ⟶ B}
  [HasWidePullback D[B.X] (fun i : I ↦ D[(R i).X]) (fun i ↦ disk[f i])]
  [HasWidePullback D[B.X] (fun j : J ↦ D[(S j).X]) (fun j ↦ disk[g j])]
  {b : P ⟶ B} {c : Q ⟶ B} {p : ∀ i, P ⟶ R i} {q : ∀ j, Q ⟶ S j}
  (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (hq : ∀ j, (q j).hom ≫ (g j).hom = c.hom)
  (limP : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp))
  (limQ : IsLimit (WidePullbackCone.mk c.hom (fun j ↦ (q j).hom) hq))
  (select : J → I) (k : ∀ j, R (select j) ⟶ S j) (comm : ∀ j, k j ≫ g j = f (select j))
  (m : P ⟶ Q) (hm : m ≫ c = b) (legs : ∀ j, m ≫ q j = p (select j) ≫ k j)
  {T : C} (a : T ⟶ D[B.X])

local notation "sourceFiber" => (diskWidePullbackFiberEquiv hp limP a)
local notation "targetFiber" => (diskWidePullbackFiberEquiv hq limQ a)

include legs in
/-- Under the native fiber equivalences, a supplied map of fixed-base pullback rings acts
by selecting the original lifts and applying the specified factor ring maps. -/
theorem diskWidePullbackFiberEquiv_selectedMap (value : {y : T ⟶ D[P.X] // y ≫ disk[b] = a}) :
    targetFiber (diskFiberMap m hm value) =
      fun j ↦ diskFiberMap (k j) (comm j) (sourceFiber value (select j)) := by
  funext j
  apply Subtype.ext
  unfold diskWidePullbackFiberEquiv diskFiberMap
  change (value.val ≫ disk[m]) ≫ (diskWidePullbackIso hq limQ).hom ≫ WidePullback.π _ j =
    (value.val ≫ (diskWidePullbackIso hp limP).hom ≫ WidePullback.π _ (select j)) ≫ disk[k j]
  simp only [Category.assoc, diskWidePullbackIso_hom_π]
  exact congrArg (value.val ≫ ·) (disk_composite_eq (legs j))

include legs in
/-- Reconstructing from selected lifts agrees with applying the supplied map to the
original reconstruction. This compares the inverse equivalences on entire families. -/
theorem diskWidePullbackFiberEquiv_symm_selectedMap
    (values : ∀ i, {y : T ⟶ D[(R i).X] // y ≫ disk[f i] = a}) :
    (targetFiber).symm (fun j ↦ diskFiberMap (k j) (comm j) (values (select j))) =
      diskFiberMap m hm ((sourceFiber).symm values) := by
  apply (targetFiber).injective
  rw [Equiv.apply_symm_apply,
    diskWidePullbackFiberEquiv_selectedMap hp hq limP limQ select k comm m hm legs a,
    Equiv.apply_symm_apply]

end Wide

end CategoryTheory.firstOrderInfinitesimals
