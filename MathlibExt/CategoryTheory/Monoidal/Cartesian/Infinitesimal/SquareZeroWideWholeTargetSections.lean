/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber

/-!
# Sections by lifts on the whole target disk

A section over the base can choose its source leg using the entire target point,
not just the projection to the corresponding target factor.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {B P Q : RingObjCat C} {R S : I → RingObjCat C}

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A
local notation "disk[" m "]" => map (RingObjCat.Hom.hom m)

variable [HasDisk[B.X]] [HasDisk[P.X]] [HasDisk[Q.X]]
  [∀ i, HasDisk[(R i).X]] [∀ i, HasDisk[(S i).X]]
  {f : ∀ i, R i ⟶ B} {g : ∀ i, S i ⟶ B}
  [HasWidePullback D[B.X] (fun i : I ↦ D[(R i).X]) (fun i ↦ disk[f i])]
  [HasWidePullback D[B.X] (fun i : I ↦ D[(S i).X]) (fun i ↦ disk[g i])]
  {b : P ⟶ B} {c : Q ⟶ B} {p : ∀ i, P ⟶ R i} {q : ∀ i, Q ⟶ S i}
  (hp : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (hq : ∀ i, (q i).hom ≫ (g i).hom = c.hom)
  (limP : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hp))
  (limQ : IsLimit (WidePullbackCone.mk c.hom (fun i ↦ (q i).hom) hq))
  (k : ∀ i, R i ⟶ S i) (comm : ∀ i, k i ≫ g i = f i)
  (m : P ⟶ Q) (hm : m ≫ c = b) (legs : ∀ i, m ≫ q i = p i ≫ k i)

/-- Sections of the original disk map over the base are equivalent to families of
lifts on the whole target disk. Each lift lies over the common base and projects
under its factor map to the original target leg. The inverse uses the native
wide pullback reconstruction at the target disk as stage. -/
def diskWidePullbackSectionEquivLifts :
    {s : D[Q.X] ⟶ D[P.X] // s ≫ disk[m] = 𝟙 _ ∧ s ≫ disk[b] = disk[c]} ≃
      (∀ i, {s : D[Q.X] ⟶ D[(R i).X] //
        s ≫ disk[f i] = disk[c] ∧ s ≫ disk[k i] = disk[q i]}) := by
  let source := diskWidePullbackFiberEquiv hp limP (disk[c])
  let target := diskWidePullbackFiberEquiv hq limQ (disk[c])
  let identity : {y : D[Q.X] ⟶ D[Q.X] // y ≫ disk[c] = disk[c]} :=
    ⟨𝟙 _, Category.id_comp _⟩
  have idProj (i : I) : (target identity i).val = disk[q i] := by
    change 𝟙 _ ≫ (diskWidePullbackIso hq limQ).hom ≫ WidePullback.π _ i = _
    rw [Category.id_comp, diskWidePullbackIso_hom_π]
  have sectionEquations (x : {y : D[Q.X] ⟶ D[P.X] // y ≫ disk[b] = disk[c]}) :
      (diskFiberMap m hm x).val = 𝟙 _ ↔
        ∀ i, (source x i).val ≫ disk[k i] = disk[q i] := by
    have comparison := diskWidePullbackFiberEquiv_selectedMap hp hq limP limQ
      (id : I → I) k comm m hm legs (disk[c]) x
    change target (diskFiberMap m hm x) =
      (fun i ↦ diskFiberMap (k i) (comm i) (source x i)) at comparison
    constructor
    · intro rightInverse i
      have equalsIdentity : diskFiberMap m hm x = identity := Subtype.ext rightInverse
      rw [equalsIdentity] at comparison
      exact (congrArg (fun family ↦ (family i).val) comparison).symm.trans (idProj i)
    · intro equations
      have equalsIdentity : diskFiberMap m hm x = identity := by
        apply target.injective
        rw [comparison]
        funext i
        exact Subtype.ext ((equations i).trans (idProj i).symm)
      exact congrArg Subtype.val equalsIdentity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s i
    let x := (⟨s.val, s.property.2⟩ : {y : D[Q.X] ⟶ D[P.X] // y ≫ disk[b] = disk[c]})
    exact ⟨(source x i).val, (source x i).property, (sectionEquations x).mp s.property.1 i⟩
  · intro family
    let values (i : I) : {y : D[Q.X] ⟶ D[(R i).X] // y ≫ disk[f i] = disk[c]} :=
      ⟨(family i).val, (family i).property.1⟩
    let x := source.symm values
    refine ⟨x.val, (sectionEquations x).mpr ?_, x.property⟩
    rw [Equiv.apply_symm_apply]
    exact fun i ↦ (family i).property.2
  · intro s
    apply Subtype.ext
    let x : {y : D[Q.X] ⟶ D[P.X] // y ≫ disk[b] = disk[c]} := ⟨s.val, s.property.2⟩
    change (source.symm (source x)).val = x.val
    exact congrArg Subtype.val (source.symm_apply_apply x)
  · intro family
    funext i
    apply Subtype.ext
    exact congrArg (fun values ↦ (values i).val)
      (source.apply_symm_apply (fun j ↦ ⟨(family j).val, (family j).property.1⟩))

end CategoryTheory.firstOrderInfinitesimals
