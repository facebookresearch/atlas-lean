/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackRing
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Base change of wide pullbacks of square-zero disks

Given carrier pullbacks of the legs and of the original wide cone point along the same
base map, the latter carrier is also a wide pullback of the changed legs. Its disk compares
both with the changed wide disk limit and with the pullback of the original wide disk limit.
The second comparison is obtained by adjoining the new base as one extra leg over the old base.
-/

public noncomputable section

open CategoryTheory Limits
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w}

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

section Pasting

variable {B B' P W : C} {R R' : J → C}
  {f : ∀ j, R j ⟶ B} {g : B' ⟶ B}
  {b : P ⟶ B} {p : ∀ j, P ⟶ R j} (h : ∀ j, p j ≫ f j = b)
  (hp : IsLimit (WidePullbackCone.mk b p h))
  {l : W ⟶ P} {r : W ⟶ B'} (hw : l ≫ b = r ≫ g)
  (hl : IsLimit (PullbackCone.mk l r hw))

private abbrev addedObj : Option J → C
  | none => B'
  | some j => R j

private abbrev addedMap : ∀ i, addedObj (R := R) (B' := B') i ⟶ B
  | none => g
  | some j => f j

private abbrev addedLeg : ∀ i, W ⟶ addedObj (R := R) (B' := B') i
  | none => r
  | some j => l ≫ p j

omit [CartesianMonoidalCategory C] [BraidedCategory C] in
include h hw in
private theorem addedCondition (i : Option J) :
    addedLeg (l := l) (r := r) (p := p) i ≫ addedMap (f := f) (g := g) i = r ≫ g := by
  cases i with
  | none => rfl
  | some j => exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (h j)).trans hw)

private def addedLimit : IsLimit (WidePullbackCone.mk (r ≫ g)
    (addedLeg (l := l) (r := r) (p := p)) (addedCondition h hw)) := by
  let old (s : WidePullbackCone (addedMap (f := f) (g := g))) : s.pt ⟶ P :=
    WidePullbackCone.IsLimit.lift hp s.base (fun j ↦ s.π (some j)) (fun j ↦ s.condition (some j))
  have old_b (s : WidePullbackCone (addedMap (f := f) (g := g))) : old s ≫ b = s.base :=
    WidePullbackCone.IsLimit.lift_base hp _ _ _
  have old_p (s : WidePullbackCone (addedMap (f := f) (g := g))) (j : J) :
      old s ≫ p j = s.π (some j) := WidePullbackCone.IsLimit.lift_π hp _ _ _ j
  let u (s : WidePullbackCone (addedMap (f := f) (g := g))) : s.pt ⟶ W :=
    PullbackCone.IsLimit.lift hl (old s) (s.π none) ((old_b s).trans (s.condition none).symm)
  have ul (s : WidePullbackCone (addedMap (f := f) (g := g))) : u s ≫ l = old s :=
    PullbackCone.IsLimit.lift_fst hl _ _ _
  have ur (s : WidePullbackCone (addedMap (f := f) (g := g))) : u s ≫ r = s.π none :=
    PullbackCone.IsLimit.lift_snd hl _ _ _
  refine WidePullbackCone.IsLimit.mk _ u ?_ ?_ ?_
  · intro s
    change u s ≫ (r ≫ g) = s.base
    rw [← Category.assoc, ur]
    exact s.condition none
  · intro s i
    cases i with
    | none => exact ur s
    | some j =>
      change u s ≫ (l ≫ p j) = _
      rw [← Category.assoc, ul, old_p]
  · intro s m hm hs
    change s.pt ⟶ W at m
    apply PullbackCone.IsLimit.hom_ext hl
    · change m ≫ l = u s ≫ l
      rw [ul]
      apply WidePullbackCone.IsLimit.hom_ext hp
      · change (m ≫ l) ≫ b = old s ≫ b
        rw [Category.assoc, hw, old_b]
        exact hm
      · intro j
        change (m ≫ l) ≫ p j = old s ≫ p j
        rw [Category.assoc, old_p]
        exact hs (some j)
    · exact (hs none).trans (ur s).symm

variable {a : ∀ j, R' j ⟶ R j} {d : ∀ j, R' j ⟶ B'}
  (hd : ∀ j, a j ≫ f j = d j ≫ g)
  (ha : ∀ j, IsLimit (PullbackCone.mk (a j) (d j) (hd j)))
  {p' : ∀ j, W ⟶ R' j} (hr : ∀ j, p' j ≫ d j = r)
  (hx : ∀ j, p' j ≫ a j = l ≫ p j)

private def changedLimit : IsLimit (WidePullbackCone.mk r p' hr) := by
  let old (s : WidePullbackCone d) : s.pt ⟶ P :=
    WidePullbackCone.IsLimit.lift hp (s.base ≫ g) (fun j ↦ s.π j ≫ a j) (by
      intro j
      rw [Category.assoc, hd j, ← Category.assoc, s.condition])
  have old_b (s : WidePullbackCone d) : old s ≫ b = s.base ≫ g :=
    WidePullbackCone.IsLimit.lift_base hp _ _ _
  have old_p (s : WidePullbackCone d) (j : J) : old s ≫ p j = s.π j ≫ a j :=
    WidePullbackCone.IsLimit.lift_π hp _ _ _ j
  let u (s : WidePullbackCone d) : s.pt ⟶ W := PullbackCone.IsLimit.lift hl (old s) s.base (old_b s)
  have ul (s : WidePullbackCone d) : u s ≫ l = old s := PullbackCone.IsLimit.lift_fst hl _ _ _
  have ur (s : WidePullbackCone d) : u s ≫ r = s.base := PullbackCone.IsLimit.lift_snd hl _ _ _
  refine WidePullbackCone.IsLimit.mk _ u ur ?_ ?_
  · intro s j
    apply PullbackCone.IsLimit.hom_ext (ha j)
    · change (u s ≫ p' j) ≫ a j = s.π j ≫ a j
      rw [Category.assoc, hx j, ← Category.assoc, ul, old_p]
    · change (u s ≫ p' j) ≫ d j = s.π j ≫ d j
      rw [Category.assoc, hr j, ur, s.condition]
  · intro s m hm hs
    change s.pt ⟶ W at m
    apply PullbackCone.IsLimit.hom_ext hl
    · change m ≫ l = u s ≫ l
      rw [ul]
      apply WidePullbackCone.IsLimit.hom_ext hp
      · change (m ≫ l) ≫ b = old s ≫ b
        rw [Category.assoc, hw, ← Category.assoc, old_b]
        exact congrArg (· ≫ g) hm
      · intro j
        change (m ≫ l) ≫ p j = old s ≫ p j
        rw [Category.assoc, ← hx j, ← Category.assoc, old_p]
        exact congrArg (· ≫ a j) (hs j)
    · exact hm.trans (ur s).symm

end Pasting

section Comparison

variable {B B' P W : C} {R R' : J → C}
  [RingObj B] [RingObj B'] [RingObj P] [RingObj W] [∀ j, RingObj (R j)] [∀ j, RingObj (R' j)]
  [HasDisk[B]] [HasDisk[B']] [HasDisk[W]] [∀ j, HasDisk[R j]] [∀ j, HasDisk[R' j]]
  {f : ∀ j, R j ⟶ B} {g : B' ⟶ B} {b : P ⟶ B} {p : ∀ j, P ⟶ R j}
  {l : W ⟶ P} {r : W ⟶ B'} {a : ∀ j, R' j ⟶ R j} {d : ∀ j, R' j ⟶ B'} {p' : ∀ j, W ⟶ R' j}
  [∀ j, IsRingHom (f j)] [IsRingHom g] [∀ j, IsRingHom (p j)]
  [IsRingHom l] [IsRingHom r] [∀ j, IsRingHom (d j)] [∀ j, IsRingHom (p' j)]
  (h : ∀ j, p j ≫ f j = b) (hp : IsLimit (WidePullbackCone.mk b p h))
  (hw : l ≫ b = r ≫ g) (hl : IsLimit (PullbackCone.mk l r hw))
  (hd : ∀ j, a j ≫ f j = d j ≫ g) (ha : ∀ j, IsLimit (PullbackCone.mk (a j) (d j) (hd j)))
  (hr : ∀ j, p' j ≫ d j = r) (hx : ∀ j, p' j ≫ a j = l ≫ p j)

local notation "fs" => (fun j : J ↦ (map (f j) : D[R j] ⟶ D[B]))
local notation "ds" => (fun j : J ↦ (map (d j) : D[R' j] ⟶ D[B']))
local notation "Q" => widePullback D[B] (fun j ↦ D[R j]) fs
local notation "Q'" => widePullback D[B'] (fun j ↦ D[R' j]) ds

private instance addedRing (i : Option J) : RingObj (addedObj (R := R) (B' := B') i) := by
  cases i with
  | none => exact (inferInstance : RingObj B')
  | some j => exact (inferInstance : RingObj (R j))

private instance addedHasDisk (i : Option J) : HasDisk[addedObj (R := R) (B' := B') i] := by
  cases i with
  | none => exact (inferInstance : HasDisk[B'])
  | some j => exact (inferInstance : HasDisk[R j])

private instance addedRingHom (i : Option J) : IsRingHom (addedMap (f := f) (g := g) i) := by
  cases i with
  | none => exact (inferInstance : IsRingHom g)
  | some j => exact (inferInstance : IsRingHom (f j))

private instance addedLegRingHom (i : Option J) :
    IsRingHom (addedLeg (l := l) (r := r) (p := p) i) := by
  cases i with
  | none => exact (inferInstance : IsRingHom r)
  | some j => exact (inferInstance : IsRingHom (l ≫ p j))

variable [HasWidePullback D[B] (fun j : J ↦ D[R j]) (fun j ↦ map (f j))]
  [HasWidePullback D[B'] (fun j : J ↦ D[R' j]) (fun j ↦ map (d j))]
  [HasPullback (WidePullback.base (fun j : J ↦ map (f j))) (map g)]

local notation "es" => (fun i : Option J ↦ map (addedMap (f := f) (g := g) i))
local notation "K" => pullback (WidePullback.base fs) (map g)
local notation "kl" => pullback.fst (WidePullback.base fs) (map g)
local notation "kr" => pullback.snd (WidePullback.base fs) (map g)

private def addExtraLeg : ∀ i, K ⟶ D[addedObj (R := R) (B' := B') i]
  | none => kr
  | some j => kl ≫ WidePullback.π fs j

private def extraCone : WidePullbackCone es :=
  WidePullbackCone.mk (kl ≫ WidePullback.base fs) (addExtraLeg (f := f) (g := g)) (by
    intro i
    cases i with
    | none => exact pullback.condition.symm
    | some j =>
      change (kl ≫ WidePullback.π fs j) ≫ map (f j) = _
      rw [Category.assoc, WidePullback.π_arrow])

private def extraLimit : IsLimit (extraCone (f := f) (g := g)) := by
  let a (s : WidePullbackCone es) : s.pt ⟶ Q :=
    WidePullback.lift s.base (fun j ↦ s.π (some j)) (fun j ↦ s.condition (some j))
  have hb (s : WidePullbackCone es) : a s ≫ WidePullback.base fs = s.base :=
    WidePullback.lift_base _ _ _ _
  have hp' (s : WidePullbackCone es) (j : J) : a s ≫ WidePullback.π fs j = s.π (some j) :=
    WidePullback.lift_π _ _ _ _ j
  let u (s : WidePullbackCone es) : s.pt ⟶ K :=
    pullback.lift (a s) (s.π none) ((hb s).trans (s.condition none).symm)
  have ul (s : WidePullbackCone es) : u s ≫ kl = a s := pullback.lift_fst _ _ _
  have ur (s : WidePullbackCone es) : u s ≫ kr = s.π none := pullback.lift_snd _ _ _
  refine WidePullbackCone.IsLimit.mk _ u ?_ ?_ ?_
  · intro s
    change u s ≫ (kl ≫ WidePullback.base fs) = _
    rw [← Category.assoc, ul, hb]
  · intro s i
    cases i with
    | none => exact ur s
    | some j =>
      change u s ≫ (kl ≫ WidePullback.π fs j) = _
      rw [← Category.assoc, ul, hp']
  · intro s m hm hs
    change s.pt ⟶ K at m
    apply pullback.hom_ext
    · rw [ul]
      apply WidePullback.hom_ext fs
      · intro j
        rw [Category.assoc, hp']
        exact hs (some j)
      · rw [Category.assoc, hb]
        exact hm
    · exact (hs none).trans (ur s).symm

private theorem extraHasLimit : HasWidePullback D[B]
    (fun i : Option J ↦ D[addedObj (R := R) (B' := B') i]) es :=
  HasLimit.mk ⟨extraCone (f := f) (g := g), extraLimit (f := f) (g := g)⟩

private def toNativePullback : D[W] ≅ K := by
  letI := extraHasLimit (f := f) (g := g)
  exact diskWidePullbackIso (addedCondition h hw) (addedLimit h hp hw hl) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso (extraLimit (f := f) (g := g))

private theorem toNativePullback_π (i : Option J) :
    (toNativePullback h hp hw hl).hom ≫ addExtraLeg (f := f) (g := g) i =
      map (addedLeg (l := l) (r := r) (p := p) i) := by
  let this := extraHasLimit (f := f) (g := g)
  let e := diskWidePullbackIso (addedCondition h hw) (addedLimit h hp hw hl)
  let v : widePullback D[B] (fun i ↦ D[addedObj (R := R) (B' := B') i]) es ≅ K :=
    (limit.isLimit _).conePointUniqueUpToIso (extraLimit (f := f) (g := g))
  have hv : v.hom ≫ addExtraLeg (f := f) (g := g) i = WidePullback.π es i :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (extraLimit (f := f) (g := g)) (some i)
  change (e.hom ≫ v.hom) ≫ _ = _
  rw [Category.assoc, hv]
  exact diskWidePullbackIso_hom_π _ _ _

/-- The changed wide disk limit is the pullback of the original wide disk limit along the
new base disk map. All ring cones are the supplied carrier cones. -/
def diskWideBaseChangeIso : Q' ≅ K :=
  (diskWidePullbackIso hr (changedLimit h hp hw hl hd ha hr hx)).symm ≪≫
    toNativePullback h hp hw hl

/-- The forward comparison retains the new base coordinate, also when the family is empty. -/
theorem diskWideBaseChangeIso_hom_snd :
    (diskWideBaseChangeIso h hp hw hl hd ha hr hx).hom ≫ kr = WidePullback.base ds := by
  let e := diskWidePullbackIso hr (changedLimit h hp hw hl hd ha hr hx)
  have hv : (toNativePullback h hp hw hl).hom ≫ kr = map r :=
    toNativePullback_π h hp hw hl none
  change (e.inv ≫ (toNativePullback h hp hw hl).hom) ≫ kr = _
  rw [Category.assoc, hv, ← diskWidePullbackIso_hom_base hr (changedLimit h hp hw hl hd ha hr hx)]
  exact e.inv_hom_id_assoc _

/-- The old factor coordinates of the inverse are the composite projections of the supplied
binary carrier pullbacks. -/
theorem diskWideBaseChangeIso_inv_π (j : J) [IsRingHom (a j)] :
    (diskWideBaseChangeIso h hp hw hl hd ha hr hx).inv ≫ WidePullback.π ds j ≫ map (a j) =
      kl ≫ WidePullback.π fs j := by
  let e := toNativePullback h hp hw hl
  have he : e.hom ≫ kl ≫ WidePullback.π fs j = map (l ≫ p j) :=
    toNativePullback_π h hp hw hl (some j)
  change (e.inv ≫ (diskWidePullbackIso hr (changedLimit h hp hw hl hd ha hr hx)).hom) ≫ _ = _
  have hm : map (p' j ≫ a j) = map (l ≫ p j) := by
    apply firstOrderInfinitesimals.hom_ext
    simp only [map_ι, hx j]
  rw [Category.assoc, diskWidePullbackIso_hom_π_assoc, ← map_comp, hm, ← he]
  exact e.inv_hom_id_assoc _

/-- The inverse comparison projects to the given new base disk. -/
theorem diskWideBaseChangeIso_inv_base :
    (diskWideBaseChangeIso h hp hw hl hd ha hr hx).inv ≫ WidePullback.base ds = kr := by
  let e := diskWideBaseChangeIso h hp hw hl hd ha hr hx
  rw [← diskWideBaseChangeIso_hom_snd h hp hw hl hd ha hr hx]
  exact e.inv_hom_id_assoc _

/-- The forward comparison retains each old factor via the corresponding carrier projection. -/
theorem diskWideBaseChangeIso_hom_π (j : J) [IsRingHom (a j)] :
    (diskWideBaseChangeIso h hp hw hl hd ha hr hx).hom ≫ kl ≫ WidePullback.π fs j =
      WidePullback.π ds j ≫ map (a j) := by
  let e := diskWideBaseChangeIso h hp hw hl hd ha hr hx
  rw [← diskWideBaseChangeIso_inv_π h hp hw hl hd ha hr hx j]
  exact e.hom_inv_id_assoc _

/-- For no factors, the base projections identify the two empty wide limits with their
base disks. The forward comparison then projects to the given base-change map. -/
theorem diskWideBaseChangeIso_hom_old_base :
    (diskWideBaseChangeIso h hp hw hl hd ha hr hx).hom ≫ kl ≫ WidePullback.base fs =
      WidePullback.base ds ≫ map g := by
  rw [pullback.condition, ← Category.assoc, diskWideBaseChangeIso_hom_snd]

end Comparison

end CategoryTheory.firstOrderInfinitesimals
