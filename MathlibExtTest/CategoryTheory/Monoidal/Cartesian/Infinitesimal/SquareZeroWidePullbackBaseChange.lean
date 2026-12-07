/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackBaseChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-!
The base changes from `ZMod 4` to `ZMod 12` by reduction. The square-zero new
base value `6` maps to `2`, and the two old factor values are `6` and `18`
in `ZMod 36`. The same construction with no factors still reads the base map.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj CommRingObj

namespace SquareZeroWidePullbackBaseChangeTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := ZMod 4
private abbrev B' := ZMod 12
private abbrev F := ZMod 36
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev reduce : F →+* B := ZMod.castHom (by decide : 4 ∣ 36) B
private abbrev changeBase : B' →+* B := ZMod.castHom (by decide : 4 ∣ 12) B

private def internal {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : A ⟶ A' :=
  ↾fun x ↦ f x

private instance {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') :
    IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2)

private abbrev g := internal changeBase
private abbrev f {J : Type} (_ : J) := internal reduce

private def oldRing (J : Type) : Subring (B × (J → F)) :=
  ⨅ j : J, RingHom.eqLocus ((reduce.comp (Pi.evalRingHom (fun _ : J ↦ F) j)).comp
    (RingHom.snd B (J → F))) (RingHom.fst B (J → F))

private abbrev P (J : Type) := ↥(oldRing J)

private def bRing (J : Type) : P J →+* B := (RingHom.fst B (J → F)).comp (oldRing J).subtype
private def pRing {J : Type} (j : J) : P J →+* F :=
  (Pi.evalRingHom (fun _ : J ↦ F) j).comp ((RingHom.snd B (J → F)).comp (oldRing J).subtype)

private abbrev b (J : Type) := internal (bRing J)
private abbrev p {J : Type} (j : J) := internal (pRing j)

private theorem old_mem {J : Type} (x : B × (J → F)) :
    x ∈ oldRing J ↔ ∀ j, reduce (x.2 j) = x.1 := by
  simp only [oldRing, Subring.mem_iInf, RingHom.mem_eqLocus, RingHom.comp_apply]
  rfl

private theorem h {J : Type} (j : J) : p j ≫ f j = b J :=
  ConcreteCategory.hom_ext _ _ fun x ↦ (old_mem x.val).mp x.property j

private def oldLimit (J : Type) : IsLimit (WidePullbackCone.mk (b J) p h) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    (old_mem _).mpr fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hm hs
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hm)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ F ↦ k x) (hs j))

private abbrev legCone := CommRingCat.pullbackCone (CommRingCat.ofHom reduce)
  (CommRingCat.ofHom changeBase)
private abbrev F' : Type := legCone.pt
private abbrev a {J : Type} (_ : J) := internal legCone.fst.hom
private abbrev d {J : Type} (_ : J) := internal legCone.snd.hom
private theorem hd {J : Type} (j : J) : a j ≫ f j = d j ≫ g :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property
private def legLimit {J : Type} (j : J) : IsLimit (PullbackCone.mk (a j) (d j) (hd j)) :=
  (Types.pullbackLimitCone (f j) g).isLimit

private abbrev totalCone (J : Type) := CommRingCat.pullbackCone (CommRingCat.ofHom (bRing J))
  (CommRingCat.ofHom changeBase)
private abbrev W (J : Type) : Type := (totalCone J).pt
private abbrev l (J : Type) := internal (totalCone J).fst.hom
private abbrev r (J : Type) := internal (totalCone J).snd.hom
private theorem hw (J : Type) : l J ≫ b J = r J ≫ g :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property
private def totalLimit (J : Type) : IsLimit (PullbackCone.mk (l J) (r J) (hw J)) :=
  (Types.pullbackLimitCone (b J) g).isLimit

private def p'Ring {J : Type} (j : J) : W J →+* F' := by
  let pairs := ((pRing j).comp (totalCone J).fst.hom).prod (totalCone J).snd.hom
  refine pairs.codRestrict _ ?_
  intro x
  exact ((old_mem x.val.1.val).mp x.val.1.property j).trans x.property

private abbrev p' {J : Type} (j : J) := internal (p'Ring j)
private theorem hr {J : Type} (j : J) : p' j ≫ d j = r J := rfl
private theorem hx {J : Type} (j : J) : p' j ≫ a j = l J ≫ p j := rfl

private abbrev fs {J : Type} (j : J) := map (f j)
private abbrev ds {J : Type} (j : J) := map (d j)
private abbrev Q (J : Type) := widePullback (D B) (fun _ : J ↦ D F) fs
private abbrev Q' (J : Type) := widePullback (D B') (fun _ : J ↦ D F') ds
private abbrev comparison (J : Type) : Q' J ≅ pullback (WidePullback.base (fs (J := J))) (map g) :=
  diskWideBaseChangeIso h (oldLimit J) (hw J) (totalLimit J) hd legLimit hr hx

private def point {A : Type} [CommRing A] (x : A) (hs : x * x = 0) : Unit ⟶ D A :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ fun _ ↦ hs)

private theorem newBase_sq : (6 : B') * 6 = 0 := by decide
private theorem oldBase_sq : (2 : B) * 2 = 0 := by decide
private theorem reduction_six : changeBase 6 = 2 := by decide
private def newPoint := point 6 newBase_sq
private def oldPoint := point 2 oldBase_sq

section Coordinates

variable {J : Type} (values : J → F) (sq : ∀ j, values j * values j = 0)
  (compatible : ∀ j, reduce (values j) = changeBase 6)

private def changedValue (j : J) : F' := ⟨(values j, 6), compatible j⟩
include sq in
private theorem changed_sq (j : J) :
    changedValue values compatible j * changedValue values compatible j = 0 :=
  Subtype.ext (Prod.ext (sq j) newBase_sq)

private theorem changed_compatible (j : J) :
    point (changedValue values compatible j) (changed_sq values sq compatible j) ≫ ds j =
      newPoint := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, newPoint, point, lift_ι, lift_ι_assoc]
  rfl

private def inputChanged : Unit ⟶ Q' J := WidePullback.lift newPoint
  (fun j ↦ point (changedValue values compatible j) (changed_sq values sq compatible j))
  (changed_compatible values sq compatible)

include compatible in
private theorem old_compatible (j : J) : point (values j) (sq j) ≫ fs j = oldPoint := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, oldPoint, point, lift_ι, lift_ι_assoc]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ (compatible j).trans reduction_six

private def inputOld : Unit ⟶ Q J :=
  WidePullback.lift oldPoint (fun j ↦ point (values j) (sq j)) (old_compatible values sq compatible)

private theorem old_new_compatible :
    inputOld values sq compatible ≫ WidePullback.base fs = newPoint ≫ map g := by
  rw [inputOld, WidePullback.lift_base]
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, newPoint, oldPoint, point, lift_ι, lift_ι_assoc]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ reduction_six.symm

private def inputPullback :=
  pullback.lift (inputOld values sq compatible) newPoint (old_new_compatible values sq compatible)

private def oldValue : P J := ⟨(2, values), (old_mem _).mpr fun j ↦
  (compatible j).trans reduction_six⟩

private def totalValue : W J := ⟨(oldValue values compatible, 6), reduction_six.symm⟩

include sq in
private theorem total_sq : totalValue values compatible * totalValue values compatible = 0 :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext oldBase_sq (funext sq))) newBase_sq)

private def totalPoint := point (totalValue values compatible) (total_sq values sq compatible)

private abbrev changedComparison (J : Type) :=
  diskWidePullbackIso (hr (J := J))
    (changedLimit h (oldLimit J) (hw J) (totalLimit J) hd legLimit hr hx)

private abbrev pullbackComparison (J : Type) :=
  toNativePullback h (oldLimit J) (hw J) (totalLimit J)

-- Evaluate the changed disk cone on the literal carrier point.
private theorem total_changed :
    totalPoint values sq compatible ≫ (changedComparison J).hom =
      inputChanged values sq compatible := by
  apply WidePullback.hom_ext (ds (J := J))
  · intro j
    rw [Category.assoc, diskWidePullbackIso_hom_π, inputChanged, WidePullback.lift_π]
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, totalPoint, point, lift_ι, lift_ι_assoc]
    rfl
  · rw [Category.assoc, diskWidePullbackIso_hom_base, inputChanged, WidePullback.lift_base]
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, totalPoint, newPoint, point, lift_ι, lift_ι_assoc]
    rfl

-- Evaluate the other comparison using the original wide comparison and the limiting cone maps.
private theorem native_component (i : Option J) :
    (pullbackComparison J).hom ≫ addExtraLeg (f := f (J := J)) (g := g) i =
      map (addedLeg (l := l J) (r := r J) (p := p) i) := by
  let this := extraHasLimit (f := f (J := J)) (g := g)
  let original := diskWidePullbackIso (addedCondition h (hw J))
    (addedLimit h (oldLimit J) (hw J) (totalLimit J))
  let arrows (i : Option J) := map (addedMap (f := f (J := J)) (g := g) i)
  let final : widePullback (D B) _ arrows ≅
      pullback (WidePullback.base (fs (J := J))) (map g) :=
    (limit.isLimit _).conePointUniqueUpToIso (extraLimit (f := f (J := J)) (g := g))
  change (original.hom ≫ final.hom) ≫ _ = _
  rw [Category.assoc]
  have projection : final.hom ≫ addExtraLeg (f := f (J := J)) (g := g) i =
      WidePullback.π (fun i ↦ map (addedMap (f := f (J := J)) (g := g) i)) i :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (extraLimit (f := f (J := J)) (g := g)) (some i)
  rw [projection]
  exact diskWidePullbackIso_hom_π _ _ _

private theorem total_pullback :
    totalPoint values sq compatible ≫ (pullbackComparison J).hom =
      inputPullback values sq compatible := by
  have hright : (pullbackComparison J).hom ≫ pullback.snd _ _ = map (r J) :=
    native_component none
  have hbase : totalPoint values sq compatible ≫ (pullbackComparison J).hom ≫ pullback.snd _ _ =
      newPoint := by
    rw [hright]
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, totalPoint, newPoint, point, lift_ι, lift_ι_assoc]
    rfl
  apply pullback.hom_ext
  · rw [inputPullback, pullback.lift_fst]
    apply WidePullback.hom_ext (fs (J := J))
    · intro j
      simp only [Category.assoc, inputOld, WidePullback.lift_π]
      rw [show (pullbackComparison J).hom ≫ _ ≫ WidePullback.π fs j = map (l J ≫ p j) from
        native_component (some j)]
      apply firstOrderInfinitesimals.hom_ext
      simp only [Category.assoc, map_ι, totalPoint, point, lift_ι, lift_ι_assoc]
      rfl
    · simp only [Category.assoc, pullback.condition]
      rw [← Category.assoc (pullbackComparison J).hom,
        ← Category.assoc (totalPoint values sq compatible), hbase]
      exact (old_new_compatible values sq compatible).symm
  · rw [Category.assoc, inputPullback, pullback.lift_snd]
    exact hbase

private theorem compute_forward :
    inputChanged values sq compatible ≫ (comparison J).hom =
      inputPullback values sq compatible := by
  change inputChanged values sq compatible ≫
    ((changedComparison J).symm ≪≫ pullbackComparison J).hom = _
  rw [← total_changed, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, total_pullback]

private theorem compute_inverse :
    inputPullback values sq compatible ≫ (comparison J).inv =
      inputChanged values sq compatible := by
  change inputPullback values sq compatible ≫
    ((changedComparison J).symm ≪≫ pullbackComparison J).inv = _
  rw [← total_pullback, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Iso.hom_inv_id_assoc, total_changed]

end Coordinates

private def value (j : Bool) : F := if j then 18 else 6
private theorem value_sq (j : Bool) : value j * value j = 0 := by cases j <;> decide
private theorem value_base (j : Bool) : reduce (value j) = changeBase 6 := by cases j <;> decide

example : ¬ Function.Injective g := fun hc ↦
  (by decide : (4 : B') ≠ 0) (hc (by decide : g 4 = g 0))

private abbrev forward {J : Type} (values : J → F) (sq : ∀ j, values j * values j = 0)
    (compatible : ∀ j, reduce (values j) = changeBase 6) :=
  inputChanged values sq compatible ≫ (comparison J).hom

example : forward value value_sq value_base ≫ pullback.snd _ _ ≫ ι B' = ↾fun _ ↦ 6 := by
  unfold forward
  rw [compute_forward,
    inputPullback, pullback.lift_snd_assoc, newPoint, point, lift_ι]

example (j : Bool) :
    forward value value_sq value_base ≫ pullback.fst _ _ ≫ WidePullback.π fs j ≫ ι F =
      ↾fun _ ↦ if j then 18 else 6 := by
  unfold forward
  rw [compute_forward,
    inputPullback, pullback.lift_fst_assoc, inputOld, WidePullback.lift_π_assoc, point, lift_ι]
  rfl

private theorem inverseFactor (j : Bool) :
    inputPullback value value_sq value_base ≫ (comparison Bool).inv ≫ WidePullback.π ds j ≫ ι F' =
      ↾fun _ ↦ changedValue value value_base j := by
  rw [← Category.assoc (inputPullback value value_sq value_base), compute_inverse, inputChanged,
    WidePullback.lift_π_assoc, point, lift_ι]

example (j : Bool) :
    (ι F' (WidePullback.π ds j ((comparison Bool).inv
      (inputPullback value value_sq value_base ())))).val =
      ((if j then 18 else 6), 6) :=
  congrArg (fun k : Unit ⟶ F' ↦ (k ()).val) (inverseFactor j)

example : (comparison Bool).inv ≫ WidePullback.π ds true ≫ map (a true) =
    pullback.fst _ _ ≫ WidePullback.π fs true :=
  diskWideBaseChangeIso_inv_π h (oldLimit Bool) (hw Bool) (totalLimit Bool) hd legLimit hr hx true

private abbrev emptyValues := (isEmptyElim : Fin 0 → F)

example : forward emptyValues (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j) ≫
    pullback.fst _ _ ≫ WidePullback.base fs ≫ ι B = ↾fun _ ↦ 2 := by
  rw [pullback.condition_assoc]
  unfold forward
  rw [compute_forward, inputPullback, pullback.lift_snd_assoc, map_ι, newPoint, point, lift_ι_assoc]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ reduction_six

end SquareZeroWidePullbackBaseChangeTests
