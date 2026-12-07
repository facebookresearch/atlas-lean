/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackMapMono
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Monicity and a collision in a matrix factor

In `ℤ/4 × M₂(ℤ/4)`, the square-zero elements `(2, E₀₁)` and `(2, E₁₀)` agree under
projection to `ℤ/4`. Neither their difference nor its square is square-zero. The sandwich
of the difference by the first element is nonzero, square-zero, and lies over base zero.
The actual wide disk map fails cancellation at this point.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals CartesianMonoidalCategory
open scoped RingObj Matrix

namespace SquareZeroWidePullbackMapMonoTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev A := B × Matrix (Fin 2) (Fin 2) B
private abbrev RB := RingObjCat.mk (C := Type) B
private abbrev D (X : Type) [Ring X] := firstOrderInfinitesimals X

private def internal {X Y : Type} [Ring X] [Ring Y] (f : X →+* Y) :
    RingObjCat.mk X ⟶ RingObjCat.mk Y where
  hom := TypeCat.ofHom f
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2) }

private abbrev slot (X : Type) : Bool → Type
  | true => X
  | false => B

private instance slotRing (X : Type) [Ring X] (i : Bool) : Ring (slot X i) := by
  cases i <;> infer_instance

private abbrev factors (X : Type) [Ring X] (i : Bool) := RingObjCat.mk (slot X i)

private def arrow {X : Type} [Ring X] (f : X →+* B) (i : Bool) : factors X i ⟶ RB := by
  cases i
  · exact 𝟙 _
  · exact internal f

private def projection {X : Type} [Ring X] (f : X →+* B) (i : Bool) :
    RingObjCat.mk X ⟶ factors X i := by
  cases i
  · exact internal f
  · exact 𝟙 _

private theorem compatible {X : Type} [Ring X] (f : X →+* B) (i : Bool) :
    (projection f i).hom ≫ (arrow f i).hom = (internal f).hom := by
  cases i
  · exact Category.comp_id _
  · exact Category.id_comp _

private def carrierLimit {X : Type} [Ring X] (f : X →+* B) :
    IsLimit (WidePullbackCone.mk (internal f).hom (fun i ↦ (projection f i).hom) (compatible f)) :=
  WidePullbackCone.IsLimit.mk _ (fun s ↦ s.π true)
    (fun s ↦ s.condition true)
    (fun s i ↦ by
      cases i
      · exact (s.condition true).trans ((s.condition false).symm.trans (Category.comp_id _))
      · exact Category.comp_id _)
    (fun s l _ h ↦ (Category.comp_id l).symm.trans (h true))

private abbrev augmentation : A →+* B := RingHom.fst B (Matrix (Fin 2) (Fin 2) B)
private abbrev m := internal (X := A) (Y := B) augmentation
private abbrev idB := RingHom.id B

private def k (i : Bool) : factors A i ⟶ factors B i := by
  cases i
  · exact 𝟙 _
  · exact m

private theorem k_over (i : Bool) : k i ≫ arrow idB i = arrow augmentation i := by
  cases i
  · exact Category.id_comp _
  · exact Category.comp_id _

private theorem m_legs (i : Bool) : m ≫ projection idB i = projection augmentation i ≫ k i := by
  cases i
  · exact (Category.comp_id m).trans (Category.comp_id m).symm
  · exact (Category.comp_id m).trans (Category.id_comp m).symm

private def x : A := (2, !![0, 1; 0, 0])
private def y : A := (2, !![0, 0; 1, 0])
private abbrev diff := x - y
private abbrev sandwich := x * diff * x

private theorem x_sq : x * x = 0 := by
  apply Prod.ext
  · decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem y_sq : y * y = 0 := by
  apply Prod.ext
  · decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

private theorem sandwich_sq : sandwich * sandwich = 0 := by
  calc
    sandwich * sandwich = (x * diff) * ((x * x) * (diff * x)) := by
      simp only [sandwich, mul_assoc]
    _ = 0 := by rw [x_sq, zero_mul, mul_zero]

/-- Neither the difference nor its square would give a square-zero point. -/
example : diff * diff ≠ 0 ∧ (diff * diff) * (diff * diff) ≠ 0 := by
  constructor
  · intro h
    exact (by decide : (diff * diff).2 0 0 ≠ 0) (congrArg (fun a : A ↦ a.2 0 0) h)
  · intro h
    exact (by decide : ((diff * diff) * (diff * diff)).2 0 0 ≠ 0)
      (congrArg (fun a : A ↦ a.2 0 0) h)

private def varying {X : Type} [Ring X] (a : X) (ha : a * a = 0) : Bool ⟶ D X :=
  lift (TypeCat.ofHom fun t ↦ if t then a else 0) (by
    apply ConcreteCategory.hom_ext
    intro t
    change (if t then a else 0) * (if t then a else 0) = 0
    cases t <;> simp [ha])

private abbrev point := varying sandwich sandwich_sq
private abbrev zeroAt (X : Type) [Ring X] : Bool ⟶ D X := toUnit Bool ≫ zero X

private theorem selected_image (a : A) (ha : a * a = 0) :
    varying a ha ≫ map (k true).hom = varying a.1 (congrArg Prod.fst ha) := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, varying, lift_ι_assoc, lift_ι]
  apply ConcreteCategory.hom_ext
  intro t
  cases t <;> rfl

/-- The factor disk map sends distinct points to the same varying base point, with value `2`
at `true`. Both images use the actual factor map. -/
example : varying x x_sq ≠ varying y y_sq ∧
    varying x x_sq ≫ map (k true).hom = varying (2 : B) (by decide) ∧
    varying y y_sq ≫ map (k true).hom = varying (2 : B) (by decide) := by
  refine ⟨?_, selected_image x x_sq, selected_image y y_sq⟩
  intro h
  have h' := congrArg (fun p : Bool ⟶ D A ↦ ((p ≫ ι A) true).2 0 1) h
  simp only [varying, lift_ι, TypeCat.ofHom_apply, ite_true] at h'
  exact (by decide : x.2 0 1 ≠ y.2 0 1) h'

private theorem sandwich_image : point ≫ map m.hom = zeroAt B := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, toUnit_zero_ι]
  simp only [point, varying, lift_ι_assoc]
  apply ConcreteCategory.hom_ext
  intro t
  cases t <;> rfl

private theorem point_ne_zero : point ≠ zeroAt A := by
  intro h
  have h' := congrArg (fun p : Bool ⟶ D A ↦ ((p ≫ ι A) true).2 0 1) h
  rw [toUnit_zero_ι] at h'
  simp only [point, varying, lift_ι, TypeCat.ofHom_apply, ite_true] at h'
  exact (by decide : sandwich.2 0 1 ≠ 0) h'

/-- The actual wide disk map fails cancellation over zero. The other factor reads zero
on this witness, via the native disk-wide-pullback comparison. -/
example : ¬ Mono (map m.hom) ∧
    point ≫ (diskWidePullbackIso (compatible augmentation) (carrierLimit augmentation)).hom ≫
      WidePullback.π (fun i ↦ map (arrow augmentation i).hom) false = zeroAt B := by
  constructor
  · intro h
    have e : point ≫ map m.hom = zeroAt A ≫ map m.hom := by
      simpa only [zeroAt, Category.assoc, firstOrderInfinitesimals.zero_map] using sandwich_image
    exact point_ne_zero ((cancel_mono (map m.hom)).mp e)
  · rw [diskWidePullbackIso_hom_π]
    exact sandwich_image

/-- The theorem applies to these actual limit cones and the actual fixed-base map. -/
example : Mono (map m.hom) ↔ ∀ i, Mono (map (k i).hom) :=
  mono_diskWidePullbackMap_iff (compatible augmentation) (compatible idB)
    (carrierLimit augmentation) (carrierLimit idB) k k_over m (Category.comp_id _) m_legs

private theorem projectedEquality {T U V W : Type} {x y : T ⟶ U}
    {m : U ⟶ V} {q : V ⟶ W} {p : U ⟶ W} (h : x ≫ m = y ≫ m) (e : m ≫ q = p) :
    x ≫ p = y ≫ p := by
  rw [← e, ← Category.assoc, ← Category.assoc, h]

section Positive

private abbrev apex (X : Type) := B × (X × X)
private abbrev fanBase (X : Type) [Ring X] :=
  internal (X := apex X) (Y := B) (RingHom.fst B (X × X))
private abbrev factorBase (X : Type) [Ring X] :=
  internal (X := B × X) (Y := B) (RingHom.fst B X)

private def tail (X : Type) [Ring X] (i : Bool) : X × X →+* X :=
  if i then RingHom.snd X X else RingHom.fst X X

private abbrev fanLeg (X : Type) [Ring X] (i : Bool) :=
  internal (X := apex X) (Y := B × X) ((RingHom.id B).prodMap (tail X i))

private theorem fanCondition (X : Type) [Ring X] (i : Bool) :
    (fanLeg X i).hom ≫ (factorBase X).hom = (fanBase X).hom := rfl

private def fanLimit (X : Type) [Ring X] :
    IsLimit (WidePullbackCone.mk (fanBase X).hom (fun i ↦ (fanLeg X i).hom) (fanCondition X)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ TypeCat.ofHom fun a ↦
    (s.base a, ((s.π false a).2, (s.π true a).2))) (fun _ ↦ rfl) ?_ ?_
  · intro s i
    apply ConcreteCategory.hom_ext
    intro a
    have h := congrArg (fun k : s.pt ⟶ B ↦ k a) (s.condition i)
    cases i
    · exact Prod.ext h.symm rfl
    · exact Prod.ext h.symm rfl
  · intro s l hb hl
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k a) hb)
      (Prod.ext (congrArg (fun k : s.pt ⟶ B × X ↦ (k a).2) (hl false))
        (congrArg (fun k : s.pt ⟶ B × X ↦ (k a).2) (hl true)))

private abbrev diag := (RingHom.id B).prod (RingHom.id B)
private abbrev factorHom := (RingHom.id B).prodMap diag
private abbrev wholeHom := (RingHom.id B).prodMap (diag.prodMap diag)
private abbrev diagFactor := internal factorHom
private abbrev diagWhole := internal wholeHom

private theorem diagFactor_injective : Function.Injective factorHom :=
  fun _ _ h ↦ Prod.ext (congrArg (fun a : B × (B × B) ↦ a.1) h)
    (congrArg (fun a : B × (B × B) ↦ a.2.1) h)

private theorem diagBase : diagWhole ≫ fanBase (B × B) = fanBase B :=
  RingObjCat.hom_ext rfl

private theorem diagLeg (i : Bool) :
    diagWhole ≫ fanLeg (B × B) i = fanLeg B i ≫ diagFactor := by
  apply RingObjCat.hom_ext
  cases i <;> rfl

/-- The unital diagonal on a tail is monic on disks, by reading its first copy. The wide map
cancels independently: its original base and both original factor projections agree. -/
example : Mono (map diagFactor.hom) ∧ Mono (map diagWhole.hom) := by
  constructor
  · constructor
    intro T x y h
    apply firstOrderInfinitesimals.hom_ext
    apply ConcreteCategory.hom_ext
    intro a
    apply diagFactor_injective
    have h' : (x ≫ ι (B × B)) ≫ diagFactor.hom = (y ≫ ι (B × B)) ≫ diagFactor.hom := by
      simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι (B × (B × B))) h
    exact congrArg (fun f : T ⟶ B × (B × B) ↦ f a) h'
  · constructor
    intro T x y h
    apply firstOrderInfinitesimals.hom_ext
    have hc : (x ≫ ι (apex B)) ≫ diagWhole.hom = (y ≫ ι (apex B)) ≫ diagWhole.hom := by
      simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι (apex (B × B))) h
    apply WidePullbackCone.IsLimit.hom_ext (fanLimit B)
    · have hb := congrArg RingObjCat.Hom.hom diagBase
      change diagWhole.hom ≫ (fanBase (B × B)).hom = (fanBase B).hom at hb
      exact projectedEquality hc hb
    · intro i
      simp only [WidePullbackCone.mk_π]
      have hl := congrArg RingObjCat.Hom.hom (diagLeg i)
      change diagWhole.hom ≫ (fanLeg (B × B) i).hom = (fanLeg B i).hom ≫ diagFactor.hom at hl
      have he : ((x ≫ ι (apex B)) ≫ (fanLeg B i).hom) ≫ diagFactor.hom =
          ((y ≫ ι (apex B)) ≫ (fanLeg B i).hom) ≫ diagFactor.hom :=
        (Category.assoc _ _ _).trans ((projectedEquality hc hl).trans (Category.assoc _ _ _).symm)
      apply ConcreteCategory.hom_ext
      intro a
      exact diagFactor_injective (congrArg (fun f : T ⟶ B × (B × B) ↦ f a) he)

private abbrev leftPoint := varying ((2, (2, 0)) : apex B) (by decide)
private abbrev rightPoint := varying ((2, (0, 2)) : apex B) (by decide)

/-- Two source points over the same nonzero base read different tails, and the actual
wide map keeps both tails, duplicating each at the corresponding target factor. -/
example :
    (leftPoint ≫ ι (apex B) ≫ (fanBase B).hom) true = 2 ∧
    (rightPoint ≫ ι (apex B) ≫ (fanBase B).hom) true = 2 ∧
    (leftPoint ≫ ι (apex B) ≫ (fanLeg B false).hom) true = (2, 2) ∧
    (rightPoint ≫ ι (apex B) ≫ (fanLeg B false).hom) true = (2, 0) ∧
    (leftPoint ≫ map diagWhole.hom ≫ ι (apex (B × B)) ≫ (fanLeg (B × B) false).hom) true =
      (2, (2, 2)) ∧
    (rightPoint ≫ map diagWhole.hom ≫ ι (apex (B × B)) ≫ (fanLeg (B × B) true).hom) true =
      (2, (2, 2)) := by
  simp only [leftPoint, rightPoint, varying, map_ι_assoc, lift_ι_assoc]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The false projection separates the two nonzero source points over the common base. -/
example : leftPoint ≠ rightPoint := by
  intro h
  have he := congrArg (fun a : Bool ⟶ D (apex B) ↦
    ((a ≫ ι (apex B) ≫ (fanLeg B false).hom) true).2) h
  simp only [leftPoint, rightPoint, varying, lift_ι_assoc] at he
  exact (by decide : (2 : B) ≠ 0) he

end Positive

section Empty

private abbrev EmptyBase := B × B
private abbrev emptySwap := internal (RingEquiv.prodComm : EmptyBase ≃+* EmptyBase).toRingHom
private abbrev emptyId := internal (RingHom.id EmptyBase)
private def emptyLeg (i : Fin 0) : RingObjCat.mk EmptyBase ⟶ RingObjCat.mk EmptyBase := i.elim0

private theorem emptyCondition (e : RingObjCat.mk EmptyBase ⟶ RingObjCat.mk EmptyBase)
    (i : Fin 0) : (emptyLeg i).hom ≫ (emptyLeg i).hom = e.hom := i.elim0

private theorem emptySwapInvolutive : emptySwap.hom ≫ emptySwap.hom = 𝟙 EmptyBase := by
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  rfl

private def emptySourceLimit :
    IsLimit (WidePullbackCone.mk emptySwap.hom (fun i ↦ (emptyLeg i).hom)
      (emptyCondition emptySwap)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ s.base ≫ emptySwap.hom) ?_
    (fun _ i ↦ i.elim0) ?_
  · intro s
    let b : s.pt ⟶ EmptyBase := s.base
    change (b ≫ emptySwap.hom) ≫ emptySwap.hom = b
    exact (Category.assoc b _ _).trans
      ((congrArg (b ≫ ·) emptySwapInvolutive).trans (Category.comp_id b))
  · intro s l hb _
    let b : s.pt ⟶ EmptyBase := s.base
    change (l : s.pt ⟶ EmptyBase) ≫ emptySwap.hom = b at hb
    change (l : s.pt ⟶ EmptyBase) = b ≫ emptySwap.hom
    exact (Category.comp_id l).symm.trans
      ((congrArg (l ≫ ·) emptySwapInvolutive).symm.trans
        ((Category.assoc l _ _).symm.trans (congrArg (· ≫ emptySwap.hom) hb)))

private def emptyTargetLimit :
    IsLimit (WidePullbackCone.mk emptyId.hom (fun i ↦ (emptyLeg i).hom)
      (emptyCondition emptyId)) :=
  WidePullbackCone.IsLimit.mk _ (fun s ↦ s.base) (fun _ ↦ Category.comp_id _)
    (fun _ i ↦ i.elim0) (fun _ l hb _ ↦ (Category.comp_id l).symm.trans hb)

private abbrev emptyDisks (i : Fin 0) := map (emptyLeg i).hom
private abbrev emptyWhole := emptySwap

private theorem emptyWhole_over : emptyWhole ≫ emptyId = emptySwap := Category.comp_id _

/-- The empty carrier still retains a prescribed square-zero base point. Here the actual
source base swaps the two coordinates, sending `(0,2)` to the prescribed `(2,0)` at `true`. -/
example :
    varying ((0, 2) : EmptyBase) (by decide) ≫
      (diskWidePullbackIso (emptyCondition emptySwap) emptySourceLimit).hom ≫
      WidePullback.base emptyDisks = varying ((2, 0) : EmptyBase) (by decide) := by
  rw [diskWidePullbackIso_hom_base]
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, varying, lift_ι_assoc, lift_ι]
  apply ConcreteCategory.hom_ext
  intro a
  cases a <;> rfl

/-- Reading the base after the actual empty wide map agrees with reading the original
source base, at every stage and through the two native comparisons. -/
example {T : Type} (a : T ⟶ D EmptyBase) :
    a ≫ map emptyWhole.hom ≫ (diskWidePullbackIso (emptyCondition emptyId) emptyTargetLimit).hom ≫
      WidePullback.base emptyDisks =
    a ≫ (diskWidePullbackIso (emptyCondition emptySwap) emptySourceLimit).hom ≫
      WidePullback.base emptyDisks := by
  rw [diskWidePullbackIso_hom_base (emptyCondition emptyId) emptyTargetLimit,
    diskWidePullbackIso_hom_base (emptyCondition emptySwap) emptySourceLimit, ← map_comp]
  exact congrArg (fun f : RingObjCat.mk EmptyBase ⟶ RingObjCat.mk EmptyBase ↦ a ≫ map f.hom)
    emptyWhole_over

/-- Over the fixed base, the empty wide map cancels arbitrary generalized points. The
base coordinate agrees by the original base equation; the source cone has no other legs. -/
example : Mono (map emptyWhole.hom) := by
  constructor
  intro _ x y h
  apply firstOrderInfinitesimals.hom_ext
  have hc : (x ≫ ι EmptyBase) ≫ emptyWhole.hom = (y ≫ ι EmptyBase) ≫ emptyWhole.hom := by
    simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι EmptyBase) h
  have hb := congrArg RingObjCat.Hom.hom emptyWhole_over
  change emptyWhole.hom ≫ emptyId.hom = emptySwap.hom at hb
  apply WidePullbackCone.IsLimit.hom_ext emptySourceLimit
  · exact projectedEquality hc hb
  · intro i
    exact i.elim0

end Empty

end SquareZeroWidePullbackMapMonoTest
