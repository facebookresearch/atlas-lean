/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.PerceivedColimit
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
A chosen coequalizer in `Type` identifies `(false, b)` and `(true, b)` while retaining `b`.
The tests use a nonconstant Bool-parameter family, change the parameter by negation, and project
from an independently chosen limit of two different target types.

## Transport of chosen data

The target encoding cycles three numerals, the cocone encoding changes its apex and legs, and
an alternative closed structure uses lifted function objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite

noncomputable section

namespace PerceivedColimitTest

private def left : (Bool : Type) ⟶ (Bool × Bool : Type) := ↾fun b ↦ (false, b)
private def right : (Bool : Type) ⟶ (Bool × Bool : Type) := ↾fun b ↦ (true, b)
private def quotientMap : (Bool × Bool : Type) ⟶ (Bool : Type) := ↾Prod.snd

private def chosenCocone : Cofork left right := Cofork.ofπ quotientMap rfl

private def chosenColimit : IsColimit chosenCocone :=
  Cofork.IsColimit.mk _ (fun s ↦ ↾fun b ↦ s.π (false, b))
    (fun s ↦ by
      ext ⟨flag, b⟩
      change s.π (false, b) = s.π (flag, b)
      cases flag
      · rfl
      · exact ConcreteCategory.congr_hom s.condition b)
    (fun s m hm ↦ by
      ext b
      exact congrArg (fun f : (Bool × Bool : Type) ⟶ s.pt ↦ f (false, b)) hm)

private def naturalNumbersPerceive : PerceivesColimit (ℕ : Type) chosenCocone :=
  .ofIsColimitBraided chosenColimit

private def boolsPerceive : PerceivesColimit (Bool : Type) chosenCocone :=
  .ofIsColimitBraided chosenColimit

private def rootMap : chosenCocone.pt ⊗ (Bool : Type) ⟶ (ℕ : Type) :=
  ↾fun pair ↦ if pair.1 && !pair.2 then 17 else 3

private def family : ParameterFamily (parallelPair left right) (Bool : Type) (ℕ : Type) :=
  ParameterFamily.restrict chosenCocone rootMap

example : family.1 WalkingParallelPair.one ((true, true), false) = 17 := rfl
example : family.1 WalkingParallelPair.one ((false, true), true) = 3 := rfl

example : naturalNumbersPerceive.extend family (true, false) = 17 := by
  have h := naturalNumbersPerceive.extend_fac family WalkingParallelPair.one
  exact congrArg (fun f : ((Bool × Bool) × Bool : Type) ⟶ (ℕ : Type) ↦ f ((true, true), false)) h

example : naturalNumbersPerceive.extend
    (family.reparam (↾Bool.not : (Bool : Type) ⟶ Bool)) (true, true) = 17 := by
  rw [naturalNumbersPerceive.extend_reparam]
  have h := naturalNumbersPerceive.extend_fac family WalkingParallelPair.one
  exact congrArg (fun f : ((Bool × Bool) × Bool : Type) ⟶ (ℕ : Type) ↦ f ((true, true), false)) h

example : (naturalNumbersPerceive.parameterEquiv (Bool : Type)).symm family = rootMap :=
  (naturalNumbersPerceive.extend_unique family rootMap (fun _ ↦ rfl)).symm

private def productTargets := Types.binaryProductCone (ℕ : Type) (Bool : Type)

private def productLimit : IsLimit productTargets := Types.binaryProductLimit (ℕ : Type) Bool

private def eachTargetPerceives (j : Discrete WalkingPair) :
    PerceivesColimit ((pair (ℕ : Type) Bool).obj j) chosenCocone := by
  obtain ⟨side⟩ := j
  cases side
  · exact naturalNumbersPerceive
  · exact boolsPerceive

private def productFamily :
    ParameterFamily (parallelPair left right) (Bool : Type) productTargets.pt :=
  ParameterFamily.restrict chosenCocone (↾fun pair ↦ (rootMap pair, pair.2))

example : ((PerceivesColimit.ofIsLimit productLimit eachTargetPerceives).extend
    productFamily (true, false)).1 = 17 := by
  have h := PerceivesColimit.ofIsLimit_extend_π productLimit eachTargetPerceives
    productFamily ⟨WalkingPair.left⟩
  let evalAt : ((Bool × Bool : Type) ⟶ (ℕ : Type)) → ℕ := fun f ↦ f (true, false)
  have hf := naturalNumbersPerceive.extend_fac
    (productFamily.postcomp productTargets.fst) WalkingParallelPair.one
  exact (congrArg evalAt h).trans
    (congrArg (fun f : ((Bool × Bool) × Bool : Type) ⟶ (ℕ : Type) ↦ f ((true, true), false)) hf)

example : PerceivesColimit ((ihom (Bool : Type)).obj ℕ) chosenCocone :=
  naturalNumbersPerceive.mappingObject (Bool : Type)

private def flip : ((Bool : Type) ⟶ (ℕ : Type)) ⟶ ((Bool : Type) ⟶ (ℕ : Type)) :=
  ↾fun f ↦ ↾fun b ↦ f (!b)

private theorem flip_twice : flip ≫ flip = 𝟙 _ := by
  ext f b
  change f (!!b) = f b
  rw [Bool.not_not]

private def flipFunctions : (ihom (Bool : Type)).obj ℕ ≅ (ihom (Bool : Type)).obj ℕ where
  hom := flip
  inv := flip
  hom_inv_id := flip_twice
  inv_hom_id := flip_twice

private def restrictionCone := perceivedCone (ℕ : Type) chosenCocone
private def flippedCone := restrictionCone.extend flipFunctions.inv
private def flippedLimit : IsLimit flippedCone :=
  naturalNumbersPerceive.ofIsoLimit (restrictionCone.extendIso flipFunctions)

private def comparison := naturalNumbersPerceive.comparisonIso flippedLimit
private def probe : (Bool : Type) ⟶ (ℕ : Type) := ↾fun b ↦ if b then 41 else 11

example : (show (Bool : Type) ⟶ (ℕ : Type) from comparison.hom probe) true = 11 := by
  have h := PerceivesColimit.comparison_π (c := chosenCocone) flippedLimit
    (op WalkingParallelPair.one)
  rw [← naturalNumbersPerceive.comparisonIso_hom flippedLimit] at h
  let evalAt (f : ((Bool : Type) ⟶ (ℕ : Type)) ⟶ ((Bool × Bool : Type) ⟶ (ℕ : Type))) :=
    f probe (false, false)
  exact congrArg evalAt h

example : (show (Bool : Type) ⟶ (ℕ : Type) from comparison.inv probe) false = 41 := by
  have h := naturalNumbersPerceive.comparisonIso_inv_π flippedLimit (op WalkingParallelPair.one)
  let evalAt (f : ((Bool : Type) ⟶ (ℕ : Type)) ⟶ ((Bool × Bool : Type) ⟶ (ℕ : Type))) :=
    f probe (true, false)
  exact congrArg evalAt h

private def nonColimitCocone : Cofork left right :=
  Cofork.ofπ (↾fun _ ↦ false : (Bool × Bool : Type) ⟶ (Bool : Type)) rfl

example : ¬ Nonempty (IsColimit nonColimitCocone) := by
  rintro ⟨h⟩
  have heq : (𝟙 (Bool : Type)) = (↾fun _ ↦ false) :=
    Cofork.IsColimit.hom_ext h rfl
  cases ConcreteCategory.congr_hom heq true

example : PerceivesColimit (PUnit : Type) nonColimitCocone := by
  apply PerceivesColimit.ofRestrictionBijective
  intro S
  refine ⟨?_, fun b ↦ ⟨↾fun _ ↦ PUnit.unit, ?_⟩⟩
  · intro f g _
    ext x
  · apply Subtype.ext
    funext j
    ext x

private def cycleNumerals : ℕ ≃ ℕ := (Equiv.swap 3 17).trans (Equiv.swap 3 29)

private def targetEncoding : (ℕ : Type) ≅ ULift.{0} ℕ where
  hom := ↾fun n ↦ ULift.up (cycleNumerals n)
  inv := ↾fun n ↦ cycleNumerals.symm n.down
  hom_inv_id := by
    ext n
    exact cycleNumerals.symm_apply_apply n
  inv_hom_id := by
    ext n
    exact cycleNumerals.apply_symm_apply n.down

example : targetEncoding.hom 17 = ULift.up 29 := by decide
example : targetEncoding.inv (ULift.up 17) = 3 := by decide

example : ((naturalNumbersPerceive.ofIso targetEncoding).extend
    (family.postcomp targetEncoding.hom) (true, false)).down = 29 := by
  have fac := (naturalNumbersPerceive.ofIso targetEncoding).extend_fac
    (family.postcomp targetEncoding.hom) WalkingParallelPair.one
  exact congrArg (fun f : ((Bool × Bool) × Bool : Type) ⟶ ULift.{0} ℕ ↦
    (f ((true, true), false)).down) fac

private def apexEncoding : chosenCocone.pt ≅ ULift.{0} Bool where
  hom := ↾fun b ↦ ULift.up (!b)
  inv := ↾fun b ↦ !b.down
  hom_inv_id := by
    ext b
    exact Bool.not_not b
  inv_hom_id := by
    ext b
    exact Bool.not_not b.down

private def reencodedCocone := chosenCocone.extend apexEncoding.hom
private def reencodedPerceives : PerceivesColimit (ℕ : Type) reencodedCocone :=
  naturalNumbersPerceive.ofCoconeIso (chosenCocone.extendIso apexEncoding)

example : reencodedCocone.ι.app WalkingParallelPair.one (false, true) = ULift.up false := rfl

example : reencodedPerceives.extend family (ULift.up false, false) = 17 := by
  have fac := reencodedPerceives.extend_fac family WalkingParallelPair.one
  exact congrArg (fun f : ((Bool × Bool) × Bool : Type) ⟶ (ℕ : Type) ↦
    f ((false, true), false)) fac

example : reencodedPerceives.extend family (ULift.up true, false) = 3 := by
  have fac := reencodedPerceives.extend_fac family WalkingParallelPair.one
  exact congrArg (fun f : ((Bool × Bool) × Bool : Type) ⟶ (ℕ : Type) ↦
    f ((true, false), false)) fac

@[instance_reducible]
private def liftedClosed : MonoidalClosed (Type) :=
  ⟨fun D ↦ ⟨ihom D ⋙ uliftFunctor.{0, 0},
    (ihom.adjunction D).ofNatIsoRight ((Functor.rightUnitor (ihom D)).symm ≪≫
      Functor.isoWhiskerLeft (ihom D) uliftFunctorTrivial.symm)⟩⟩

example : (@exponentInto (Type) _ _ liftedClosed ℕ).obj (op Bool) =
    ULift.{0} ((Bool : Type) ⟶ (ℕ : Type)) := rfl

private def liftedPerceives :
    @PerceivesColimit (Type) _ _ liftedClosed _ _ _ ℕ chosenCocone :=
  (PerceivesColimit.equivOfMonoidalClosed inferInstance liftedClosed ℕ chosenCocone)
    naturalNumbersPerceive

private def liftedExtension : (Bool × Bool : Type) ⟶ (ℕ : Type) :=
  letI := liftedClosed
  liftedPerceives.extend family

example : liftedExtension = naturalNumbersPerceive.extend family := by
  apply naturalNumbersPerceive.extend_unique family
  intro j
  let _ := liftedClosed
  exact liftedPerceives.extend_fac family j

end PerceivedColimitTest
