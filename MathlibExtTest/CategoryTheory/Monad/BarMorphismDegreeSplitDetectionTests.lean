/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarMorphismDegreeSplitDetection
import Mathlib.CategoryTheory.Monad.Types

/-! The diagonal and disjunction of pointed Boolean algebras distinguish the two
kinds of splitting on the actual positive-degree bar maps. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarMorphismDegreeSplitDetectionTests

private abbrev T : Monad Type := ofTypeMonad Option

private def pointed (X : Type) (base : X) : T.Algebra where
  A := X
  a := ↾fun value ↦ value.getD base
  unit := by ext x; rfl
  assoc := by ext value; rcases value with _ | _ | x <;> rfl

private abbrev B := pointed Bool false
private abbrev P := pointed (Bool × Bool) (false, false)

private def diag : B ⟶ P where
  f := ↾fun x ↦ (x, x)
  h := by ext value; cases value <;> rfl

private def disj : P ⟶ B where
  f := ↾fun x ↦ x.1 || x.2
  h := by ext value; cases value <;> rfl

private def disjCarrierSection : SplitEpi disj.f where
  section_ := ↾fun x : Bool ↦ (false, x)
  id := by ext x; rfl

private def diagCarrierRetraction : SplitMono diag.f where
  retraction := ↾fun x : Bool × Bool ↦ x.2
  id := by ext x; rfl

private theorem nativeDegree {A₀ A₁ : T.Algebra} (f : A₀ ⟶ A₁) (n : ℕ) :
    emHomDegree f n = T.free.map ((monadPow T n).map f.f) := by
  change ((emHom f).left.app (op (SimplexCategory.mk n))).app (Discrete.mk PUnit.unit) = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change T.free.map ((monadPow T n).map f.f) ≫ 𝟙 _ = _
  exact Category.comp_id _

private def degreeOneSection : SplitEpi (emHomDegree disj 1) where
  section_ := T.free.map ((monadPow T 1).map disjCarrierSection.section_)
  id := by
    have h := ((disjCarrierSection.map (monadPow T 1)).map T.free).id
    exact (congrArg (fun m ↦ T.free.map ((monadPow T 1).map disjCarrierSection.section_) ≫ m)
      (nativeDegree disj 1)).trans h

private def degreeOneRetraction : SplitMono (emHomDegree diag 1) where
  retraction := T.free.map ((monadPow T 1).map diagCarrierRetraction.retraction)
  id := by
    have h := ((diagCarrierRetraction.map (monadPow T 1)).map T.free).id
    exact (congrArg (fun m ↦ m ≫ T.free.map ((monadPow T 1).map diagCarrierRetraction.retraction))
      (nativeDegree diag 1)).trans h

example : degreeOneSection.section_.f (some (some true)) =
    (some (some (false, true)) : Option (Option (Bool × Bool))) := by
  unfold degreeOneSection
  rfl

example : ((degreeOneSection.section_ ≫ emHomDegree disj 1).f) (some (some true)) =
    (some (some true) : Option (Option Bool)) := by
  change (emHomDegree disj 1).f (degreeOneSection.section_.f (some (some true))) = _
  have e : degreeOneSection.section_.f (some (some true)) =
      (some (some (false, true)) : Option (Option (Bool × Bool))) := by
    unfold degreeOneSection
    rfl
  have read : ∀ x : Option (Option (Bool × Bool)),
      (emHomDegree disj 1).f x = x.map (Option.map fun y ↦ y.1 || y.2) := by
    rw [nativeDegree]
    intro x
    rfl
  exact (read _).trans (congrArg (Option.map (Option.map fun y : Bool × Bool ↦ y.1 || y.2)) e)

example : degreeOneRetraction.retraction.f (some (some (true, false))) =
    (some (some false) : Option (Option Bool)) := by
  unfold degreeOneRetraction
  rfl

example : ((emHomDegree diag 1 ≫ degreeOneRetraction.retraction).f) (some (some true)) =
    (some (some true) : Option (Option Bool)) := by
  have e : (emHomDegree diag 1).f (some (some true)) =
      (some (some (true, true)) : Option (Option (Bool × Bool))) := by
    rw [nativeDegree]
    rfl
  change degreeOneRetraction.retraction.f ((emHomDegree diag 1).f (some (some true))) = _
  exact (congrArg (fun x : Option (Option (Bool × Bool)) ↦ degreeOneRetraction.retraction.f x)
    e).trans (by unfold degreeOneRetraction; rfl)

example (s : SplitEpi (emHomDegree diag 1)) : False := by
  let input : Option (Option (Bool × Bool)) := some (some (false, true))
  let preimage : Option (Option Bool) := s.section_.f input
  let eval : ((Option (Option (Bool × Bool)) : Type) ⟶
      (Option (Option (Bool × Bool)) : Type)) → Option (Option (Bool × Bool)) := fun f ↦ f input
  have e := congrArg eval (congrArg Algebra.Hom.f s.id)
  change (emHomDegree diag 1).f preimage = input at e
  have read : ∀ x : Option (Option Bool),
      (emHomDegree diag 1).f x = x.map (Option.map fun b ↦ (b, b)) := by
    rw [nativeDegree]
    intro x
    rfl
  have missing (z : Option (Option Bool)) :
      z.map (Option.map fun b ↦ (b, b)) ≠ some (some (false, true)) := by
    rcases z with _ | _ | b
    · decide
    · decide
    · cases b <;> decide
  exact missing preimage ((read preimage).symm.trans e)

example (s : SplitMono (emHomDegree disj 1)) : False := by
  let x : Option (Option (Bool × Bool)) := some (some (false, true))
  let y : Option (Option (Bool × Bool)) := some (some (true, false))
  have read : ∀ z : Option (Option (Bool × Bool)),
      (emHomDegree disj 1).f z = z.map (Option.map fun b ↦ b.1 || b.2) := by
    rw [nativeDegree]
    intro z
    rfl
  have mapped : x.map (Option.map fun b ↦ b.1 || b.2) =
      y.map (Option.map fun b ↦ b.1 || b.2) := rfl
  have collision : (emHomDegree disj 1).f x = (emHomDegree disj 1).f y :=
    (read x).trans (mapped.trans (read y).symm)
  let eval (z : Option (Option (Bool × Bool))) :
      ((Option (Option (Bool × Bool)) : Type) ⟶ (Option (Option (Bool × Bool)) : Type)) →
      Option (Option (Bool × Bool)) := fun f ↦ f z
  have hx := congrArg (eval x) (congrArg Algebra.Hom.f s.id)
  have hy := congrArg (eval y) (congrArg Algebra.Hom.f s.id)
  change s.retraction.f ((emHomDegree disj 1).f x) = x at hx
  change s.retraction.f ((emHomDegree disj 1).f y) = y at hy
  have same := hx.symm.trans ((congrArg
    (fun z : Option (Option Bool) ↦ s.retraction.f z) collision).trans hy)
  exact (by decide : x ≠ y) same

example : IsSplitEpi (emHomDegree disj 2) :=
  (isSplitEpi_emHomDegree_iff disj 2).mpr (IsSplitEpi.mk' disjCarrierSection)

example : IsSplitMono (emHomDegree diag 2) :=
  (isSplitMono_emHomDegree_iff diag 2).mpr (IsSplitMono.mk' diagCarrierRetraction)

end BarMorphismDegreeSplitDetectionTests
