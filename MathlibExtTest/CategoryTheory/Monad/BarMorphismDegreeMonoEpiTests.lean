/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarMorphismDegreeMonoEpi
import Mathlib.CategoryTheory.Monad.Types

/-! Pointed option algebras give a degree-one monomorphism that is not epic and an
epimorphism that is not monic. The monad of inhabitedness exhibits the exceptional
epic map from the empty algebra. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite

namespace BarMorphismDegreeMonoEpiTests

private theorem nativeDegree {T : Monad Type} {X Y : T.Algebra} (f : X ⟶ Y) (n : ℕ) :
    emHomDegree f n = T.free.map ((monadPow T n).map f.f) := by
  change ((emHom f).left.app (op (SimplexCategory.mk n))).app (Discrete.mk PUnit.unit) = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change T.free.map ((monadPow T n).map f.f) ≫ 𝟙 _ = _
  exact Category.comp_id _

private abbrev T : Monad Type := ofTypeMonad Option

private def pointed (X : Type) (base : X) : T.Algebra where
  A := X
  a := ↾fun x ↦ x.getD base
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | _ | y <;> rfl

private abbrev B := pointed Bool false
private abbrev P := pointed (Bool × Bool) (false, false)

private def insert : B ⟶ P where
  f := ↾fun x ↦ (x, false)
  h := by ext x; cases x <;> rfl

private def project : P ⟶ B where
  f := ↾Prod.fst
  h := by ext x; cases x <;> rfl

private theorem readInsert : ∀ x : Option (Option Bool),
    (emHomDegree insert 1).f x = x.map (Option.map fun b ↦ (b, false)) := by
  rw [nativeDegree]
  intro x
  rcases x with _ | _ | b <;> rfl

private theorem readProject : ∀ x : Option (Option (Bool × Bool)),
    (emHomDegree project 1).f x = x.map (Option.map Prod.fst) := by
  rw [nativeDegree]
  intro x
  rcases x with _ | _ | b <;> rfl

example : (emHomDegree insert 1).f (some (some true)) =
    (some (some (true, false)) : Option (Option (Bool × Bool))) := readInsert (some (some true))

example : (emHomDegree project 1).f (some (some (true, true))) =
    (some (some true) : Option (Option Bool)) := readProject (some (some (true, true)))

private theorem degreeOneComposite :
    emHomDegree insert 1 ≫ emHomDegree project 1 = 𝟙 _ := by
  apply Algebra.Hom.ext
  ext x
  change (emHomDegree project 1).f ((emHomDegree insert 1).f x) = x
  exact (readProject _).trans ((congrArg (Option.map (Option.map Prod.fst)) (readInsert x)).trans
    (by rcases x with _ | _ | b <;> rfl))

example : Mono (emHomDegree insert 1) := by
  let _ := IsSplitMono.mk' ⟨emHomDegree project 1, degreeOneComposite⟩
  infer_instance

example : Epi (emHomDegree project 1) := by
  let _ := IsSplitEpi.mk' ⟨emHomDegree insert 1, degreeOneComposite⟩
  infer_instance

private def probe (p : Bool × Bool) :=
  T.free.map ((↾fun _ : PUnit ↦ some p) : (PUnit : Type) ⟶ (Option (Bool × Bool) : Type))

example : ¬ Mono (emHomDegree project 1) := by
  intro h
  let _ := h
  have eq : probe (true, true) ≫ emHomDegree project 1 =
      probe (true, false) ≫ emHomDegree project 1 := by
    apply Algebra.Hom.ext
    ext x
    change (emHomDegree project 1).f (Option.map (fun _ : PUnit ↦ some (true, true)) x) =
      (emHomDegree project 1).f (Option.map (fun _ : PUnit ↦ some (true, false)) x)
    exact (readProject _).trans ((by cases x <;> rfl :
      (Option.map (fun _ : PUnit ↦ some (true, true)) x).map (Option.map Prod.fst) =
        (Option.map (fun _ : PUnit ↦ some (true, false)) x).map (Option.map Prod.fst)).trans
      (readProject _).symm)
  have e := (cancel_mono (emHomDegree project 1)).mp eq
  let read : ((Option PUnit : Type) ⟶ (Option (Option (Bool × Bool)) : Type)) →
      Option (Option (Bool × Bool)) := fun f ↦ f (some PUnit.unit)
  have impossible := congrArg read (congrArg Algebra.Hom.f e)
  exact (by decide : (some (some (true, true)) : Option (Option (Bool × Bool))) ≠
    some (some (true, false))) impossible

private def observe (f : Option (Bool × Bool) → Bool) :=
  T.free.map ((↾f) : (Option (Bool × Bool) : Type) ⟶ (Bool : Type))

private def secondBit : Option (Bool × Bool) → Bool
  | none => false
  | some x => x.2

example : ¬ Epi (emHomDegree insert 1) := by
  intro h
  let _ := h
  have eq : emHomDegree insert 1 ≫ observe secondBit =
      emHomDegree insert 1 ≫ observe (fun _ ↦ false) := by
    apply Algebra.Hom.ext
    ext x
    change ((emHomDegree insert 1).f x : Option (Option (Bool × Bool))).map secondBit =
      ((emHomDegree insert 1).f x : Option (Option (Bool × Bool))).map (fun _ ↦ false)
    have hl := congrArg (Option.map secondBit) (readInsert x)
    have hr := congrArg (Option.map (fun _ : Option (Bool × Bool) ↦ false)) (readInsert x)
    exact hl.trans ((by rcases x with _ | _ | b <;> rfl :
      ((Option.map fun b : Bool ↦ (b, false)) <$> x).map secondBit =
        ((Option.map fun b : Bool ↦ (b, false)) <$> x).map (fun _ ↦ false)).trans hr.symm)
  have e := (cancel_epi (emHomDegree insert 1)).mp eq
  let read : ((Option (Option (Bool × Bool)) : Type) ⟶ (Option Bool : Type)) → Option Bool :=
    fun f ↦ f (some (some (false, true)))
  exact (by decide : (some true : Option Bool) ≠ some false)
    (congrArg read (congrArg Algebra.Hom.f e))

/-- The type of proofs that `X` has an element, lifted to `Type`. -/
private abbrev HasPoint (X : Type) := PLift (Nonempty X)

private def squashMonad : Monad Type where
  toFunctor := {
    obj := HasPoint
    map := fun f ↦ ↾fun x ↦ ⟨x.down.map f⟩
    map_id := by intro X; ext x; exact Subsingleton.elim _ _
    map_comp := by intro X Y Z f g; ext x; exact Subsingleton.elim _ _ }
  η := {
    app := fun X ↦ ↾fun x : X ↦ ⟨⟨x⟩⟩
    naturality := by intro X Y f; ext x; exact Subsingleton.elim _ _ }
  μ := {
    app := fun X ↦ ↾fun x : HasPoint (HasPoint X) ↦ ⟨x.down.elim PLift.down⟩
    naturality := by intro X Y f; ext x; exact Subsingleton.elim _ _ }
  assoc := by intro X; ext x; exact Subsingleton.elim _ _
  left_unit := by intro X; ext x; exact Subsingleton.elim _ _
  right_unit := by intro X; ext x; exact Subsingleton.elim _ _

private def emptyAlg : squashMonad.Algebra where
  A := Empty
  a := ↾fun x : HasPoint Empty ↦ False.elim (x.down.elim fun y ↦ y.elim)
  unit := by ext x; exact x.elim
  assoc := by ext x; exact Subsingleton.elim _ _

private def unitAlg : squashMonad.Algebra := squashMonad.free.obj PUnit

private def emptyToUnit : emptyAlg ⟶ unitAlg where
  f := ↾fun x : Empty ↦ x.elim
  h := by
    ext x
    change HasPoint Empty at x
    exact False.elim (x.down.elim fun e ↦ e.elim)

example : ¬ Function.Surjective emptyToUnit.f := by
  intro h
  obtain ⟨x, _⟩ := h (⟨⟨PUnit.unit⟩⟩ : HasPoint PUnit)
  exact Empty.elim x

example : ¬ Function.Surjective (emHomDegree emptyToUnit 1).f := by
  intro h
  let generator : HasPoint (HasPoint (HasPoint PUnit)) := ⟨⟨⟨⟨⟨⟨PUnit.unit⟩⟩⟩⟩⟩⟩
  obtain ⟨x, _⟩ := h generator
  change HasPoint (HasPoint Empty) at x
  exact x.down.elim fun y ↦ y.down.elim fun z ↦ z.elim

private theorem squashCarrier (D : squashMonad.Algebra) : Subsingleton D.A :=
  ⟨fun x y ↦ by
    have e : squashMonad.η.app D.A x = squashMonad.η.app D.A y := by
      change (⟨⟨x⟩⟩ : HasPoint D.A) = ⟨⟨y⟩⟩
      exact Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom D.unit x).symm.trans
      ((congrArg (fun a : squashMonad.obj D.A ↦ D.a a) e).trans
        (ConcreteCategory.congr_hom D.unit y))⟩

example : Mono (emHomDegree emptyToUnit 1) := by
  refine ⟨fun {_} _ _ _ ↦ Algebra.Hom.ext ?_⟩
  ext x
  exact (squashCarrier _).elim _ _

example : Epi (emHomDegree emptyToUnit 1) := by
  refine ⟨fun {_} _ _ _ ↦ Algebra.Hom.ext ?_⟩
  ext x
  exact (squashCarrier _).elim _ _

example : Mono (emHomDegree insert 2) :=
  (mono_emHomDegree_iff_injective insert 2).2 (fun _ _ e ↦ congrArg Prod.fst e)

example : Epi (emHomDegree project 2) :=
  (epi_emHomDegree_iff_surjective_or_subsingleton project 2).2
    (Or.inl (fun b ↦ ⟨(b, false), rfl⟩))

end BarMorphismDegreeMonoEpiTests
