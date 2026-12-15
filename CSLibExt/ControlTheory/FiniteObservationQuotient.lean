/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Quotienting a deterministic system by its finite observations

Two states are identified when every finite input word gives the same final
observation. The empty word preserves the current reading, even when inputs
are uninhabited. The class system is a deterministic realization of the same
observations. Every surjective map preserving the original transitions and
readout has a unique surjective factor onto the class system.
-/

public section

namespace ControlTheory

variable {X Y U Z : Type*}

/-- Apply a finite list of inputs in order, from its head to its tail. -/
@[expose] def finiteWordState (S : Cslib.FLTS X U) (x : X) : List U → X
  | [] => x
  | u :: inputs => finiteWordState S (S.tr x u) inputs

/-- Agreement of final observations on every finite input word is an equivalence. -/
@[expose] def finiteObservationSetoid (S : Cslib.FLTS X U) (readout : X → Y) : Setoid X where
  r x y := ∀ word, readout (finiteWordState S x word) = readout (finiteWordState S y word)
  iseqv := ⟨fun _ _ ↦ rfl, fun h w ↦ (h w).symm, fun h k w ↦ (h w).trans (k w)⟩

/-- The states of the quotient remember only finite observation behavior. -/
@[expose] def FiniteObservationQuotient (S : Cslib.FLTS X U) (readout : X → Y) :=
  Quotient (finiteObservationSetoid S readout)

/-- The observation class of a state. -/
@[expose] def finiteObservationClass (S : Cslib.FLTS X U) (readout : X → Y) (x : X) :
    FiniteObservationQuotient S readout := Quotient.mk (finiteObservationSetoid S readout) x

/-- Equality of classes is exactly agreement of final observations on all words. -/
theorem finiteObservationClass_eq_iff (S : Cslib.FLTS X U) (readout : X → Y) (x y : X) :
    finiteObservationClass S readout x = finiteObservationClass S readout y ↔
    ∀ word, readout (finiteWordState S x word) = readout (finiteWordState S y word) :=
  ⟨fun h ↦ @Quotient.exact X (finiteObservationSetoid S readout) x y h,
    fun h ↦ @Quotient.sound X (finiteObservationSetoid S readout) x y h⟩

/-- Prefixing a word by the current input makes the next-state class well-defined. -/
@[expose] def finiteObservationSystem (S : Cslib.FLTS X U) (readout : X → Y) :
    Cslib.FLTS (FiniteObservationQuotient S readout) U :=
  ⟨fun q u ↦ Quotient.liftOn q (fun x ↦ finiteObservationClass S readout (S.tr x u))
    (fun x y h ↦ (finiteObservationClass_eq_iff S readout (S.tr x u) (S.tr y u)).mpr
      (fun w ↦ h (u :: w)))⟩

/-- The empty-word test makes the readout on classes well-defined. -/
@[expose] def finiteObservationReadout (S : Cslib.FLTS X U) (readout : X → Y)
    (q : FiniteObservationQuotient S readout) : Y :=
  Quotient.liftOn q readout (fun _ _ h ↦ h [])

/-- Updating a class means taking the class of the updated state. -/
theorem finiteObservationSystem_tr_class (S : Cslib.FLTS X U) (readout : X → Y) (x : X) (u : U) :
    (finiteObservationSystem S readout).tr (finiteObservationClass S readout x) u =
      finiteObservationClass S readout (S.tr x u) := rfl

/-- Reading a class gives the original reading. -/
theorem finiteObservationReadout_class (S : Cslib.FLTS X U) (readout : X → Y) (x : X) :
    finiteObservationReadout S readout (finiteObservationClass S readout x) = readout x := rfl

/-- Every observation class has a representative. -/
theorem finiteObservationClass_surjective (S : Cslib.FLTS X U) (readout : X → Y) :
    Function.Surjective (finiteObservationClass S readout) := by
  intro q
  exact Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- A transition-preserving map commutes with every finite-word update. -/
theorem finiteWordState_map (S : Cslib.FLTS X U) (T : Cslib.FLTS Z U) (f : X → Z)
    (comm : ∀ x u, f (S.tr x u) = T.tr (f x) u) (x : X) (inputs : List U) :
    f (finiteWordState S x inputs) = finiteWordState T (f x) inputs := by
  induction inputs generalizing x with
  | nil => rfl
  | cons u w ih =>
    change f (finiteWordState S (S.tr x u) w) = finiteWordState T (T.tr (f x) u) w
    rw [ih, comm]

/-- Any surjective map preserving transitions and observations factors uniquely
onto the finite-observation quotient, through a surjective map that also
preserves transitions and observations. -/
theorem existsUnique_finiteObservationFactor (S : Cslib.FLTS X U) (T : Cslib.FLTS Z U)
    (readout : X → Y) (middleReadout : Z → Y) (f : X → Z) (onto : Function.Surjective f)
    (comm : ∀ x u, f (S.tr x u) = T.tr (f x) u) (reads : ∀ x, middleReadout (f x) = readout x) :
    ∃ g : Z → FiniteObservationQuotient S readout,
      (∀ x, g (f x) = finiteObservationClass S readout x) ∧
      (∀ z u, g (T.tr z u) = (finiteObservationSystem S readout).tr (g z) u) ∧
      (∀ z, finiteObservationReadout S readout (g z) = middleReadout z) ∧
      Function.Surjective g ∧
      ∀ k : Z → FiniteObservationQuotient S readout,
        (∀ x, k (f x) = finiteObservationClass S readout x) → k = g := by
  let g (z : Z) := finiteObservationClass S readout (Classical.choose (onto z))
  have factors (x : X) : g (f x) = finiteObservationClass S readout x := by
    let rep := Classical.choose (onto (f x))
    have eq : f rep = f x := Classical.choose_spec (onto (f x))
    change finiteObservationClass S readout rep = finiteObservationClass S readout x
    apply (finiteObservationClass_eq_iff S readout _ _).mpr
    intro w
    rw [← reads (finiteWordState S rep w), ← reads (finiteWordState S x w),
      finiteWordState_map S T f comm, finiteWordState_map S T f comm, eq]
  refine ⟨g, factors, ?_, ?_, ?_, ?_⟩
  · intro z u
    obtain ⟨x, rfl⟩ := onto z
    rw [← comm, factors, factors, finiteObservationSystem_tr_class]
  · intro z
    obtain ⟨x, rfl⟩ := onto z
    rw [factors, finiteObservationReadout_class, reads]
  · intro q
    obtain ⟨x, rfl⟩ := finiteObservationClass_surjective S readout q
    exact ⟨f x, factors x⟩
  · intro k hk
    funext z
    obtain ⟨x, rfl⟩ := onto z
    exact (hk x).trans (factors x).symm

end ControlTheory
