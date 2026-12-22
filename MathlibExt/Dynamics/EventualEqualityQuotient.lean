/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate

/-!
# Making a self-map injective by quotienting eventual equality

Identify two points if their images agree after the same number of iterations.
The induced map on classes is injective: an equality after advancing both
classes can be witnessed by one further step from the original points. This is
the least equivalence that is stable under the map and permits cancellation of
a common step. Every semiconjugacy into an injective map therefore descends
uniquely. The construction does not make the induced map surjective in general.
-/

public section

namespace Function

variable {X Y : Type*}

/-- Two points agree at some common iterate. The witnesses are not independent times. -/
@[expose] def EventuallyIterateEq (f : X → X) (x y : X) : Prop := ∃ n : ℕ, f^[n] x = f^[n] y

/-- Agreement persists after applying any further number of steps. -/
theorem EventuallyIterateEq.extend {f : X → X} {x y : X} {n : ℕ}
    (h : f^[n] x = f^[n] y) (m : ℕ) : f^[m + n] x = f^[m + n] y := by
  rw [iterate_add_apply, iterate_add_apply, h]

/-- Common-iterate equality is an equivalence; two witnesses can be extended to their sum. -/
@[expose] def eventualEqualitySetoid (f : X → X) : Setoid X where
  r := EventuallyIterateEq f
  iseqv := by
    refine ⟨fun _ ↦ ⟨0, rfl⟩, ?_, ?_⟩
    · rintro _ _ ⟨n, eq⟩
      exact ⟨n, eq.symm⟩
    · rintro _ _ _ ⟨n, h⟩ ⟨m, k⟩
      refine ⟨m + n, (EventuallyIterateEq.extend h m).trans ?_⟩
      rw [Nat.add_comm m n]
      exact EventuallyIterateEq.extend k n

/-- A common update preserves and reflects eventual equality. -/
theorem eventuallyIterateEq_step_iff (f : X → X) {x y : X} :
    EventuallyIterateEq f (f x) (f y) ↔ EventuallyIterateEq f x y := by
  constructor
  · rintro ⟨n, eq⟩
    exact ⟨n + 1, by rw [iterate_succ_apply, iterate_succ_apply, eq]⟩
  · rintro ⟨n, eq⟩
    refine ⟨n, ?_⟩
    rw [← iterate_succ_apply f n x, ← iterate_succ_apply f n y,
      iterate_succ_apply' f n x, iterate_succ_apply' f n y, eq]

/-- Every equivalence allowing cancellation of a common step contains eventual equality. -/
theorem eventualEqualitySetoid_le (f : X → X) (Q : Setoid X)
    (cancel : ∀ x y, Q.r (f x) (f y) → Q.r x y) {x y : X}
    (h : (eventualEqualitySetoid f).r x y) : Q.r x y := by
  obtain ⟨n, eq⟩ := h
  induction n generalizing x y with
  | zero =>
    change x = y at eq
    subst y
    exact Q.iseqv.refl x
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply] at eq
    exact cancel x y (ih eq)

/-- The class of a point under common-iterate equality. -/
@[expose] def eventualEqualityClass (f : X → X) (x : X) : Quotient (eventualEqualitySetoid f) :=
  Quotient.mk _ x

/-- Equality in the quotient is exactly equality at a common iterate. -/
theorem eventualEqualityClass_eq_iff (f : X → X) (x y : X) :
    eventualEqualityClass f x = eventualEqualityClass f y ↔ EventuallyIterateEq f x y :=
  ⟨fun h ↦ @Quotient.exact X (eventualEqualitySetoid f) x y h,
    fun h ↦ @Quotient.sound X (eventualEqualitySetoid f) x y h⟩

/-- The induced self-map on eventual equality classes. -/
@[expose] def eventualEqualityMap (f : X → X) :
    Quotient (eventualEqualitySetoid f) → Quotient (eventualEqualitySetoid f) :=
  Quotient.lift (fun x ↦ eventualEqualityClass f (f x)) (fun x y eq ↦
    (eventualEqualityClass_eq_iff f (f x) (f y)).mpr ((eventuallyIterateEq_step_iff f).mpr eq))

/-- The class projection semiconjugates the original map to the induced map. -/
theorem eventualEqualityClass_semiconj (f : X → X) :
    Semiconj (eventualEqualityClass f) f (eventualEqualityMap f) := fun _ ↦ rfl

/-- The induced map is injective even when the original map is not. -/
theorem eventualEqualityMap_injective (f : X → X) : Injective (eventualEqualityMap f) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y eq
  exact (eventualEqualityClass_eq_iff f x y).mpr
    ((eventuallyIterateEq_step_iff f).mp ((eventualEqualityClass_eq_iff f (f x) (f y)).mp eq))

/-- Every semiconjugacy into an injective self-map descends uniquely through the quotient. -/
theorem existsUnique_eventualEqualityFactor (f : X → X) (g : Y → Y) (k : X → Y)
    (comm : Semiconj k f g) (inj : Injective g) :
    ∃ d : Quotient (eventualEqualitySetoid f) → Y,
      (∀ x, d (eventualEqualityClass f x) = k x) ∧ Semiconj d (eventualEqualityMap f) g ∧
      ∀ e : Quotient (eventualEqualitySetoid f) → Y,
        (∀ x, e (eventualEqualityClass f x) = k x) → e = d := by
  let Q : Setoid X := ⟨fun x y ↦ k x = k y,
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h j ↦ h.trans j⟩⟩
  have cancel (x y : X) (h : Q.r (f x) (f y)) : Q.r x y :=
    inj ((comm x).symm.trans (h.trans (comm y)))
  let d := Quotient.lift k (fun _ _ eq ↦ eventualEqualitySetoid_le f Q cancel eq)
  refine ⟨d, fun _ ↦ rfl, ?_, ?_⟩
  · intro q
    exact Quotient.inductionOn q comm
  · intro e eq
    funext q
    exact Quotient.inductionOn q eq

end Function
