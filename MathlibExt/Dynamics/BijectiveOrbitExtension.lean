/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Equiv.Basic

/-!
# Adjoining backward iterates to an injective self-map

A pair `(x, n)` denotes the formal state obtained by moving `n` steps
backward from `x`. Cross-iteration equality identifies different names for
the same state. Injectivity gives transitivity of this relation, and shifting
the backward index inverts the action induced by the original map. Every
semiconjugacy into an invertible system extends uniquely, by applying the
inverse of the target map the specified number of times.
-/

public section

namespace Function

variable {X Y : Type*}

private theorem orbit_iterate_swap (f : X → X) (n m : ℕ) (x : X) :
    f^[n] (f^[m] x) = f^[m] (f^[n] x) := by
  rw [← iterate_add_apply f n m x, ← iterate_add_apply f m n x, Nat.add_comm n m]

/-- Cross-iteration equality of formal backward iterates. -/
@[expose] def bijectiveOrbitSetoid (f : X → X) (inj : Injective f) : Setoid (X × ℕ) where
  r a b := f^[b.2] a.1 = f^[a.2] b.1
  iseqv := by
    refine ⟨fun _ ↦ rfl, fun h ↦ h.symm, ?_⟩
    rintro ⟨x, n⟩ ⟨y, m⟩ ⟨z, l⟩ h k
    change f^[m] x = f^[n] y at h
    change f^[l] y = f^[m] z at k
    change f^[l] x = f^[n] z
    apply inj.iterate m
    calc
      f^[m] (f^[l] x) = f^[l] (f^[m] x) := orbit_iterate_swap f m l x
      _ = f^[l] (f^[n] y) := congrArg (f^[l]) h
      _ = f^[n] (f^[l] y) := orbit_iterate_swap f l n y
      _ = f^[n] (f^[m] z) := congrArg (f^[n]) k
      _ = f^[m] (f^[n] z) := orbit_iterate_swap f n m z

/-- The state denoted by `n` formal backward steps from `x`. -/
@[expose] def bijectiveOrbitClass (f : X → X) (inj : Injective f) (x : X) (n : ℕ) :
    Quotient (bijectiveOrbitSetoid f inj) := Quotient.mk _ (x, n)

/-- Equality of formal names is exactly cross-iteration equality. -/
theorem bijectiveOrbitClass_eq_iff (f : X → X) (inj : Injective f) (x y : X) (n m : ℕ) :
    bijectiveOrbitClass f inj x n = bijectiveOrbitClass f inj y m ↔ f^[m] x = f^[n] y :=
  ⟨fun h ↦ @Quotient.exact _ (bijectiveOrbitSetoid f inj) (x, n) (y, m) h,
    fun h ↦ @Quotient.sound _ (bijectiveOrbitSetoid f inj) (x, n) (y, m) h⟩

private theorem orbit_step_commute (f : X → X) (n : ℕ) (x : X) :
    f^[n] (f x) = f (f^[n] x) :=
  (iterate_succ_apply f n x).symm.trans (iterate_succ_apply' f n x)

/-- Advance by applying `f`; move backward by incrementing the formal index. -/
@[expose] def bijectiveOrbitEquiv (f : X → X) (inj : Injective f) :
    Quotient (bijectiveOrbitSetoid f inj) ≃ Quotient (bijectiveOrbitSetoid f inj) where
  toFun := Quotient.lift (fun a ↦ bijectiveOrbitClass f inj (f a.1) a.2) (by
    intro a b h
    apply (bijectiveOrbitClass_eq_iff f inj _ _ _ _).mpr
    change f^[b.2] a.1 = f^[a.2] b.1 at h
    rw [orbit_step_commute, orbit_step_commute, h])
  invFun := Quotient.lift (fun a ↦ bijectiveOrbitClass f inj a.1 (a.2 + 1)) (by
    intro a b h
    apply (bijectiveOrbitClass_eq_iff f inj _ _ _ _).mpr
    change f^[b.2] a.1 = f^[a.2] b.1 at h
    rw [iterate_succ_apply', iterate_succ_apply', h])
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨x, n⟩
    exact (bijectiveOrbitClass_eq_iff f inj (f x) x (n + 1) n).mpr
      (iterate_succ_apply f n x).symm
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨x, n⟩
    exact (bijectiveOrbitClass_eq_iff f inj (f x) x (n + 1) n).mpr
      (iterate_succ_apply f n x).symm

/-- Index zero embeds the original state space without identifying any points. -/
theorem bijectiveOrbitClass_zero_injective (f : X → X) (inj : Injective f) :
    Injective (fun x ↦ bijectiveOrbitClass f inj x 0) :=
  fun _ _ h ↦ (bijectiveOrbitClass_eq_iff f inj _ _ 0 0).mp h

/-- The embedding sends an original step to the same step in the extension. -/
theorem bijectiveOrbitClass_zero_semiconj (f : X → X) (inj : Injective f) :
    Semiconj (fun x ↦ bijectiveOrbitClass f inj x 0) f (bijectiveOrbitEquiv f inj) :=
  fun _ ↦ rfl

private theorem iterate_apply_iterate_symm (e : Y ≃ Y) (n : ℕ) (y : Y) :
    (e : Y → Y)^[n] ((e.symm : Y → Y)^[n] y) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' (e.symm : Y → Y), iterate_succ_apply (e : Y → Y), e.apply_symm_apply]
    exact ih

/-- A semiconjugacy into an equivalence extends uniquely to all formal backward iterates. -/
theorem existsUnique_bijectiveOrbitFactor (f : X → X) (inj : Injective f) (e : Y ≃ Y)
    (k : X → Y) (comm : Semiconj k f e) :
    ∃ d : Quotient (bijectiveOrbitSetoid f inj) → Y,
      (∀ x, d (bijectiveOrbitClass f inj x 0) = k x) ∧ Semiconj d (bijectiveOrbitEquiv f inj) e ∧
      ∀ t : Quotient (bijectiveOrbitSetoid f inj) → Y,
        (∀ x, t (bijectiveOrbitClass f inj x 0) = k x) →
          Semiconj t (bijectiveOrbitEquiv f inj) e → t = d := by
  let d : Quotient (bijectiveOrbitSetoid f inj) → Y :=
    Quotient.lift (fun a ↦ (e.symm : Y → Y)^[a.2] (k a.1)) (by
      rintro ⟨x, n⟩ ⟨y, m⟩ h
      change f^[m] x = f^[n] y at h
      change (e.symm : Y → Y)^[n] (k x) = (e.symm : Y → Y)^[m] (k y)
      apply e.injective.iterate (m + n)
      calc
        (e : Y → Y)^[m + n] ((e.symm : Y → Y)^[n] (k x)) = (e : Y → Y)^[m] (k x) := by
          rw [iterate_add_apply, iterate_apply_iterate_symm]
        _ = (e : Y → Y)^[n] (k y) :=
          ((comm.iterate_right m) x).symm.trans ((congrArg k h).trans ((comm.iterate_right n) y))
        _ = (e : Y → Y)^[m + n] ((e.symm : Y → Y)^[m] (k y)) := by
          rw [Nat.add_comm m n, iterate_add_apply, iterate_apply_iterate_symm])
  let E := bijectiveOrbitEquiv f inj
  have retreats (q : Quotient (bijectiveOrbitSetoid f inj)) : d (E.symm q) = e.symm (d q) := by
    refine Quotient.inductionOn q ?_
    rintro ⟨x, n⟩
    exact iterate_succ_apply' (e.symm : Y → Y) n (k x)
  refine ⟨d, fun _ ↦ rfl, ?_, ?_⟩
  · intro q
    have h := congrArg e (retreats (E q))
    simpa only [E.symm_apply_apply, e.apply_symm_apply] using h.symm
  · intro t ht htComm
    have tRetreats (q : Quotient (bijectiveOrbitSetoid f inj)) :
        t (E.symm q) = e.symm (t q) := by
      have h := congrArg e.symm (htComm (E.symm q))
      change e.symm (t (E (E.symm q))) = e.symm (e (t (E.symm q))) at h
      simpa only [E.apply_symm_apply, e.symm_apply_apply] using h.symm
    funext q
    refine Quotient.inductionOn q ?_
    rintro ⟨x, n⟩
    change t (bijectiveOrbitClass f inj x n) = d (bijectiveOrbitClass f inj x n)
    induction n with
    | zero => exact ht x
    | succ n ih =>
      change t (E.symm (bijectiveOrbitClass f inj x n)) =
        d (E.symm (bijectiveOrbitClass f inj x n))
      rw [tRetreats, retreats, ih]

end Function
