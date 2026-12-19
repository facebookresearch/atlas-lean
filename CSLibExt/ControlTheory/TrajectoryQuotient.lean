/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Quotients of discrete-time trajectories

A state equivalence admits quotient updates exactly when every input respects it. In that
case, projecting a trajectory to state classes agrees with running the quotient system
on the same input stream. Observations that agree on equivalent states also descend.
-/

@[expose] public section

namespace ControlTheory

variable {X U O : Type*}

/-- Equivalent states have equivalent successors under any common input. -/
def IsUpdateCongruence (S : Cslib.FLTS X U) (s : Setoid X) : Prop :=
  ∀ ⦃x y⦄, s.r x y → ∀ u, s.r (S.tr x u) (S.tr y u)

/-- Apply each update to a representative; update congruence makes the class independent
of that representative. -/
def quotientSystem (S : Cslib.FLTS X U) (s : Setoid X) (h : IsUpdateCongruence S s) :
    Cslib.FLTS (Quotient s) U :=
  ⟨fun q u => Quotient.liftOn q (fun x => Quotient.mk s (S.tr x u))
    (fun x y hxy => @Quotient.sound X s (S.tr x u) (S.tr y u) (h hxy u))⟩

/-- The quotient update commutes with projection of a concrete state. -/
@[simp] theorem quotientSystem_tr_mk (S : Cslib.FLTS X U) (s : Setoid X)
    (h : IsUpdateCongruence S s) (x : X) (u : U) :
    (quotientSystem S s h).tr (Quotient.mk s x) u = Quotient.mk s (S.tr x u) := rfl

/-- A quotient update commuting with the projection exists exactly when updates respect
the state equivalence. -/
theorem exists_quotientSystem_iff (S : Cslib.FLTS X U) (s : Setoid X) :
    (∃ T : Cslib.FLTS (Quotient s) U,
      ∀ x u, T.tr (Quotient.mk s x) u = Quotient.mk s (S.tr x u)) ↔
        IsUpdateCongruence S s := by
  constructor
  · rintro ⟨T, hT⟩ x y hxy u
    have hq : Quotient.mk s x = Quotient.mk s y := @Quotient.sound X s x y hxy
    apply @Quotient.exact X s
    exact (hT x u).symm.trans ((congrArg (fun q => T.tr q u) hq).trans (hT y u))
  · intro h
    exact ⟨quotientSystem S s h, quotientSystem_tr_mk S s h⟩

/-- Commutation determines the quotient update on every class. -/
theorem quotientSystem_tr_unique (S : Cslib.FLTS X U) (s : Setoid X)
    (h : IsUpdateCongruence S s) (T : Cslib.FLTS (Quotient s) U)
    (hT : ∀ x u, T.tr (Quotient.mk s x) u = Quotient.mk s (S.tr x u))
    (q : Quotient s) (u : U) : T.tr q u = (quotientSystem S s h).tr q u :=
  Quotient.inductionOn q fun x => hT x u

/-- Running directly on classes gives the pointwise projection of the concrete trajectory. -/
theorem trajectory_quotientSystem (S : Cslib.FLTS X U) (s : Setoid X)
    (h : IsUpdateCongruence S s) (x : X) (input : ℕ → U) :
    trajectory (quotientSystem S s h) (Quotient.mk s x) input =
      fun n => Quotient.mk s (trajectory S x input n) := by
  symm
  apply eq_trajectory_of_recurrence
  · simp only [trajectory_zero]
  · intro n
    rw [trajectory_succ]
    rfl

/-- Equivalent starts stay equivalent under the same input stream. -/
theorem IsUpdateCongruence.trajectory_related {S : Cslib.FLTS X U} {s : Setoid X}
    (h : IsUpdateCongruence S s) {x y : X} (hxy : s.r x y) (input : ℕ → U) (n : ℕ) :
    s.r (trajectory S x input n) (trajectory S y input n) := by
  apply @Quotient.exact X s
  rw [← congrFun (trajectory_quotientSystem S s h x input) n,
    ← congrFun (trajectory_quotientSystem S s h y input) n, @Quotient.sound X s x y hxy]

/-- An observation constant on equivalence classes can be evaluated directly on classes. -/
def quotientObserve (s : Setoid X) (observe : X → O)
    (h : ∀ ⦃x y⦄, s.r x y → observe x = observe y) : Quotient s → O :=
  Quotient.lift observe fun _ _ hxy => h hxy

/-- A descended observation gives exactly the same output stream on the quotient. -/
theorem observations_quotientSystem (S : Cslib.FLTS X U) (s : Setoid X)
    (h : IsUpdateCongruence S s) (observe : X → O)
    (ho : ∀ ⦃x y⦄, s.r x y → observe x = observe y) (x : X) (input : ℕ → U) :
    observations (quotientSystem S s h) (quotientObserve s observe ho) (Quotient.mk s x) input =
      observations S observe x input := by
  funext n
  rw [observations_apply, observations_apply, congrFun (trajectory_quotientSystem S s h x input) n]
  rfl

end ControlTheory
