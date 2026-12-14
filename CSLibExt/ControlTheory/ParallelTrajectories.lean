/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Parallel composition of deterministic trajectories

Two independent systems can run on the same time index with paired states and paired inputs.
Their parallel trajectory is the pointwise pair of the two component trajectories. In particular,
a pair of endpoints is attainable at a given time exactly when each endpoint is attainable at
that time using its own input stream.
-/

@[expose] public section

namespace ControlTheory

variable {X U Y V P Q : Type*}

/-- Run both updates at each time, with each system reading its own input coordinate. -/
def parallelSystem (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) : Cslib.FLTS (X × Y) (U × V) :=
  ⟨fun x u => (S.tr x.1 u.1, T.tr x.2 u.2)⟩

/-- A parallel update does not mix states or inputs between the components. -/
theorem parallelSystem_tr (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) (x : X × Y) (u : U × V) :
    (parallelSystem S T).tr x u = (S.tr x.1 u.1, T.tr x.2 u.2) := rfl

/-- A parallel trajectory is the pointwise pair of the trajectories under the projected
input streams. Both component trajectories use the same time index. -/
theorem trajectory_parallelSystem (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V)
    (x : X × Y) (input : ℕ → U × V) :
    trajectory (parallelSystem S T) x input = fun n =>
      (trajectory S x.1 (Prod.fst ∘ input) n, trajectory T x.2 (Prod.snd ∘ input) n) := by
  symm
  apply eq_trajectory_of_recurrence (parallelSystem S T) x input
  · simp only [trajectory_zero]
  · intro n
    simp only [trajectory_succ, parallelSystem_tr, Function.comp_apply]

/-- Reading separate observations of a parallel run recovers the two observation streams. -/
theorem observations_parallelSystem (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V)
    (observeS : X → P) (observeT : Y → Q) (x : X × Y) (input : ℕ → U × V) :
    observations (parallelSystem S T) (fun p => (observeS p.1, observeT p.2)) x input =
      fun n => (observations S observeS x.1 (Prod.fst ∘ input) n,
        observations T observeT x.2 (Prod.snd ∘ input) n) := by
  funext n
  simp only [observations_apply, trajectory_parallelSystem]

/-- Endpoints achievable at the same time by independent total streams are achievable
together. This does not say that a single common input can achieve both endpoints. -/
theorem exists_trajectory_parallelSystem_eq_iff (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V)
    (x y : X × Y) (n : ℕ) :
    (∃ input : ℕ → U × V, trajectory (parallelSystem S T) x input n = y) ↔
      (∃ input : ℕ → U, trajectory S x.1 input n = y.1) ∧
        (∃ input : ℕ → V, trajectory T x.2 input n = y.2) := by
  constructor
  · rintro ⟨input, h⟩
    have hp := (congrFun (trajectory_parallelSystem S T x input) n).symm.trans h
    exact ⟨⟨Prod.fst ∘ input, congrArg Prod.fst hp⟩,
      ⟨Prod.snd ∘ input, congrArg Prod.snd hp⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    use fun k => (u k, v k)
    exact (congrFun (trajectory_parallelSystem S T x (fun k => (u k, v k))) n).trans
      (Prod.ext hu hv)

end ControlTheory
