/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Maps of input-driven trajectories

A state map and an input map that commute with each update transport an entire trajectory.
Mapping the initial state and each input suffices, even when the state map forgets information.
An observation of the target then agrees with its pullback along the state map.
-/

@[expose] public section

namespace ControlTheory

variable {X U Y V Z J O : Type*}

/-- A pair of maps compatible with the updates of two deterministic input-driven systems. -/
structure TrajectoryMap (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) where
  /-- Map a source state to a target state. -/
  state : X → Y
  /-- Translate a source input into a target input. -/
  input : U → V
  /-- Mapping an update gives the target update on the mapped state and input. -/
  map_tr : ∀ x u, state (S.tr x u) = T.tr (state x) (input u)

namespace TrajectoryMap

variable {S : Cslib.FLTS X U} {T : Cslib.FLTS Y V} {R : Cslib.FLTS Z J}

/-- Consecutive update-compatible maps compose in the same order on states and inputs. -/
def comp (g : TrajectoryMap T R) (f : TrajectoryMap S T) : TrajectoryMap S R where
  state := g.state ∘ f.state
  input := g.input ∘ f.input
  map_tr x u := (congrArg g.state (f.map_tr x u)).trans (g.map_tr (f.state x) (f.input u))

/-- The image of a trajectory is the target trajectory on the mapped initial state and
mapped input stream. No injectivity or surjectivity is required. -/
theorem map_trajectory (f : TrajectoryMap S T) (x : X) (stream : ℕ → U) :
    f.state ∘ trajectory S x stream = trajectory T (f.state x) (f.input ∘ stream) := by
  apply eq_trajectory_of_recurrence T (f.state x) (f.input ∘ stream)
  · simp only [Function.comp_apply, trajectory_zero]
  · intro n
    simpa only [Function.comp_apply, trajectory_succ] using
      f.map_tr (trajectory S x stream n) (stream n)

/-- Observing the mapped trajectory agrees with observing the original trajectory through
the pulled-back observation map. -/
theorem observations_eq (f : TrajectoryMap S T) (observe : Y → O) (x : X) (stream : ℕ → U) :
    observations S (observe ∘ f.state) x stream =
      observations T observe (f.state x) (f.input ∘ stream) := by
  funext n
  rw [observations_apply, observations_apply]
  exact congrArg observe (congrFun (f.map_trajectory x stream) n)

end TrajectoryMap

end ControlTheory
