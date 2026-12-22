/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Topology.Compactness.Compact

/-!
# Continuity of input-driven trajectories

Joint continuity of the update in state and input gives continuity of the trajectory
as a map from a starting state and input stream to a state stream, with product
topologies on streams. Closed state constraints at each time define a closed set
of feasible pairs. This set is compact when both carrier spaces are compact.
-/

@[expose] public section

namespace ControlTheory

variable {X U Y : Type*} [TopologicalSpace X] [TopologicalSpace U]

/-- Each state at a fixed time depends continuously on the starting state and input stream. -/
theorem continuous_trajectory_at (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2)) (n : ℕ) :
    Continuous (fun p : X × (ℕ → U) => trajectory S p.1 p.2 n) := by
  induction n with
  | zero => simpa only [trajectory_zero] using
      (continuous_fst : Continuous (fun p : X × (ℕ → U) => p.1))
  | succ n ih =>
    simp only [trajectory_succ]
    exact step.comp (ih.prodMk ((continuous_apply n).comp continuous_snd))

/-- The whole trajectory map is continuous for the product topologies on streams. -/
theorem continuous_trajectory (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2)) :
    Continuous (fun p : X × (ℕ → U) => trajectory S p.1 p.2) :=
  continuous_pi fun n => continuous_trajectory_at S step n

/-- Continuously observing each state gives a continuous map into observation streams. -/
theorem continuous_observations [TopologicalSpace Y] (S : Cslib.FLTS X U) (observe : X → Y)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2)) (sensor : Continuous observe) :
    Continuous (fun p : X × (ℕ → U) => observations S observe p.1 p.2) := by
  refine continuous_pi fun n => ?_
  simp only [observations_apply]
  exact sensor.comp (continuous_trajectory_at S step n)

/-- Imposing a closed state constraint at every time gives a closed set of initial-state
and input-stream pairs. The constraint at time zero includes the initial state. -/
theorem isClosed_safeTrajectoryPairs (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2))
    (safe : ℕ → Set X) (closed : ∀ n, IsClosed (safe n)) :
    IsClosed {p : X × (ℕ → U) | ∀ n, trajectory S p.1 p.2 n ∈ safe n} := by
  have asInter : {p : X × (ℕ → U) | ∀ n, trajectory S p.1 p.2 n ∈ safe n} =
      ⋂ n, (fun p : X × (ℕ → U) => trajectory S p.1 p.2 n) ⁻¹' safe n := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [asInter]
  exact isClosed_iInter fun n => (closed n).preimage (continuous_trajectory_at S step n)

/-- Compact state and input spaces give a compact set of safe starting states and input
streams. The assertion is compactness, not nonemptiness. -/
theorem isCompact_safeTrajectoryPairs [CompactSpace X] [CompactSpace U] (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2))
    (safe : ℕ → Set X) (closed : ∀ n, IsClosed (safe n)) :
    IsCompact {p : X × (ℕ → U) | ∀ n, trajectory S p.1 p.2 n ∈ safe n} :=
  (isClosed_safeTrajectoryPairs S step safe closed).isCompact

end ControlTheory
