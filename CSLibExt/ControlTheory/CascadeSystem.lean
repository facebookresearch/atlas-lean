/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Cascade composition of discrete-time systems

The current upstream state supplies the downstream input, while the external input updates
only the upstream state. Both updates use the states at the start of the step. The combined
run is therefore the upstream trajectory paired with the downstream trajectory driven by
its observations. Three stages associate after rebracketing the state product.
-/

@[expose] public section

namespace ControlTheory

variable {X Y Z U V W O : Type*}

/-- Feed a function of the current upstream state to the downstream update. -/
def cascadeSystem (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) (feed : X → V) :
    Cslib.FLTS (X × Y) U :=
  ⟨fun p u => (S.tr p.1 u, T.tr p.2 (feed p.1))⟩

/-- In particular, the second update reads the upstream state before the first update. -/
@[simp] theorem cascadeSystem_tr (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) (feed : X → V)
    (p : X × Y) (u : U) :
    (cascadeSystem S T feed).tr p u = (S.tr p.1 u, T.tr p.2 (feed p.1)) := rfl

/-- The downstream system consumes the upstream observation stream with no index shift. -/
theorem trajectory_cascadeSystem (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) (feed : X → V)
    (p : X × Y) (input : ℕ → U) : trajectory (cascadeSystem S T feed) p input =
      fun n => (trajectory S p.1 input n,
        trajectory T p.2 (observations S feed p.1 input) n) := by
  symm
  apply eq_trajectory_of_recurrence
  · rw [trajectory_zero, trajectory_zero]
  · intro n
    rw [trajectory_succ S, trajectory_succ T, observations_apply, cascadeSystem_tr]

/-- Reading only the downstream state gives the observations of the driven downstream run. -/
theorem observations_cascadeSystem_snd (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) (feed : X → V)
    (observe : Y → O) (p : X × Y) (input : ℕ → U) :
    observations (cascadeSystem S T feed) (observe ∘ Prod.snd) p input =
      observations T observe p.2 (observations S feed p.1 input) := by
  funext n
  rw [observations_apply, observations_apply,
    congrFun (trajectory_cascadeSystem S T feed p input) n]
  rfl

/-- The state rebracketing map intertwines the two three-stage cascade updates. -/
theorem cascadeSystem_assoc_tr (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V) (R : Cslib.FLTS Z W)
    (f : X → V) (g : Y → W) (p : (X × Y) × Z) (u : U) :
    (Equiv.prodAssoc X Y Z) ((cascadeSystem (cascadeSystem S T f) R (g ∘ Prod.snd)).tr p u) =
      (cascadeSystem S (cascadeSystem T R g) f).tr ((Equiv.prodAssoc X Y Z) p) u := rfl

/-- Rebracketing a three-stage cascade does not change its trajectory up to the same state
rebracketing at every time. -/
theorem trajectory_cascadeSystem_assoc (S : Cslib.FLTS X U) (T : Cslib.FLTS Y V)
    (R : Cslib.FLTS Z W) (f : X → V) (g : Y → W) (p : (X × Y) × Z) (input : ℕ → U) :
    (fun n => (Equiv.prodAssoc X Y Z)
      (trajectory (cascadeSystem (cascadeSystem S T f) R (g ∘ Prod.snd)) p input n)) =
        trajectory (cascadeSystem S (cascadeSystem T R g) f) ((Equiv.prodAssoc X Y Z) p) input := by
  apply eq_trajectory_of_recurrence
  · rw [trajectory_zero]
  · intro n
    rw [trajectory_succ]
    exact cascadeSystem_assoc_tr S T R f g _ _

end ControlTheory
