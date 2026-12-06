/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.DA.ToNA

/-!
# Input-driven discrete-time systems

An input-driven update `X × U → X` is the uncurried transition of a `Cslib.FLTS X U`.
For nondeterministic updates, `Cslib.LTS.image` gives the set of possible successors,
and `Cslib.LTS.OmegaExecution` requires each step to take a successor for its current input.
This module uses these same systems for trajectories from a supplied initial state,
optional observations and autonomous updates. No structure is required on the carrier types.

Background: S. M. LaValle, *Planning Algorithms*, §1.5.
-/

public section

namespace ControlTheory

variable {X U Y : Type*}

private def withStart (S : Cslib.FLTS X U) (x₀ : X) : Cslib.Automata.DA X U :=
  { S with start := x₀ }

/-- The infinite run of `S` started at `x₀`, consuming one input at each step. -/
def trajectory (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) : ℕ → X :=
  (withStart S x₀).run input

@[simp] theorem trajectory_zero (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) :
    trajectory S x₀ input 0 = x₀ := by
  rfl

/-- The successor state uses the input at the current time. -/
theorem trajectory_succ (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) (n : ℕ) :
    trajectory S x₀ input (n + 1) = S.tr (trajectory S x₀ input n) (input n) := by
  rfl

/-- For a fixed input stream, `x` starts at `x₀` and follows `S.toLTS` on that stream
if and only if `x = trajectory S x₀ input`. -/
theorem trajectory_iff (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) (x : ℕ → X) :
    (x 0 = x₀ ∧ S.toLTS.OmegaExecution x input) ↔ x = trajectory S x₀ input := by
  let a := withStart S x₀
  have h : a.toNA.Run input x ↔ x 0 = x₀ ∧ S.toLTS.OmegaExecution x input :=
    ⟨fun run ↦ ⟨Set.mem_singleton_iff.mp run.start, run.trans⟩,
      fun run ↦ ⟨Set.mem_singleton_iff.mpr run.1, run.2⟩⟩
  constructor
  · intro hx
    have hr : a.run input = (⟨x⟩ : Cslib.ωSequence X) :=
      (Cslib.Automata.DA.toNA_run (a := a)).mp (h.mpr hx)
    exact (congrArg Cslib.ωSequence.get hr).symm
  · rintro rfl
    apply h.mp
    exact (Cslib.Automata.DA.toNA_run (a := a)).mpr rfl

/-- The initial value and update recurrence uniquely determine the state stream. -/
theorem eq_trajectory_of_recurrence (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U)
    {x : ℕ → X} (h₀ : x 0 = x₀) (hstep : ∀ n, x (n + 1) = S.tr (x n) (input n)) :
    x = trajectory S x₀ input :=
  (trajectory_iff S x₀ input x).mp ⟨h₀, fun n ↦ Cslib.FLTS.toLTS_tr.mpr (hstep n).symm⟩

/-- Observations apply the separately supplied output map to the state stream. -/
def observations (S : Cslib.FLTS X U) (observe : X → Y) (x₀ : X) (input : ℕ → U) : ℕ → Y :=
  observe ∘ trajectory S x₀ input

theorem observations_apply (S : Cslib.FLTS X U) (observe : X → Y) (x₀ : X) (input : ℕ → U)
    (n : ℕ) : observations S observe x₀ input n = observe (trajectory S x₀ input n) := by
  rfl

/-- An autonomous system has a single possible input and applies `step` at each transition. -/
def autonomous (step : X → X) : Cslib.FLTS X Unit :=
  ⟨fun x _ ↦ step x⟩

@[simp] theorem autonomous_tr (step : X → X) (x : X) (input : Unit) :
    (autonomous step).tr x input = step x := by
  rfl

end ControlTheory
