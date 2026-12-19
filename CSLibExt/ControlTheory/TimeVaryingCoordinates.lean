/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Discrete-time trajectories in time-dependent state coordinates

When the state coordinates change with time, an update must decode in the current
coordinates and encode in the next ones. This preserves the recurrence in both directions,
without changing the inputs. For an input-driven system, the existing trajectory therefore
also determines the unique run in the moving coordinates.
-/

@[expose] public section

namespace ControlTheory

variable {X Y Z U : Type*}

/-- Decode with the coordinates at time `n`, take one step, and encode at time `n + 1`. -/
def movingCoordinatesUpdate (step : ℕ → X → U → X) (e : ℕ → X ≃ Y) :
    ℕ → Y → U → Y :=
  fun n y u => e (n + 1) (step n ((e n).symm y) u)

/-- Two changes of coordinates compose pointwise in time. -/
theorem movingCoordinatesUpdate_comp (step : ℕ → X → U → X)
    (e : ℕ → X ≃ Y) (d : ℕ → Y ≃ Z) :
    movingCoordinatesUpdate (movingCoordinatesUpdate step e) d =
      movingCoordinatesUpdate step (fun n => (e n).trans (d n)) := rfl

/-- Encoding a run at each time transports and reflects its update law. -/
theorem movingCoordinates_recurrence_iff (step : ℕ → X → U → X) (e : ℕ → X ≃ Y)
    (input : ℕ → U) (run : ℕ → X) :
    (∀ n, e (n + 1) (run (n + 1)) =
      movingCoordinatesUpdate step e n (e n (run n)) (input n)) ↔
    (∀ n, run (n + 1) = step n (run n) (input n)) := by
  constructor
  · intro h n
    apply (e (n + 1)).injective
    simpa only [movingCoordinatesUpdate, Equiv.symm_apply_apply] using h n
  · intro h n
    simp only [movingCoordinatesUpdate, Equiv.symm_apply_apply, h n]

/-- From the encoded start, the moving-coordinate recurrence uniquely determines the
pointwise encoding of the original trajectory on the same input stream. -/
theorem movingCoordinates_trajectory_iff (S : Cslib.FLTS X U) (e : ℕ → X ≃ Y)
    (x₀ : X) (input : ℕ → U) (run : ℕ → Y) :
    (run 0 = e 0 x₀ ∧ ∀ n, run (n + 1) =
      movingCoordinatesUpdate (fun _ => S.tr) e n (run n) (input n)) ↔
    run = fun n => e n (trajectory S x₀ input n) := by
  constructor
  · rintro ⟨start, step⟩
    let decoded (n : ℕ) := (e n).symm (run n)
    have encode (n : ℕ) : e n (decoded n) = run n := (e n).apply_symm_apply _
    have initial : decoded 0 = x₀ := (e 0).injective ((encode 0).trans start)
    have follows : ∀ n, decoded (n + 1) = S.tr (decoded n) (input n) :=
      (movingCoordinates_recurrence_iff (fun _ => S.tr) e input decoded).mp
        (fun n => by simpa only [encode] using step n)
    have eqRun := eq_trajectory_of_recurrence S x₀ input initial follows
    funext n
    rw [← encode n, eqRun]
  · rintro rfl
    refine ⟨congrArg (e 0) (trajectory_zero S x₀ input), ?_⟩
    exact (movingCoordinates_recurrence_iff (fun _ => S.tr) e input _).mpr
      (trajectory_succ S x₀ input)

end ControlTheory
