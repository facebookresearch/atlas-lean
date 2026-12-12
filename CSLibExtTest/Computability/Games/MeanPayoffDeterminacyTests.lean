/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.MeanPayoffDeterminacy
import Mathlib.Tactic.NormNum

/-!
# Tests for positional determinacy of mean-payoff games

* A sequence that differs from a constant one only at time `0` has the same lower mean payoff,
  and the unbounded sequence `n ↦ n` has the same lower mean payoff as its shifts.
* On the arena with one vertex and one loop of weight `3`, every value that meets the two
  conclusions of `exists_positional_optimal` is `3` at the vertex, and the loop's play meets the
  threshold `3`.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Games.MeanPayoffDeterminacy

open Cslib.Games
open Cslib.Automata.MeanPayoff (Mode)

/-- Changing the first term of a constant sequence does not change its lower mean payoff. -/
example : Mode.eval .limInfAvg (fun n => if n = 0 then (5 : ℝ) else 0) = 0 := by
  have h := meanPayoffInf_shift (fun n => if n = 0 then (5 : ℝ) else 0) 1
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
  rw [← h, meanPayoffInf_const]
  rfl

/-- Prefix independence holds for unbounded sequences too. -/
example :
    Mode.eval .limInfAvg (fun n => ((n + 3 : ℕ) : ℝ)) = Mode.eval .limInfAvg (fun n => (n : ℝ)) :=
  meanPayoffInf_shift (fun n => (n : ℝ)) 3

/-- The arena with one vertex, owned by `.even`, and one loop. -/
def loop : Arena where
  Vertex := Unit
  Edge := Unit
  source _ := ()
  target _ := ()
  total _ := ⟨(), rfl⟩
  owner _ := .even

instance : Finite loop.Vertex := inferInstanceAs (Finite Unit)

instance : Finite loop.Edge := inferInstanceAs (Finite Unit)

/-- The only play of `loop`. -/
def loopPlay : loop.Play where
  start := ()
  edges := ⟨fun _ => ()⟩
  first_edge := rfl
  adjacent _ := rfl

private theorem consistent_loopPlay {p : Player} (σ : loop.Strategy p) :
    Arena.Consistent σ loopPlay := fun _ _ => rfl

/-- On the loop of weight `3`, every value `val` that meets the two conclusions of
`exists_positional_optimal`, for some strategies `σ` and `τ`, is `3` at the vertex. -/
example (val : loop.Vertex → ℝ) (σ : loop.Strategy .even) (τ : loop.Strategy .odd)
    (hlow : ∀ π : loop.Play, Arena.Consistent σ π →
      (val π.start : EReal) ≤ Mode.eval .limInfAvg fun _ => (3 : ℝ))
    (hup : ∀ π : loop.Play, Arena.Consistent τ π →
      Mode.eval .limSupAvg (fun _ => (3 : ℝ)) ≤ val π.start) :
    val () = 3 := by
  have h1 := hlow loopPlay (consistent_loopPlay σ)
  have h2 := hup loopPlay (consistent_loopPlay τ)
  rw [meanPayoffInf_const] at h1
  rw [meanPayoffSup_const] at h2
  exact le_antisymm (EReal.coe_le_coe_iff.mp h1) (EReal.coe_le_coe_iff.mp h2)

/-- `exists_positional_optimal` applies to the loop of weight `3`. -/
example : ∃ (val : loop.Vertex → ℝ) (σ : loop.Strategy .even) (τ : loop.Strategy .odd),
    Arena.IsPositional σ ∧ Arena.IsPositional τ ∧
      (∀ π : loop.Play, Arena.Consistent σ π →
        (val π.start : EReal) ≤ Mode.eval .limInfAvg fun _ => (3 : ℝ)) ∧
      ∀ π : loop.Play, Arena.Consistent τ π →
        Mode.eval .limSupAvg (fun _ => (3 : ℝ)) ≤ val π.start :=
  Arena.exists_positional_optimal (A := loop) fun _ => (3 : ℝ)

/-- On the loop of weight `3`, the only play meets the threshold `3`. -/
example : loopPlay ∈ Arena.condition (fun _ => (3 : ℝ)) (meanPayoffAtLeast 3) := by
  change ((3 : ℝ) : EReal) ≤ Mode.eval .limInfAvg fun _ => (3 : ℝ)
  rw [meanPayoffInf_const]

/-- Mean-payoff threshold objectives are bi-positionally determined. -/
example (x : ℝ) : Arena.BiPositionallyDetermined (meanPayoffAtLeast x) :=
  Arena.biPositionallyDetermined_meanPayoffAtLeast x

end CSLibExtTest.Computability.Games.MeanPayoffDeterminacy
