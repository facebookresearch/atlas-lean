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

* A constant sequence has both mean payoffs equal to the constant, and a sequence that differs
  from a constant one only at time `0` has the same mean payoffs.
* On the arena with one vertex and one loop of weight `3`, the value given by
  `exists_positional_optimal` is `3`, and the loop's play meets the threshold `3`.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Games.MeanPayoffDeterminacy

open Cslib.Games MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

private theorem cesaroMean_const (c : ℝ) (n : ℕ) : cesaroMean (fun _ => c) n = c := by
  have h : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [cesaroMean]
  field_simp

theorem meanPayoffInf_const (c : ℝ) : meanPayoffInf (fun _ => c) = c := by
  simp [meanPayoffInf, cesaroMean_const]

theorem meanPayoffSup_const (c : ℝ) : meanPayoffSup (fun _ => c) = c := by
  simp [meanPayoffSup, cesaroMean_const]

/-- Changing the first term of a constant sequence changes neither mean payoff. -/
example : meanPayoffInf (fun n => if n = 0 then (5 : ℝ) else 0) = 0 := by
  have h := meanPayoffInf_shift (ρ := fun n => if n = 0 then (5 : ℝ) else 0) (C := 5)
    (fun n => by split_ifs <;> norm_num) 1
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
  rw [← h, meanPayoffInf_const]
  rfl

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

/-- The value of the loop of weight `3` is `3`. -/
example : ∃ val : loop.Vertex → ℝ, val () = 3 := by
  obtain ⟨val, σ, τ, -, -, hlow, hup⟩ :=
    Arena.exists_positional_optimal (A := loop) (fun _ => (3 : ℝ))
  have h1 := hlow loopPlay (consistent_loopPlay σ)
  have h2 := hup loopPlay (consistent_loopPlay τ)
  rw [meanPayoffInf_const] at h1
  rw [meanPayoffSup_const] at h2
  exact ⟨val, le_antisymm (EReal.coe_le_coe_iff.mp h1) (EReal.coe_le_coe_iff.mp h2)⟩

/-- On the loop of weight `3`, the only play meets the threshold `3`. -/
example : loopPlay ∈ Arena.condition (fun _ => (3 : ℝ)) (meanPayoffAtLeast 3) := by
  change ((3 : ℝ) : EReal) ≤ meanPayoffInf fun _ => (3 : ℝ)
  rw [meanPayoffInf_const]

/-- Mean-payoff threshold objectives are bi-positionally determined. -/
example (x : ℝ) : Arena.BiPositionallyDetermined (meanPayoffAtLeast x) :=
  Arena.biPositionallyDetermined_meanPayoffAtLeast x

end CSLibExtTest.Computability.Games.MeanPayoffDeterminacy
