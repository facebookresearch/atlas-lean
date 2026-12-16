/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.BaumWelchSingleSweep

/-!
# Single-sweep Baum-Welch tests

Closed checks of the single-sweep counts: the first steps of the recurrences, a value of the
transition-count path sum computed from the recurrence and by enumerating the eight paths of a
two-state model, the operation counts of the sweeps on a dense and on a left-to-right topology,
the scaled backward variables at the last time, and instances of the Baum-Welch statements. The
counts are real-valued and not executable.
-/

namespace Cslib.MachineLearning.Sequence.BaumWelch

open Cslib.MachineLearning.Sequence.HiddenMarkov

/-- A two-state model with every weight `1 / 2`. -/
noncomputable def halfHMM : HMM (Fin 2) Bool ℝ where
  init _ := 1 / 2
  trans _ _ := 1 / 2
  emit _ _ := 1 / 2

-- A path of one state uses no transition.
example (h : HMM (Fin 3) Bool ℝ) (x : ℕ → Bool) : transPathSum h x 0 1 0 2 = 0 :=
  transPathSum_zero h x 0 1 2

-- The first transition: one step from time `0`.
example (h : HMM (Fin 2) Bool ℝ) (x : ℕ → Bool) (i j m : Fin 2) :
    transPathSum h x i j 1 m =
      forward h x 0 i * h.trans i m * h.emit m (x 1) * (if m = j then 1 else 0) := by
  rw [transPathSum_succ]
  simp [transPathSum_zero]

-- The first emission: the forward variable at time `0`, when the state and the symbol match.
example (h : HMM (Fin 2) Bool ℝ) (x : ℕ → Bool) (hx : x 0 = true) :
    emitPathSum h x 1 true 0 1 = h.init 1 * h.emit 1 true := by
  rw [emitPathSum_zero]
  simp [forward, hx]

-- With all weights `1 / 2`, every path `(z₀, z₁, z₂)` has weight `1 / 64`. Of the four paths that
-- end in state `1`, three use the transition `0 → 1` once (`(0, 0, 1)`, `(0, 1, 1)`, `(1, 0, 1)`)
-- and `(1, 1, 1)` never: the path sum is `3 / 64`, here from the recurrence.
example (x : ℕ → Bool) : transPathSum halfHMM x 0 1 2 1 = 3 / 64 := by
  simp only [transPathSum_succ, transPathSum_zero]
  simp [forward, halfHMM]
  norm_num

-- The same value from the definition, enumerating all eight paths of length three.
example (x : ℕ → Bool) : transPathSum halfHMM x 0 1 2 1 = 3 / 64 := by
  rw [transPathSum, sum_snoc]
  simp only [sum_snoc (t := 0)]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp only [Fin.sum_univ_two, pathProb, pTrans, halfHMM]
  norm_num [Fin.snoc, Fin.sum_univ_two]

-- A transition of weight `0` is never counted.
example (h : HMM (Fin 2) Bool ℝ) (x : ℕ → Bool) (h01 : h.trans 0 1 = 0) :
    ∑ m, transPathSum h x 0 1 5 m = 0 :=
  sum_transPathSum_eq_zero h x 0 1 5 h01

-- Operation counts on two states, fully connected, one tracked transition, three steps:
-- `2 + 3 * (2 * 4 + 2 + 1 * (2 * 4 + 5 * 2)) = 86`.
example (h : HMM (Fin 2) Bool ℝ) (x : ℕ → Bool) :
    (transSweepM h x (fun _ => Finset.univ) {(0, 1)} 3).time = 86 := by
  rw [transSweepM_time]
  simp

-- The emission sweep on the same model, tracking both symbols of state `0`, three steps:
-- `2 + 2 * 2 * 2 + 3 * (2 * 4 + 2 + 2 * (2 * 4 + 4 * 2)) = 136`.
example (h : HMM (Fin 2) Bool ℝ) (x : ℕ → Bool) :
    (emitSweepM h x (fun _ => Finset.univ) ({0} ×ˢ Finset.univ) 3).time = 136 := by
  rw [emitSweepM_time]
  simp

/-- The predecessors in a left-to-right model on three states, `0 → 0`, `0 → 1`, `1 → 1`,
`1 → 2`, `2 → 2`. -/
def chainPred : Fin 3 → Finset (Fin 3) := ![{0}, {0, 1}, {1, 2}]

-- On the left-to-right topology, `E = 1 + 2 + 2 = 5`, so two tracked transitions over two steps
-- cost `3 + 2 * (2 * 5 + 3 + 2 * (2 * 5 + 5 * 3)) = 129` operations.
example (h : HMM (Fin 3) Bool ℝ) (x : ℕ → Bool) :
    (transSweepM h x chainPred {(0, 1), (1, 2)} 2).time = 129 := by
  rw [transSweepM_time]
  decide

-- Out-degrees at most `2` there, so the bound is `11 * 3 * 3 * 2 * 2 = 396`.
example (h : HMM (Fin 3) Bool ℝ) (x : ℕ → Bool) :
    (transSweepM h x chainPred {(0, 1), (1, 2)} 2).time ≤ 11 * (2 + 1) * 3 * 2 * 2 :=
  transSweepM_time_le h x chainPred _ 2 2 (by decide) (by norm_num) (by decide)

-- On a left-to-right model, the sweep returns the path sums of the tracked transitions.
example (h : HMM (Fin 3) Bool ℝ) (x : ℕ → Bool) (hh : ∀ n m, h.trans n m ≠ 0 → n ∈ chainPred m)
    (T : ℕ) :
    (transSweepM h x chainPred {(0, 1), (1, 2)} T).ret.2 (1, 2) = transPathSum h x 1 2 T :=
  (transSweepM_ret h x chainPred hh _ T).2 (1, 2) (by simp)

-- The scaled backward variables at the last time are `1 / |S|`.
example (h : HMM (Fin 4) Bool ℝ) (x : ℕ → Bool) (t : ℕ) (m : Fin 4) :
    scaledBackward h x 0 t m = 1 / 4 := by
  simp [scaledBackward]

-- The Baum-Welch step on one sequence, from the forward path sums.
example (T : ℕ) (x : ℕ → Bool) (hx : Rich T fun _ : Fin 1 => x) (h : ValidHMM (Fin 2) Bool) :
    (emStep T (fun _ => x) hx h).1.emit 0 true =
      (∑ m, emitPathSum h.1 x 0 true T m) / ∑ γ, ∑ m, emitPathSum h.1 x 0 γ T m :=
  emStep_emit_eq T x hx h 0 true

#print axioms baumWelch_singleSweep

end Cslib.MachineLearning.Sequence.BaumWelch
