/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace BooleanCube.MonotonicityEdgeTester

open scoped BigOperators

/-- Cube edges, represented once by their lower endpoint and flipped coordinate. -/
abbrev Edge (n : ℕ) := {e : BoolCube n × Fin n // e.1 e.2 = false}

/-- An edge is violated when the Boolean output decreases from false to true in its coordinate. -/
def Violated {n : ℕ} (f : BoolCube n → Bool) (e : Edge n) : Prop :=
  f e.val.1 = true ∧ f (flipCoord e.val.1 e.val.2) = false

/-- The rejection probability for one uniformly sampled edge. -/
noncomputable def rejectProb {n : ℕ} (f : BoolCube n → Bool) : ℝ := by
  classical
  exact 𝔼 e : Edge n, if Violated f e then (1 : ℝ) else 0

/-- The rejection probability for independent uniform edge draws, rejecting if any draw violates.
The uniform average on `Fin k → Edge n` is the product of the uniform laws on edges. -/
noncomputable def repeatRejectProb {n : ℕ} (f : BoolCube n → Bool) (k : ℕ) : ℝ := by
  classical
  exact 𝔼 es : Fin k → Edge n, if ∃ j, Violated f (es j) then (1 : ℝ) else 0

/-- **The edge tester for monotonicity of Boolean functions.** In positive dimension, the tester
samples uniformly from the cube's edges, oriented from coordinate false to coordinate true,
and rejects precisely when the function decreases. It accepts every monotone Boolean function
with probability one. If the relative Hamming distance from every monotone Boolean function is
at least `ε > 0`, its rejection probability is at least `ε / n`; independently repeating it
`k ≥ ⌈2 * n / ε⌉` times rejects with probability at least `2/3`, using `2 * k` queries.

The condition `0 < n` ensures that uniform edge sampling is nonempty. Boolean outputs are
encoded as real `0` and `1` only to use `BooleanCube.boolDist`.

Sources: O. Goldreich, S. Goldwasser, E. Lehman, D. Ron and A. Samorodnitsky,
*Testing Monotonicity*, Combinatorica 20(3), 2000; O. Goldreich,
*Introduction to Property Testing*, Cambridge University Press, 2017. -/
theorem_wanted monotonicity_edgeTester (n : ℕ) (hn : 0 < n) (f : BoolCube n → Bool) :
    (Monotone f → 1 - rejectProb f = 1) ∧
    (∀ (ε : ℝ), 0 < ε →
      (∀ g : BoolCube n → Bool, Monotone g →
        ε ≤ boolDist (fun x => if f x then (1 : ℝ) else 0)
          (fun x => if g x then (1 : ℝ) else 0)) →
      ε / (n : ℝ) ≤ rejectProb f ∧
      ∀ k : ℕ, ⌈2 * (n : ℝ) / ε⌉₊ ≤ k →
        (2 : ℝ) / 3 ≤ repeatRejectProb f k)

end BooleanCube.MonotonicityEdgeTester

end
