/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BiasedPickTieSpectrum
import Mathlib.Tactic

open MathlibExt.GameTheory.BiasedPickTieSpectrum

open Polynomial

-- On the empty board the completion polynomial is the constant payoff of the empty set.
example (f : Finset Bool → ℝ) : completion (∅ : Finset Bool) f = C (f ∅) := by
  simp [completion]

-- On a one-item board it is the biased average of the two terminal payoffs.
example (f : Finset Unit → ℝ) (p : ℝ) :
    (completion {()} f).eval p = f {()} * p + f ∅ * (1 - p) := by
  rw [completion, show ({()} : Finset Unit).powerset = {∅, {()}} by decide,
    Finset.sum_pair (by decide)]
  simp; ring

-- `realize` with two prescribed biases, combined with the identity of `tie_bound`:
-- against zero tables the two continuation values tie at the bias 1/3.
example : ∃ f : Finset Bool → ℝ,
    (∀ p, (completion (Finset.univ : Finset Bool) f).eval p = (p - 1 / 3) * (p - 2 / 3)) ∧
      (1 / 3 : ℝ) * (completion (Finset.univ : Finset Bool) 0).eval (1 / 3) +
          (1 - 1 / 3) * (completion (Finset.univ : Finset Bool) f).eval (1 / 3) =
        (1 / 3 : ℝ) * (completion (Finset.univ : Finset Bool) 0).eval (1 / 3) +
          (1 - 1 / 3) * (completion (Finset.univ : Finset Bool) 0).eval (1 / 3) := by
  obtain ⟨f, hf, -⟩ := realize (Finset.univ : Finset Bool) (fun b => if b then 2 / 3 else 1 / 3)
  have tie := (tie_bound (Finset.univ : Finset Bool) f 0 0).1 (1 / 3)
  refine ⟨f, fun p => by rw [hf]; simp; ring, sub_eq_zero.mp ?_⟩
  rw [tie, eval_sub, hf]
  simp [completion]
