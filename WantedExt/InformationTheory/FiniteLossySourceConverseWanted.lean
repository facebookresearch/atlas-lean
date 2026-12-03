/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteRateDistortion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Batteries.Util.ProofWanted

/-!
# Converse for lossy coding of a finite memoryless source

A block encoder takes values among `M` messages. The decoder sees only that message. Both
may randomize. The source block has product probabilities, and distortion is averaged over
source words, the message, the reconstruction word, and the coordinates. This is a converse,
not a claim of achievability.

Reference: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
draft of August 16, 2024, Theorem 24.3, Corollary 24.6, and Theorems 24.7–24.8.
-/

public section

open scoped NNReal ENNReal

namespace InformationTheory

/-- The finite-alphabet rate-distortion function is nonincreasing and convex (including
infeasible budgets), and a block code attaining a distortion budget has at least this rate.
The blocklength and message count are positive. The two logarithms use the same bit unit. -/
theorem_wanted finiteLossySourceConverse {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PMF X) (d : X → Y → ℝ≥0) :
    Antitone (finiteRateDistortion p d) ∧
    (∀ (a b : ℝ) (t : ℝ≥0), t ≤ 1 →
      finiteRateDistortion p d (t * a + (1 - (t : ℝ)) * b) ≤
        (t : ℝ≥0∞) * finiteRateDistortion p d a +
          ((1 - t : ℝ≥0) : ℝ≥0∞) * finiteRateDistortion p d b) ∧
    (∀ (n M : ℕ), 0 < n → 0 < M →
      ∀ (enc : (Fin n → X) → PMF (Fin M)) (dec : Fin M → PMF (Fin n → Y)) (D : ℝ),
        (∑ x : Fin n → X, (∏ i, (p (x i)).toReal) *
          ∑ m : Fin M, ((enc x) m).toReal *
            ∑ y : Fin n → Y, ((dec m) y).toReal * ((∑ i, (d (x i) (y i) : ℝ)) / n)) ≤ D →
          finiteRateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 M / n))

end InformationTheory
