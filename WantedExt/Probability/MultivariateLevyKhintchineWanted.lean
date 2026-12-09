/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import MathlibExt.Probability.InfinitelyDivisible

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace WantedExt.Probability.MultivariateLevyKhintchine

/-- The multivariate Lévy–Khintchine representation and uniqueness of the generating triplet.
For `d ≥ 1`, a Borel probability measure on Euclidean `ℝᵈ` is infinitely divisible exactly
when it admits the displayed characteristic-function representation. The drift vector,
symmetric positive-semidefinite covariance matrix, and Lévy measure are jointly unique for
the fixed truncation `x * 1_{‖x‖ ≤ 1}`. `Matrix.PosSemidef` includes symmetry over `ℝ`, and
the lower-integral condition expresses finiteness of the Lévy measure's truncated second moment.

Sources: K. Sato, *Lévy Processes and Infinitely Divisible Distributions* (1999), Chapter 2,
Theorem 8.1(i)–(iii), pp. 37–45; J. Bertoin, *Lévy Processes* (1996), Chapter I, Theorem 1. -/
public theorem_wanted isInfinitelyDivisible_iff_levyKhintchine {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    let Represents :
        EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
          Measure (EuclideanSpace ℝ (Fin d)) → Prop := fun triplet ↦
      let b := triplet.1
      let A := triplet.2.1
      let ν := triplet.2.2
      A.PosSemidef ∧ ν {0} = 0 ∧
        (∫⁻ x, ENNReal.ofReal (min 1 (‖x‖ ^ 2)) ∂ν < ∞) ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          charFun μ ξ = Complex.exp
            (Complex.I * (⟪b, ξ⟫_ℝ : ℂ) - (⟪ξ, A.toEuclideanLin ξ⟫_ℝ : ℂ) / 2 +
              ∫ x, (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) - 1 -
                Set.indicator {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1}
                  (fun y ↦ Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) x) ∂ν)
    (μ.IsInfinitelyDivisible ↔ ∃ triplet, Represents triplet) ∧
      ∀ triplet₁ triplet₂,
        Represents triplet₁ → Represents triplet₂ → triplet₁ = triplet₂

end WantedExt.Probability.MultivariateLevyKhintchine
