/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Distributional Johnson–Lindenstrauss lemma

Tail bounds for a scaled uniformly random orthogonal projection.
-/

@[expose] public section

namespace ComputerScience.DistributionalJohnsonLindenstrauss

open MeasureTheory

/-- The first `k` orthonormal coordinates of an orthogonal matrix, scaled by `√(d / k)`.
Sampling the matrix from Haar probability measure gives orthogonal projection onto a uniformly
random `k`-dimensional subspace, expressed in an orthonormal basis of that subspace. -/
noncomputable def scaledProjection {k d : ℕ} (hkd : k ≤ d)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  Real.sqrt ((d : ℝ) / (k : ℝ)) •
    Matrix.toEuclideanLin
      ((U : Matrix (Fin d) (Fin d) ℝ).submatrix (Fin.castLE hkd) id)

/-- **Distributional Johnson–Lindenstrauss lemma.** For `1 ≤ k < d` and `0 < ε < 1`,
sample an orthogonal matrix with its left-invariant probability measure `μ` (the normalized
Haar measure on the orthogonal group). The resulting `scaledProjection` has lower squared-norm
tail at most `exp (-k * ε² / 4)` and upper tail at most
`exp (-(k / 2) * (ε² / 2 - ε³ / 3))` for every fixed nonzero vector. For every vector, the
probability of being outside the closed interval with factors `1 ± ε` is at most twice the
upper-tail bound, which is at most `2 * exp (-k * ε² / 12)`.

The inclusive individual tails require a nonzero vector: the source proves them for a unit
vector, and rescaling covers every nonzero vector. At zero both inclusive events have
probability one; the strict combined failure event is empty and needs no nonzero hypothesis.

Source: S. Dasgupta and A. Gupta, "An elementary proof of a theorem of Johnson and
Lindenstrauss", *Random Structures & Algorithms* 22(1):60–65 (2003), Lemma 2.2(a,b) and
the proof of Theorem 2.1, <https://cseweb.ucsd.edu/~dasgupta/papers/jl.pdf>. -/
theorem_wanted distributional_johnson_lindenstrauss {k d : ℕ}
    (hk : 1 ≤ k) (hkd : k < d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : Measure (Matrix.orthogonalGroup (Fin d) ℝ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (∀ (v : EuclideanSpace ℝ (Fin d)), v ≠ 0 →
      μ.real {U | ‖scaledProjection hkd.le U v‖ ^ 2 ≤ (1 - ε) * ‖v‖ ^ 2} ≤
          Real.exp (-((k : ℝ) * ε ^ 2 / 4)) ∧
        μ.real {U | (1 + ε) * ‖v‖ ^ 2 ≤ ‖scaledProjection hkd.le U v‖ ^ 2} ≤
          Real.exp (-((k : ℝ) / 2) * (ε ^ 2 / 2 - ε ^ 3 / 3))) ∧
    (∀ (v : EuclideanSpace ℝ (Fin d)),
      μ.real {U | ‖scaledProjection hkd.le U v‖ ^ 2 < (1 - ε) * ‖v‖ ^ 2 ∨
          (1 + ε) * ‖v‖ ^ 2 < ‖scaledProjection hkd.le U v‖ ^ 2} ≤
        2 * Real.exp (-((k : ℝ) / 2) * (ε ^ 2 / 2 - ε ^ 3 / 3))) ∧
    2 * Real.exp (-((k : ℝ) / 2) * (ε ^ 2 / 2 - ε ^ 3 / 3)) ≤
      2 * Real.exp (-((k : ℝ) * ε ^ 2 / 12))

end ComputerScience.DistributionalJohnsonLindenstrauss

end
