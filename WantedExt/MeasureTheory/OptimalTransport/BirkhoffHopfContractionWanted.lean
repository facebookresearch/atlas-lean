/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe

/-!
# The Birkhoff–Hopf contraction theorem in Hilbert's projective metric

A real matrix with strictly positive entries maps the open positive orthant into the open
positive orthant and is a strict contraction for Hilbert's projective metric, with a contraction
factor given by the largest cross ratio of its entries. The metric is `hilbertMetric` from the
matrix population models.

## References

* G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in Machine
  Learning 11(5–6) (2019), 355–607, read in arXiv:1803.00567v4: §4.2, Remark 4.12 (Hilbert's
  projective metric), pp. 69–70, and Theorem 4.1, p. 70.
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.OptimalTransport.BirkhoffHopfContractionWanted

open Matrix
open WantedExt.Biology.Ecology.WeakErgodicityWanted (hilbertMetric)

variable {m n : ℕ}

/-- **Largest cross ratio of a matrix.** For a real `n × m` matrix `K`, the largest value of
`K i j * K i' j' / (K i j' * K i' j)` over row indices `i, i'` and column indices `j, j'`, with
Lean's convention `x / 0 = 0` when an entry vanishes. When `m = 0` or `n = 0` there is no such
ratio and the value is `0`.

Source: G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in
Machine Learning 11(5–6) (2019), §4.2, Theorem 4.1, p. 70 of arXiv:1803.00567v4, where it is
written `η(K)`. -/
noncomputable def crossRatioMax (K : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ⨆ p : (Fin n × Fin n) × (Fin m × Fin m),
    K p.1.1 p.2.1 * K p.1.2 p.2.2 / (K p.1.1 p.2.2 * K p.1.2 p.2.1)

/-- **Birkhoff contraction factor of a matrix.** For a real `n × m` matrix `K` with largest cross
ratio `η`, the factor is `(√η - 1) / (√η + 1)`.

Source: G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in
Machine Learning 11(5–6) (2019), §4.2, Theorem 4.1, p. 70 of arXiv:1803.00567v4, where it is
written `λ(K)`. -/
noncomputable def birkhoffContractionFactor (K : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (Real.sqrt (crossRatioMax K) - 1) / (Real.sqrt (crossRatioMax K) + 1)

/-- **Birkhoff–Hopf contraction theorem.** Let `K` be a real `n × m` matrix with strictly
positive entries, where `m` and `n` are positive. Its Birkhoff contraction factor is less than
`1`, and for all vectors `x, y` with strictly positive entries the Hilbert projective distance
between `K x` and `K y` is at most that factor times the Hilbert projective distance between `x`
and `y`.

Source: G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in
Machine Learning 11(5–6) (2019), §4.2, Theorem 4.1, p. 70 of arXiv:1803.00567v4, with Hilbert's
projective metric as in Remark 4.12, pp. 69–70; the source credits the theorem to Birkhoff
(1957) and Samelson et al. (1957). -/
theorem_wanted birkhoff_hopf_contraction (hm : 0 < m) (hn : 0 < n)
    {K : Matrix (Fin n) (Fin m) ℝ} (hK : ∀ i j, 0 < K i j) :
    birkhoffContractionFactor K < 1 ∧
      ∀ x y : Fin m → ℝ, (∀ j, 0 < x j) → (∀ j, 0 < y j) →
        hilbertMetric (K *ᵥ x) (K *ᵥ y) ≤ birkhoffContractionFactor K * hilbertMetric x y

end MathlibExt.MeasureTheory.OptimalTransport.BirkhoffHopfContractionWanted
