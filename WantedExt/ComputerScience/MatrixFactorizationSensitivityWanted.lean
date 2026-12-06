/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Analysis.HessianEstimatesWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace Cslib.Crypto.Privacy

set_option autoImplicit false

open MathlibExt.Analysis.HessianEstimatesWanted.HessianEstimates

/-- **Sensitivity of a matrix factorization.** Let `n, k, d ≥ 1`, let `C` be a real
`k × n` matrix, and let `γ` be its largest Euclidean column norm. If `ζ ≥ 0` and the
`n × d` data matrices `G, H` agree outside one row whose Euclidean difference is at most
`ζ`, then `‖CG - CH‖_F ≤ γ ζ`. The witness row may be unchanged, so equal matrices
are included. Rectangular factors and zero values of `γ` or `ζ` are allowed.

The Frobenius norm is the existing norm of the continuous linear map represented by
`CG - CH` in standard Euclidean coordinates, namely `√(∑ i, ∑ j, (CG - CH) i j ^ 2)`.

Sources: C. A. Choquette-Choo, H. B. McMahan, K. Rush and A. Thakurta,
*Multi-Epoch Matrix Factorization Mechanisms for Private Machine Learning*, ICML 2023,
arXiv:2211.06530v2, Appendix H.1, Theorem H.1, condition 1 with one participation,
Eq. (10); S. Denisov, H. B. McMahan, K. Rush, A. Smith and A. Thakurta,
*Improved Differential Privacy for SGD via Optimal Private Linear Operators on Adaptive
Streams*, NeurIPS 2022, arXiv:2202.08312v3, Definition 3.1 and Theorem 3.1. -/
public theorem_wanted matrix_factorization_sensitivity {n k d : ℕ}
    [NeZero n] [NeZero k] [NeZero d]
    (C : Matrix (Fin k) (Fin n) ℝ) (G H : Matrix (Fin n) (Fin d) ℝ)
    (γ ζ : ℝ)
    (hγ : γ = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ‖WithLp.toLp 2 (C.col i)‖))
    (hζ : 0 ≤ ζ)
    (hadj : ∃ i : Fin n, (∀ j, j ≠ i → G j = H j) ∧
      ‖WithLp.toLp 2 (G i - H i)‖ ≤ ζ) :
    frobeniusNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (C * G - C * H))) ≤ γ * ζ

end Cslib.Crypto.Privacy
