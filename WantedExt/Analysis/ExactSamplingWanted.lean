/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.RCLike.Basic

/-!
# Stability is preserved by exact sampling

A square matrix over `ℝ` or `ℂ` is Hurwitz (every complex eigenvalue has negative real
part) if and only if its exact sampled matrix at any positive period is convergent
(every complex eigenvalue has modulus less than one). Eigenvalues are taken in `ℂ`
after the canonical embedding.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Appendix A.3,
Lemma/Exercise A.3.2 and its spectral-mapping consequence (pp. 453-454), Section 3.4,
proof of Theorem 4 (p. 102), and Appendix C.5, Proposition C.5.1 (pp. 491-492).
-/

@[expose] public section

namespace Matrix

def IsHurwitzRCLike {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (RCLike.map 𝕜 ℂ)), μ.re < 0

def IsConvergentRCLike {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (RCLike.map 𝕜 ℂ)), ‖μ‖ < 1

end Matrix

namespace WantedExt.Analysis.ExactSamplingWanted

/-- **Stability is preserved by exact sampling.** Let `A` be a square matrix over `𝕜 = ℝ`
or `𝕜 = ℂ` and `T > 0`. Then `A` is Hurwitz (every complex eigenvalue has negative real
part) if and only if the exact sampled matrix `NormedSpace.exp (T • A)` is convergent
(every complex eigenvalue has modulus less than one). Eigenvalues are taken in `ℂ` after
the canonical embedding `RCLike.map 𝕜 ℂ`; for `𝕜 = ℝ` this agrees with `Matrix.IsHurwitz`.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix A.3, Lemma/Exercise A.3.2 (pp. 453-454) and
Section 3.4, proof of Theorem 4 (p. 102); Hurwitz and convergent matrices as in
Appendix C.5, Proposition C.5.1 (pp. 491-492). -/
theorem_wanted isHurwitz_iff_isConvergent_exp {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (T : ℝ) (hT : 0 < T) :
    A.IsHurwitzRCLike ↔ (NormedSpace.exp (T • A)).IsConvergentRCLike

end WantedExt.Analysis.ExactSamplingWanted
