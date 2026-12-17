/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import MathlibExt.Probability.MarkovChain.MeanZeroSpectrum

/-!
# Spectral characterizations of finite reversible chains

This module re-exports the proved mean-zero spectral characterization and retains the wanted
statement on lazification. Both concern finite row-stochastic matrices with at least two states
and a strictly positive probability law in detailed balance with the matrix.

* Under irreducibility, `1` is a simple root of the characteristic polynomial, and the
  eigenvalues on mean-zero functions are exactly the eigenvalues other than `1`.
* The ordinary Dirichlet gap is one minus the signed Rayleigh supremum on nonzero mean-zero
  functions. For the lazy matrix `(I + P)/2`, the absolute and ordinary gaps agree and both
  equal half the original ordinary gap.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a stochastic matrix on at least two states and a strictly positive probability law
satisfying detailed balance with it, the ordinary Dirichlet gap is one minus the signed Rayleigh
supremum on nonzero mean-zero functions. On the lazy matrix `(I + P)/2`, the absolute and
ordinary gaps agree and equal half the original ordinary gap. -/
theorem_wanted spectralGap_eq_and_lazy [Nontrivial S] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    let γ := DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P
    let lazyP : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)
    γ = 1 - signedRayleighSup π P ∧
      absoluteGap π lazyP = DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP ∧
      absoluteGap π lazyP = γ / 2

end MathlibExt.Probability.AbsoluteSpectralGap
