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
public import MathlibExt.Probability.MarkovChain.LazySpectralGap

/-!
# Spectral characterizations of finite reversible chains

The remaining wanted statement concerns row-stochastic matrices on finite state spaces with at
least two states and a strictly positive probability law whose weights sum to one and satisfy
detailed balance with the matrix. Under irreducibility, `1` is a simple root of the characteristic
polynomial, and the eigenvalues on mean-zero functions are exactly the eigenvalues other than `1`.

The ordinary gap and lazification result is available from the imported `LazySpectralGap` module.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For an irreducible stochastic matrix on at least two states and a strictly positive
probability law satisfying detailed balance with it, `1` is a simple characteristic root.
The spectrum on mean-zero functions consists exactly of the eigenvalues other than `1`.
Here irreducibility means positive-probability reachability in finitely many steps. -/
theorem_wanted meanZero_eigenvalues_iff_of_irreducible [Nontrivial S]
    (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (hirr : ∀ x y : S, ∃ n : ℕ, 0 < (P ^ n) x y) :
    Polynomial.rootMultiplicity 1 P.charpoly = 1 ∧ ∀ r : ℝ,
      (∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val) ↔
        r ≠ 1 ∧ ∃ f : S → ℝ, f ≠ 0 ∧ P *ᵥ f = r • f

end MathlibExt.Probability.AbsoluteSpectralGap
