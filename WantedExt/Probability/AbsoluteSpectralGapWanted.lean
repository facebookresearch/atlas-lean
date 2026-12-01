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

/-!
# Spectral characterizations of finite reversible chains

The absolute Rayleigh supremum equals both the weighted norm contraction factor and the greatest
modulus of a mean-zero eigenvalue. Lazification identifies the absolute and ordinary gaps.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]

/-- For a reversible stochastic matrix with strictly positive probability weights, the absolute
Rayleigh supremum equals the weighted norm contraction factor and is the greatest modulus of a
mean-zero eigenvalue. In particular, the absolute spectral gap lies in `[0, 1]`. -/
theorem_wanted contractionFactor_spec (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    contractionFactor π P = l2ContractionFactor π P ∧
      IsGreatest {a : ℝ | ∃ r : ℝ, a = |r| ∧
        ∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val} (contractionFactor π P) ∧
      absoluteGap π P ∈ Set.Icc 0 1

/-- If each state can reach each other state with positive probability in finitely many steps,
`1` is a simple root of the transition matrix's characteristic polynomial and the spectrum on
mean-zero functions consists exactly of the eigenvalues other than `1`. -/
theorem_wanted meanZero_eigenvalues_iff_of_irreducible (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (hirr : ∀ x y : S, ∃ n : ℕ, 0 < (P ^ n) x y) :
    Polynomial.rootMultiplicity 1 P.charpoly = 1 ∧ ∀ r : ℝ,
      (∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val) ↔
        r ≠ 1 ∧ ∃ f : S → ℝ, f ≠ 0 ∧ P *ᵥ f = r • f

/-- The variational second eigenvalue gives the ordinary Dirichlet spectral gap. On the lazy
matrix `(I + P)/2`, the absolute and ordinary gaps agree and equal half the original ordinary
spectral gap. -/
theorem_wanted spectralGap_eq_and_lazy (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    let γ := DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P
    let lazyP : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)
    γ = 1 - secondEigenvalue π P ∧
      absoluteGap π lazyP = DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP ∧
      absoluteGap π lazyP = γ / 2

end MathlibExt.Probability.AbsoluteSpectralGap
