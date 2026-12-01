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

These wanted statements concern stochastic matrices on finite state spaces with at least two
states and a strictly positive probability law satisfying detailed balance. The characterizations
relate the variational quantities to the mean-zero spectrum and Dirichlet gaps. The exclusion of
`1` from the mean-zero spectrum additionally requires irreducibility.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a stochastic matrix on at least two states and a strictly positive probability law
satisfying detailed balance with it, the absolute Rayleigh supremum equals the weighted norm
contraction factor and is the greatest modulus of a mean-zero eigenvalue. The absolute gap lies
in `[0, 1]`. -/
theorem_wanted contractionFactor_spec [Nontrivial S] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    contractionFactor π P = l2ContractionFactor π P ∧
      IsGreatest {a : ℝ | ∃ r : ℝ, a = |r| ∧
        ∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val} (contractionFactor π P) ∧
      absoluteGap π P ∈ Set.Icc 0 1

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
