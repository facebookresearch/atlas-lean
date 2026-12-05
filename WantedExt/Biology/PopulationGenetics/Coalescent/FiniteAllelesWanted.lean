/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.FiniteDist

/-!
# Low-mutation sampling formulas for finite-alleles models

For Kingman's coalescent with mutation events at rate `θ / 2` per lineage, a row-stochastic
matrix `P` specifies the transitions from parent type to child type. We use the sampling
recursion to characterize stationary probabilities, without constructing a marked genealogy.
We state the leading-order expansion and its one-type, two-type, and reversible three-type
formulas, not the other three- and four-type closed forms.

## Reference

A. Bhaskar, J. A. Kamm and Y. S. Song, *Approximate sampling formulae for general finite-alleles
models of mutation*, Advances in Applied Probability 44 (2012), 408–428,
doi:10.1239/aap/1339878718, Section 2 (sampling recursion and expansion), Section 3
(the one-type case, Theorem 1 and Corollary 3; arXiv:1109.2386).
-/

@[expose] public section

open Finset Set
open scoped Topology

namespace WantedExt.Biology.PopulationGenetics.Coalescent.FiniteAlleles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of individuals in a configuration of allele counts. -/
def sampleSize (n : ι → ℕ) : ℕ := ∑ i, n i

/-- The allele types with positive counts in the sample. -/
def observedTypes (n : ι → ℕ) : Finset ι := univ.filter fun i => 0 < n i

/-- The factorial factor `Λ(n) = ∏_{i : nᵢ > 0} (nᵢ - 1)! / (|n| - 1)!`. -/
noncomputable def samplingFactor (n : ι → ℕ) : ℝ :=
  (∏ i ∈ observedTypes n, ((n i - 1).factorial : ℝ)) / (sampleSize n - 1).factorial

/-- The directed graph of positive entries in the principal submatrix on observed types is
strongly connected. The entries are not renormalized and no row-sum condition is imposed on the
submatrix. A singleton is connected by its empty path, even if its diagonal entry is zero. -/
def IsIrreducibleOnObserved (P : Matrix ι ι ℝ) (n : ι → ℕ) : Prop :=
  @Quiver.IsStronglyConnected (observedTypes n)
    (Matrix.toQuiver (P.submatrix Subtype.val Subtype.val))

/-- The ordered-sample recursion at rate `θ / 2` per lineage, with `P j i` the probability of
parent type `j` changing to child type `i`. The count vector `n` indexes the probability of any
one fixed order with those counts, not the sum over all orders. The empty word has probability
one and a singleton of type `i` has probability `π i`. The equation for `|n| ≥ 2` sums
coalescences of equal-type pairs and mutations from all possible parent types. Count-vector
subtraction is truncated at zero; terms with an absent child type have zero weight. -/
def SatisfiesSamplingRecursion (P : Matrix ι ι ℝ) (π : ι → ℝ) (θ : ℝ)
    (q : (ι → ℕ) → ℝ) : Prop :=
  q 0 = 1 ∧ (∀ i, q (Pi.single i 1) = π i) ∧
    ∀ n : ι → ℕ, 2 ≤ sampleSize n →
      (sampleSize n : ℝ) * ((sampleSize n : ℝ) - 1 + θ) * q n =
        (∑ i, (n i : ℝ) * ((n i : ℝ) - 1) * q (n - Pi.single i 1)) +
          θ * ∑ i, ∑ j, P j i * (n i : ℝ) * q (n - Pi.single i 1 + Pi.single j 1)

/-- **Leading-order sampling probability under finite-alleles mutation** (Bhaskar, Kamm and Song,
Sections 2–3). Let `P` be an ergodic (primitive) row-stochastic matrix, with stationary probability
vector `π`. For every `θ > 0` the ordered-sample probabilities `q θ` are the unique solution of
`SatisfiesSamplingRecursion`. On ordered words of each length they are nonnegative and sum to one.
Fix a nonempty configuration `n` with `O` observed types. If the positive-transition graph on
those types is strongly connected, then `q θ n = θ^(O - 1) * c + O(θ^O)` as `θ` tends to zero
through positive values, with a positive coefficient `c` independent of `θ`. In particular:

* For one observed type `i`, `c = π i`.
* For two observed types, `c` is `Λ(n)` times the sum of `(nⱼ / |n|) * πⱼ * Pⱼᵢ` over ordered
  pairs of distinct observed types `j, i`.
* For three observed types and detailed balance on those types with respect to the original `π`,
  `c` is `Λ(n)` times the sum over observed types `i` of `(nᵢ / |n|) * πᵢ` times the product of
  `Pᵢⱼ` over the two other observed types `j`. -/
theorem_wanted leadingOrderSamplingProb (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (hErgodic : P.IsPrimitive)
    (hπ : MathlibExt.Probability.FiniteDist.IsDist π) (hStationary : Matrix.vecMul π P = π) :
    ∃ q : ℝ → (ι → ℕ) → ℝ,
      (∀ θ > 0, SatisfiesSamplingRecursion P π θ (q θ) ∧
        (∀ p, SatisfiesSamplingRecursion P π θ p → p = q θ) ∧
        ∀ k : ℕ, MathlibExt.Probability.FiniteDist.IsDist
          (fun w : Fin k → ι => q θ (fun i => (univ.filter fun j => w j = i).card))) ∧
      ∀ (n : ι → ℕ), 0 < sampleSize n → IsIrreducibleOnObserved P n →
        let S := observedTypes n
        ∃ c > 0,
          ((fun θ : ℝ => q θ n - θ ^ (S.card - 1) * c) =O[𝓝[>] (0 : ℝ)]
            (fun θ => θ ^ S.card)) ∧
          (S.card = 1 → ∀ i ∈ S, c = π i) ∧
          (S.card = 2 → c = samplingFactor n *
            ∑ j ∈ S, ∑ i ∈ S.erase j, (n j : ℝ) / sampleSize n * π j * P j i) ∧
          (S.card = 3 → (∀ i ∈ S, ∀ j ∈ S, π i * P i j = π j * P j i) →
            c = samplingFactor n *
              ∑ i ∈ S, (n i : ℝ) / sampleSize n * π i * ∏ j ∈ S.erase i, P i j)

end WantedExt.Biology.PopulationGenetics.Coalescent.FiniteAlleles
