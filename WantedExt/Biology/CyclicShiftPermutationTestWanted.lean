/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Resampling.CyclicShiftTest
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Cyclic-shift testing for recurrent genomic aberrations

The matrix and statistic definitions are those of
`MathlibExt.Probability.Statistics.CyclicShift`. The observed matrix is fixed; only the
resampled offsets are random. A uniform vector of row offsets has independent uniform
coordinates by `ProbabilityTheory.uniformOn_pi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.Statistics.CyclicShift

namespace WantedExt.Biology.CyclicShiftPermutationTestWanted

open scoped Classical in
/-- **Cyclic-shift permutation test.** For a fixed matrix with entries in an allowed real set
and a positive number of markers, independent uniform vectors of row offsets give the
uniform probability law on distinct shifted matrices, including when shifts collide. Its
event probabilities are orbit fractions; for injective shifting the denominator is `m ^ n`.
The inclusive upper-tail Monte Carlo estimate converges in probability to that law's tail.
The sample count is written `N + 1` to enforce positivity: the estimate is exactly the maximum
of the exceedance fraction and the reciprocal sample count, with ties included.

A common local column map followed by a cyclically invariant aggregation is invariant under
a common shift of all rows. The maximum column sum is such a statistic, and the procedure
tests this single global maximum over markers. Measurability of the draws is included in
`HasLaw`; the statistic itself needs no measurability assumption on the ambient matrix space
because the observed matrix and its finite orbit are fixed.

Source: V. Walter, F. A. Wright and A. B. Nobel, *Consistent Testing for Recurrent Genomic
Aberrations*, arXiv:1403.1876 (2014), Section 2.
https://doi.org/10.48550/arXiv.1403.1876 -/
public theorem_wanted cyclicShiftPermutationTest
    {n m : ℕ} [NeZero m] (A : Set ℝ) (X : Fin n → Fin m → ℝ)
    (hX : ∀ i j, X i j ∈ A) (T : (Fin n → Fin m → ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℕ → Ω → Fin n → Fin m) (hind : iIndepFun K P)
    (hlaw : ∀ l, HasLaw (K l) (uniformOn (Set.univ : Set (Fin n → Fin m))) P) :
    let Q := uniformOn (orbit X : Set (Fin n → Fin m → ℝ))
    (∀ k i j, shift k X i j ∈ A) ∧
      IsProbabilityMeasure Q ∧
      (uniformOn (Set.univ : Set (Fin n → Fin m))).map (fun k => shift k X) =
        Q ∧
      (∀ E : Set (Fin n → Fin m → ℝ),
        Q.real E =
          (((orbit X).filter (fun Y => Y ∈ E)).card : ℝ) / (orbit X).card) ∧
      (Function.Injective (fun k => shift k X) → ∀ E : Set (Fin n → Fin m → ℝ),
        Q.real E =
          (((orbit X).filter (fun Y => Y ∈ E)).card : ℝ) / (m ^ n : ℕ)) ∧
      (∀ (N : ℕ) (ω : Ω), monteCarlo T X (fun i : Fin (N + 1) => K i ω) =
        max (((Finset.univ.filter (fun i : Fin (N + 1) =>
          T X ≤ T (shift (K i ω) X))).card : ℝ) / (N + 1)) (1 / (N + 1))) ∧
      TendstoInMeasure P
        (fun N ω => monteCarlo T X (fun i : Fin (N + 1) => K i ω)) atTop
        (fun _ => Q.real {Y | T X ≤ T Y}) ∧
      (∀ (β : Type*) (h : (Fin n → ℝ) → β) (g : (Fin m → β) → ℝ),
        (∀ y k, g (fun j => y (j + k)) = g y) →
          SynchronizedInvariant (fun Y => g (fun j => h (fun i => Y i j)))) ∧
      SynchronizedInvariant (maxColumnSum (n := n) (m := m))

end WantedExt.Biology.CyclicShiftPermutationTestWanted
