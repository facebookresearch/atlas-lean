/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.QuadraticForm.Isotropic
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.Isotropic
public import MathlibExt.NumberTheory.Rat.LocalGlobal
public import MathlibExt.RingTheory.DiscreteValuationRing.Hensel

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.HasseMinkowskiRankFiveWanted

/-- **Hasse–Minkowski in rank at least five from the two ranks below.** Let `n ≥ 5`.
Assume that every diagonal form with nonzero rational coefficients in `n - 2` or `n - 1`
variables that has a nonzero zero over `ℝ` and over `ℚ_[p]` for every prime `p` has a nonzero
zero over `ℚ`. Then every diagonal form with nonzero rational coefficients in `n` variables
that has a nonzero zero over `ℝ` and over every `ℚ_[p]` has a nonzero zero over `ℚ`.

Source: A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT, Fall 2013,
Lecture 11, proof of Theorem 11.12, case `n ≥ 5`, p. 5,
<https://math.mit.edu/classes/18.782/2013fa/LectureNotes11.pdf>;
J.-P. Serre, *A Course in Arithmetic*, Springer, 1973, Chapter IV, §3.2, pp. 41–45. -/
theorem_wanted exists_diagonal_eq_zero_of_rank_ge_five {n : ℕ} (hn : 5 ≤ n)
    (ih : ∀ m : ℕ, (m = n - 2 ∨ m = n - 1) → ∀ b : Fin m → ℚ, (∀ i, b i ≠ 0) →
      (∃ x : Fin m → ℝ, x ≠ 0 ∧ ∑ i, (b i : ℝ) * x i ^ 2 = 0) →
      (∀ (p : ℕ) [Fact p.Prime], ∃ x : Fin m → ℚ_[p], x ≠ 0 ∧
        ∑ i, (b i : ℚ_[p]) * x i ^ 2 = 0) →
      ∃ x : Fin m → ℚ, x ≠ 0 ∧ ∑ i, b i * x i ^ 2 = 0)
    (a : Fin n → ℚ) (ha : ∀ i, a i ≠ 0)
    (hreal : ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ i, (a i : ℝ) * x i ^ 2 = 0)
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧
      ∑ i, (a i : ℚ_[p]) * x i ^ 2 = 0) :
    ∃ x : Fin n → ℚ, x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0

end MathlibExt.NumberTheory.HasseMinkowskiRankFiveWanted
