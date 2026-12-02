/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.MvPolynomial.Basic
import Batteries.Util.ProofWanted

/-!
# The zero-pattern criterion for MDS generators

Necessity concerns an arbitrary generator over any field. Sufficiency asserts that all
maximal minors of the generic matrix respecting the zeros are nonzero polynomials. Over the
rational function field this gives an MDS generator. It does not require specializing the
parameters in the ground field or choosing Reed–Solomon evaluation points in a small field.

## References

* S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018,
  §1 (the MDS condition and generic realization), <https://arxiv.org/abs/1803.02523>.
-/

public section

namespace Cslib.CodingTheory.GMMDS

/-- Every dimension-$k$ generator attaining the Singleton distance satisfies the intersection
inequalities for its prescribed zeros, over any ground field. -/
theorem_wanted admissible_of_mds_generator {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n))
    (G : Matrix (Fin k) (Fin n) F) (hZ : ∀ i, ∀ j ∈ Z i, G i j = 0)
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k)
    (hdist : (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞)) :
    IsAdmissible Z

/-- For an admissible pattern, set each prescribed entry to zero and put an independent
variable in every other entry. Each maximal minor of this matrix is a nonzero polynomial,
so over the rational function field every $k$ columns are linearly independent. -/
theorem_wanted det_generic_submatrix_ne_zero {F : Type*} [Field F] {k n : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n)) (hZ : IsAdmissible Z)
    (cols : Fin k ↪ Fin n) :
    let G : Matrix (Fin k) (Fin n) (MvPolynomial (Fin k × Fin n) F) :=
      Matrix.of fun i j ↦ if j ∈ Z i then 0 else MvPolynomial.X (i, j)
    (G.submatrix id cols).det ≠ 0

end Cslib.CodingTheory.GMMDS
