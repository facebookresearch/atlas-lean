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

/-- **GM-MDS zero-pattern criterion for maximal minors.** Let `0 < k ≤ n` and prescribe a set
of zero columns in each of the `k` rows. If a generator matrix realizes these zeros and its
row code has dimension `k` and minimum distance `n - k + 1`, the pattern is admissible.
Conversely, if the pattern is admissible, every `k`-column minor of the generic matrix is a
nonzero polynomial: its prescribed entries are zero and its other entries are distinct variables.

Source: S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, §1,
<https://arxiv.org/abs/1803.02523>. -/
theorem_wanted zeroPatternCriterion {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n)) :
    (∀ G : Matrix (Fin k) (Fin n) F, (∀ i, ∀ j ∈ Z i, G i j = 0) →
      Module.finrank F (LinearCode.ofGenerator G) = k →
      (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞) → IsAdmissible Z) ∧
    (IsAdmissible Z → ∀ cols : Fin k ↪ Fin n,
      let G : Matrix (Fin k) (Fin n) (MvPolynomial (Fin k × Fin n) F) :=
        Matrix.of fun i j ↦ if j ∈ Z i then 0 else MvPolynomial.X (i, j)
      (G.submatrix id cols).det ≠ 0)

end Cslib.CodingTheory.GMMDS
