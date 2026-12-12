/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace Cslib.CodingTheory.GMMDS

/-- A `k × n` matrix over a field `F` is an MDS generator if its row span has dimension `k`
over `F` and minimum Hamming distance `n − k + 1`. -/
def IsMDSGenerator {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop := by
  classical
  exact Module.finrank F (LinearCode.ofGenerator G) = k ∧
    (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞)

/-- **Generic matrix with prescribed zeros.** The generic matrix attaining `Z`: prescribed entries
are zero, and every other entry is an independent indeterminate in the field of rational functions
over `F`. -/
noncomputable def genericMatrix (F : Type*) [Field F] {k n : ℕ}
    (Z : Fin k → Finset (Fin n)) :
    Matrix (Fin k) (Fin n) (FractionRing (MvPolynomial (Fin k × Fin n) F)) :=
  fun i j ↦ if j ∈ Z i then 0 else
    algebraMap (MvPolynomial (Fin k × Fin n) F)
      (FractionRing (MvPolynomial (Fin k × Fin n) F)) (MvPolynomial.X (i, j))

/-- **Zero patterns and the GM-MDS condition.** Let `1 ≤ k ≤ n` and prescribe a set `Z i` of
zero columns in each row. Any matrix over a field `F` attaining these prescribed zeros and
generating an MDS code of dimension exactly `k` satisfies `IsAdmissible Z`, namely
`|⋂ i ∈ I, Z i| + |I| ≤ k` for every nonempty row set `I`. Conversely, this condition makes
the generic matrix attaining `Z` an MDS generator of dimension `k` and distance `n - k + 1`.
Attainment permits additional zeros. Genericity is interpreted algebraically: unprescribed
entries are independent indeterminates over `F`, embedded in their rational function field.

Sources: S. H. Dau, W. Song, Z. Dong and C. Yuen, *Balanced sparsest generator matrices for
MDS codes*, ISIT (2013); S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS
conjecture*, FOCS (2018), §1, arXiv:1803.02523. -/
public theorem_wanted zero_pattern_criterion (F : Type*) [Field F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n)) :
    (∀ G : Matrix (Fin k) (Fin n) F,
      (∀ i, ∀ j ∈ Z i, G i j = 0) → IsMDSGenerator G → IsAdmissible Z) ∧
    (IsAdmissible Z → IsMDSGenerator (genericMatrix F Z))

end Cslib.CodingTheory.GMMDS
