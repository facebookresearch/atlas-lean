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
public import CSLibExt.InformationTheory.GMMDSZeroPatternsAdmissibleOfMdsGenerator

/-!
# The zero-pattern criterion for MDS generators

`Cslib.CodingTheory.GMMDS.admissible_of_mds_generator` is proved in
`CSLibExt.InformationTheory.GMMDSZeroPatternsAdmissibleOfMdsGenerator`. Sufficiency asserts that all
maximal minors of the generic matrix respecting the zeros are nonzero polynomials. Over the
rational function field this gives an MDS generator. It does not require specializing the
parameters in the ground field or choosing Reed–Solomon evaluation points in a small field.

## References

* S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018,
  §1 (the MDS condition and generic realization), <https://arxiv.org/abs/1803.02523>.
-/

public section

namespace Cslib.CodingTheory.GMMDS

/-- **Maximal minors of the generic matrix of a GM-MDS pattern.** Let `0 < k ≤ n`, let `F` be any
field, and let the zero pattern `Z` satisfy the GM-MDS condition. In the generic matrix over
`MvPolynomial (Fin k × Fin n) F`, whose prescribed entries are zero and whose other entries are
distinct variables, every `k`-column minor is a nonzero polynomial.

Source: S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, §1,
<https://arxiv.org/abs/1803.02523>. -/
theorem_wanted det_generic_submatrix_ne_zero (F : Type*) [Field F] {k n : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n)) (hZ : IsAdmissible Z)
    (cols : Fin k ↪ Fin n) :
    let G : Matrix (Fin k) (Fin n) (MvPolynomial (Fin k × Fin n) F) :=
      Matrix.of fun i j ↦ if j ∈ Z i then 0 else MvPolynomial.X (i, j)
    (G.submatrix id cols).det ≠ 0

end Cslib.CodingTheory.GMMDS
