/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.LinearCode
public import CSLibExt.Coding.GMMDSGenericMinor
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

/-- **MDS generators satisfy the GM-MDS condition.** Let `0 < k ≤ n`, let `F` be any field, and
prescribe a set `Z i` of zero columns in each of the `k` rows. If a generator matrix over `F` is
zero at every prescribed entry and its row code has dimension `k` and minimum distance
`n - k + 1`, then `Z` satisfies the GM-MDS condition.

Source: S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, §1,
<https://arxiv.org/abs/1803.02523>. -/
theorem_wanted admissible_of_mds_generator {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n))
    (G : Matrix (Fin k) (Fin n) F) (hZ : ∀ i, ∀ j ∈ Z i, G i j = 0)
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k)
    (hdist : (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞)) :
    IsAdmissible Z

end Cslib.CodingTheory.GMMDS
