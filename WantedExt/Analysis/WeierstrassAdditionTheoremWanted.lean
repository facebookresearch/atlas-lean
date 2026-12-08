/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

namespace MathlibExt.Analysis.WeierstrassAdditionTheoremWanted

open scoped PeriodPair

/-- **The addition theorem for the Weierstrass function.** Let `L` be a period pair with
lattice `Λ = ℤ ω₁ + ℤ ω₂`, Weierstrass function `℘` and derivative `℘'`. For `w ∉ Λ` and
`z ∉ Λ` with `z + w ∉ Λ` and `z - w ∉ Λ`,

`℘(z + w) = 1 / 4 * ((℘'(z) - ℘'(w)) / (℘(z) - ℘(w))) ^ 2 - ℘(z) - ℘(w)`.

Source: NIST Digital Library of Mathematical Functions, §23.10(i), equation 23.10.1
(https://dlmf.nist.gov/23.10). -/
theorem_wanted weierstrass_addition_theorem
    (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    ℘[L] (z + w) = 1 / 4 * ((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) ^ 2
      - ℘[L] z - ℘[L] w

end MathlibExt.Analysis.WeierstrassAdditionTheoremWanted
