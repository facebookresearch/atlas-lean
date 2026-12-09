/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime

/-! # Strong Lucas pseudoprimes are Euler–Lucas pseudoprimes

This module proves `isEulerLucasPseudoprime_of_isStrongLucasPseudoprime`: every strong Lucas
pseudoprime is an Euler–Lucas pseudoprime. It is `MetaMathlibExt.isEulerLucasPseudoprime_of_strong`,
proved as the first step towards Theorem 3.19 in the sibling module
`LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime`.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25
  (2025), Article A107, pp. 1–32, Theorem 3.12.
-/

namespace MetaMathlibExt

/-- **Strong Lucas pseudoprimes are Euler–Lucas pseudoprimes.** Let $P$ and $Q \ne 0$ be
integers. Every strong Lucas pseudoprime with parameters $P$ and $Q$ is an Euler–Lucas
pseudoprime with parameters $P$ and $Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.12 (`integers-2025-A107-thm-3-12`). -/
public theorem isEulerLucasPseudoprime_of_isStrongLucasPseudoprime
    (L : LucasSequenceParams) (N : ℕ) (h : IsStrongLucasPseudoprime L N) :
    IsEulerLucasPseudoprime L N :=
  isEulerLucasPseudoprime_of_strong L N h

end MetaMathlibExt
