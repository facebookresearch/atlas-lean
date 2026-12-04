/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import MathlibExt.NumberTheory.ErdosStrausDivisorPatterns

/-!
# Divisor criteria for Erdős–Straus solutions with prime denominator

Statement-only target from Kyle Bradford, *Elementary Patterns from the Erdős-Straus
Conjecture*, INTEGERS 25 (2025), Article A54 (text checked against arXiv:2403.16047v1,
Proposition 4). Equation (1) is `4/p = 1/x + 1/y + 1/z`. The bounds `⌈p/4⌉ ≤ x ≤ ⌈p/2⌉`
are written `(p + 3) / 4 ≤ x ≤ (p + 1) / 2` in `ℕ`. The paper's type II
`z = p(x + x²/d)/(4x - p)` is stated in the equivalent division-free form
`(4x - p) d z = p x (x + d)`.

The type I divisor criteria, sufficient (`erdosStraus_typeI_of_dvd_sq`) and necessary
(`erdosStraus_typeI_exists_dvd_sq`), are proved in
`MathlibExt.NumberTheory.ErdosStrausDivisorPatterns`, which this module imports.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
