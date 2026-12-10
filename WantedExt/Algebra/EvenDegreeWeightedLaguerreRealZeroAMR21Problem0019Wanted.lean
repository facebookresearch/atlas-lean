/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A real zero of p or of G₁ in even degree (Shapiro, Conjecture 12)

B. Shapiro, Problems around polynomials, Conjecture 12: for any real polynomial `p(x)` of even
degree `k`, `#_r[(k - 1)(p′(x))² - k p(x) p″(x)] + #_r p(x) > 0` (`#_r`: number of real zeros).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZero

@[expose] public section

namespace MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted

/-!
Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 12 (B. Shapiro). UnsolvedMath record UM-02200019
(`AMR-021-0019`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Even degree `k ≥ 4`. In degree 2 the statement fails for a trivial reason: for `p = x² + bx + c`
with `b² < 4c`, `G₁ = (2x + b)² - 4p = b² - 4c` is a negative constant, so neither `p` nor `G₁` has
a real zero (e.g. `p = x² + 1`, `G₁ = -4`); the conjecture rests on experiments up to degree 6, and
its refutation by Katkova–Tyaglov–Vishnyakova (who state it for even `n ≥ 2`) is in every even
degree `n ≥ 4`, so the target is that range. Real zeros are counted with multiplicity (`roots`); the
counterexample has no real zeros at all.
-/

open Polynomial

end MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted
