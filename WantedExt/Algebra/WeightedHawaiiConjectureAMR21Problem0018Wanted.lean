/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Hawaii conjecture for G₁ (Shapiro, Conjecture 11)

B. Shapiro, Problems around polynomials, Conjecture 11: for any real polynomial `p(x)` of degree `k`
with simple real zeros, `#_r[(k - 1)(p′(x))² - k p(x) p″(x)] ≤ #_nr p(x)`, i.e. the Hawaii
conjecture holds for `G₁(x)` as well (`#_r`, `#_nr`: numbers of real and non-real zeros).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal
public import MathlibExt.Algebra.WeightedHawaiiConjecture

@[expose] public section

namespace MathlibExt.Algebra.WeightedHawaiiConjectureAMR21Problem0018Wanted

/-!
Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 11 (B. Shapiro). UnsolvedMath record UM-02200018
(`AMR-021-0018`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

As in Shapiro's statement of the Hawaii conjecture ('any real polynomial with simple real zeros (and
arbitrary complex-conjugate pairs of zeros)'), `p` ranges over real polynomials all of whose real
zeros are simple (`p.roots.Nodup`), with arbitrary non-real zeros. Zeros are counted with
multiplicity, as in the Hawaii conjecture and in Tyaglov–Atia and Katkova–Tyaglov–Vishnyakova
(`Z_R`, `Z_C` count multiplicities); the counterexamples below rely on it. The non-real zeros of `p`
are its complex roots with non-zero imaginary part. The degree is `k ≥ 2` as in
Katkova–Tyaglov–Vishnyakova's Conjecture 1.4 (for `k ≤ 1` the polynomial `G₁` vanishes).
-/

open Polynomial

end MathlibExt.Algebra.WeightedHawaiiConjectureAMR21Problem0018Wanted
