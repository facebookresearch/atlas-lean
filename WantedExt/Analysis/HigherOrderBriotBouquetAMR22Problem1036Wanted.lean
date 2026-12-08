/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Solutions of F(y⁽ⁿ⁾, y) = 0 outside the class W (Hayman–Lingham Problem 1.36)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 1.36 (A. Eremenko):
let `F` be a polynomial in two variables and `y` a meromorphic solution of `F(y⁽ⁿ⁾, y) = 0`; must
`y` be an elliptic function, a rational function of exponentials, or a rational function?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import MathlibExt.Analysis.Complex.HigherOrderBriotBouquet

@[expose] public section

namespace MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 1.36 (A. Eremenko). UnsolvedMath record UM-02301036
(`AMR-022-1036`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

'A rational function of exponentials' is read as Eremenko–Liao–Ng's class `W` (doubly periodic
functions, rational functions, and `R(e^{az})` with `R` rational), the reading of the list's Update
1.36 ('neither rational, nor a rational function of an exponential'). The target restricts the claim
to entire solutions, which are meromorphic, so its refutation also refutes the claim for meromorphic
solutions. `n ≥ 1` and `F ≠ 0` (for `n = 0` or `F = 0` every function is a solution). For an entire
`y` the identities defining `W` are required away from the zeros of the denominator; `a ≠ 0` keeps
those zeros discrete (`a = 0` gives constants, already rational). Eremenko–Liao–Ng's positive result
(every meromorphic solution with at least one pole lies in `W`) is not formalized.
-/

end MathlibExt.Analysis.HigherOrderBriotBouquetAMR22Problem1036Wanted
