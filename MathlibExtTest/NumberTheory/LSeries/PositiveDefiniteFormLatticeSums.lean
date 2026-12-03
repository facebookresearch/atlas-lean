/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.PositiveDefiniteFormLatticeSums

/-!
# Lattice sums of a positive definite binary form: API checks

The four conjuncts for the form `x² + x y + y²` (discriminant `-3`) at `s = 2`.
-/

@[expose] public section

open MetaMathlibExt

/-- Summability for `x² + x y + y²` at `s = 2`. -/
example : Summable (fun p : ℤ × ℤ =>
    ((1 * p.1 ^ 2 + 1 * p.1 * p.2 + 1 * p.2 ^ 2 : ℤ) : ℂ) ^ (-(2 : ℂ))) :=
  (positiveDefiniteForm_latticeSums (a := 1) (b := 1) (c := 1) (by norm_num) (by norm_num)
    (s := 2) (by norm_num)).1

/-- The sum over all pairs is `ζ(4)` times the sum over the coprime pairs. -/
example : ∑' p : ℤ × ℤ, ((1 * p.1 ^ 2 + 1 * p.1 * p.2 + 1 * p.2 ^ 2 : ℤ) : ℂ) ^ (-(2 : ℂ)) =
    riemannZeta (2 * 2) * ∑' p : ℤ × ℤ, {p : ℤ × ℤ | IsCoprime p.1 p.2}.indicator
      (fun p => ((1 * p.1 ^ 2 + 1 * p.1 * p.2 + 1 * p.2 ^ 2 : ℤ) : ℂ) ^ (-(2 : ℂ))) p :=
  (positiveDefiniteForm_latticeSums (a := 1) (b := 1) (c := 1) (by norm_num) (by norm_num)
    (s := 2) (by norm_num)).2.2.1

#check @positiveDefiniteForm_latticeSums
