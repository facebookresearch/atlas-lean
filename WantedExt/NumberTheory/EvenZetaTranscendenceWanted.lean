/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
import MathlibExt.NumberTheory.Lindemann

@[expose] public section

namespace MathlibExt.NumberTheory.EvenZetaTranscendenceWanted

/-- For every integer `m ≥ 1`, the real value `ζ(2m)` is transcendental over `ℚ` and hence
irrational; equivalently, every nonzero polynomial over `ℚ` evaluates nonzero at this value.
Positive integer indices are represented by `m : ℕ` with `1 ≤ m`, and the real zeta value
is represented by the real part of `riemannZeta`.

Source: S. Fischler, J. Sprang and W. Zudilin,
[*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X),
*Compositio Mathematica* 155 (2019), introduction, first paragraph. -/
public theorem_wanted transcendental_riemannZeta_two_mul_nat (m : ℕ) (hm : 1 ≤ m) :
    Transcendental ℚ (riemannZeta (2 * (m : ℂ))).re ∧
      Irrational (riemannZeta (2 * (m : ℂ))).re ∧
      ∀ P : Polynomial ℚ, P ≠ 0 →
        Polynomial.aeval (riemannZeta (2 * (m : ℂ))).re P ≠ 0

end MathlibExt.NumberTheory.EvenZetaTranscendenceWanted
