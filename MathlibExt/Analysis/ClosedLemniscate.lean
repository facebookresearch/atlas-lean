/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Closed lemniscates of complex polynomials

The closed lemniscate `{z : |f(z)| ≤ 1}` of a complex polynomial `f`, the set whose large
components Erdős Problem 511 counts.

## References

* T. F. Bloom, *Erdős Problems*, Problem #511, <https://www.erdosproblems.com/511>.
-/

@[expose] public section

namespace MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511Wanted

/-- The closed lemniscate `{z : |f(z)| ≤ 1}` of a complex polynomial `f`. -/
def closedLemniscate (f : Polynomial ℂ) : Set ℂ :=
  {z | ‖f.eval z‖ ≤ 1}

end MathlibExt.Analysis.LemniscateLargeComponentsErdosProblem511Wanted
