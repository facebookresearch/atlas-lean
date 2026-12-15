/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.LagrangeInversion

namespace PowerSeries.LagrangeInversion

open PowerSeries

/-- The power form over `ℚ`: `N [y^N] A^m = m [u^(N-m)] Φ^N`. -/
example {Φ A : ℚ⟦X⟧} (hA0 : constantCoeff A = 0) (hA : A = X * subst A Φ) {N m : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    (N : ℚ) * coeff N (A ^ m) = m * coeff (N - m) (Φ ^ N) :=
  coeff_pow_mul_eq hA0 hA N m hm hmN

/-- The form for an arbitrary `H` over `ℚ`. -/
example {Φ A : ℚ⟦X⟧} (hA0 : constantCoeff A = 0) (hA : A = X * subst A Φ) (H : ℚ⟦X⟧) {N : ℕ}
    (hN : 1 ≤ N) :
    (N : ℚ) * coeff N (subst A H) = coeff (N - 1) (d⁄dX H * Φ ^ N) :=
  coeff_subst_mul_eq hA0 hA H hN

/-- `Φ = 1` gives `A = X`, so the power form at `m = N = 1` reads `1 · [y] X = 1 · [u⁰] 1`. -/
example : (1 : ℚ) * coeff 1 ((X : ℚ⟦X⟧) ^ 1) = 1 * coeff (1 - 1) ((1 : ℚ⟦X⟧) ^ 1) := by
  simp

end PowerSeries.LagrangeInversion
