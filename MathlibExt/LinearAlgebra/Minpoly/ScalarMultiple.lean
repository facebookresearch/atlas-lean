/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.PowerBasis

/-!
# Minimal polynomial of a scalar multiple of an operator

Multiplying an operator by a nonzero scalar rescales the roots of its minimal polynomial without
changing their multiplicities or its degree.

## Main results

* `Module.End.minpoly_smul_of_ne_zero`: the minimal polynomial of a nonzero scalar multiple is
  the rescaled minimal polynomial of the original operator.
-/

public section

open Polynomial

namespace Module.End

/-- **Minimal polynomial of a scalar multiple.** Let $T$ be an endomorphism over a field $K$,
let $c$ be a nonzero scalar, and write $p$ for the minimal polynomial of $T$. The minimal
polynomial of $cT$ is the polynomial $c^d p(X/c)$, where $d$ is the degree of $p$ when $p$ is
nonzero. If no nonzero polynomial annihilates $T$, the minimal polynomials of both operators
are zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 18, p. 152](https://linear.axler.net/LADR4e.pdf#page=166), for finite-dimensional
real or complex vector spaces. The extension to arbitrary fields and dimensions is derived here. -/
theorem minpoly_smul_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) {c : K} (hc : c ≠ 0) : minpoly K (c • T) = (minpoly K T).scaleRoots c := by
  by_cases hT : IsIntegral K T
  · let p := minpoly K T
    have hp : p.Monic := minpoly.monic hT
    apply minpoly.eq_of_linearIndependent K _ ((monic_scaleRoots_iff c).mpr hp) _ p.natDegree
    · rw [degree_scaleRoots, degree_eq_natDegree hp.ne_zero]
    · let w (i : Fin p.natDegree) : Kˣ := Units.mk0 c hc ^ (i : ℕ)
      have hi := (linearIndependent_pow (K := K) T).units_smul w
      change LinearIndependent K (fun i : Fin p.natDegree ↦ (w i : K) • T ^ (i : ℕ)) at hi
      simpa only [w, Units.val_pow_eq_pow_val, Units.val_mk0, smul_pow] using hi
    · simpa only [Algebra.smul_def] using
        (scaleRoots_aeval_eq_zero (r := c) (minpoly.aeval K T))
  · have hscaled : ¬ IsIntegral K (c • T) := fun h ↦ hT (by
      simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹)
    rw [minpoly.eq_zero hT, minpoly.eq_zero hscaled, zero_scaleRoots]

end Module.End
