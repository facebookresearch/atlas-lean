/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.AlgebraicCoefficientFiber

open MvPolynomial

-- The open condition is genuine even when the original tuple is transcendental and there are
-- no prescribed ratios. One must get a nonzero point, not merely a point of the affine line.
example {E : Type*} [Field E] [CharZero E] {t : E} (ht : t ≠ 0) :
    ∃ z : AlgebraicClosure ℚ, z ≠ 0 ∧ ∀ p : MvPolynomial Unit ℚ,
      aeval (fun _ => t) p = 0 → aeval (fun _ => z) p = 0 := by
  obtain ⟨a, ha, _, _, he⟩ := exists_algebraic_point_preserving_ratios (k := ℚ)
    (fun _ : Unit => t) (ι := Empty) Empty.elim Empty.elim Empty.elim (X ())
    (by simpa using ht) (fun i => i.elim) (fun i => i.elim)
  exact ⟨a (), by simpa using ha, fun p hp => by simpa using he p hp⟩
