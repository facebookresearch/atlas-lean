/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Orthogonal

/-!
# Finite sums of orthogonal star projections

In a nonunital semiring with star-ring laws, let `p_i` be star projections indexed by a finite
subset `s`. If `p_i p_j=0` for distinct `i,j ∈ s`, then `Σ_i∈s p_i` is a star projection.

Only algebraic multiplication, addition and involution are used. The index type may be
arbitrary, and the empty finite sum is allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace IsStarProjection

universe u v

variable {R : Type u} [NonUnitalSemiring R] [StarRing R] {I : Type v}

/-- **Star projection from a finite orthogonal sum.** Let `R` be a nonunital semiring with
star-ring involution, `I` any index type, `s : Finset I` and `p : I → R`. If each `p_i`
with `i∈s` satisfies `p_i²=p_i`, `p_i*=p_i`, and `p_i p_j=0` for distinct indices in `s`,
then `Σ_i∈s p_i` is also a star projection. The empty sum is included. -/
@[deprecated "Use `IsStarProjection.sum`." (since := "2026-12-15")]
theorem finset_sum_of_pairwise_mul_eq_zero (s : Finset I) (p : I → R)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horthogonal : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) :
    IsStarProjection (∑ i ∈ s, p i) :=
  IsStarProjection.sum hp fun i hi j hj hij =>
    ((hp i hi).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hp j hj).isSelfAdjoint).mpr
      (horthogonal i hi j hj hij)

end IsStarProjection
