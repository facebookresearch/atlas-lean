/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.Energy

/-!
# Energy under inversion and negation

The inversion proof is promoted from this repository's formalization of Hanson,
Roche-Newton and Senger, *Convexity, Superquadratic Growth, and Dot Products*
(arXiv:2109.14177v1)
in `FormalizedPapers.Combinatorics.HansonRocheNewtonSenger2021.DotProducts.Growth`.
-/

open scoped Pointwise

namespace Finset

/-- Inverting the second finset preserves multiplicative energy in a commutative group. -/
@[to_additive
/-- Negating the second finset preserves additive energy in an additive commutative group. -/]
public lemma mulEnergy_inv_right {G : Type*} [CommGroup G] [DecidableEq G]
    (s t : Finset G) : s.mulEnergy t⁻¹ = s.mulEnergy t := by
  symm
  rw [mulEnergy, mulEnergy]
  refine card_equiv
    (.prodCongr (.refl _) ((Equiv.prodComm _ _).trans (.prodCongr (.inv _) (.inv _)))) ?_
  rintro ⟨⟨a, c⟩, b, d⟩
  simp [mul_inv_eq_mul_inv_iff_mul_eq_mul, and_comm]

end Finset
