/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOnePresentation

/-!
# Vanishing degree-two relations for a free rank-one Lie algebra

A linear equivalence from the scalar module to the Lie algebra makes
every Lie element a scalar multiple of one generator. Alternation
kills the Lie bracket, and the two coefficient-action terms in each
degree-two relation cancel. This proves that the actual relation span
and second differential vanish, without a coefficient flatness input.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable (e : R ≃ₗ[R] L)

/-- Every element of a free rank-one Lie algebra is a scalar multiple of the chosen generator. -/
theorem cyclicGenerator_scalar (r : R) : e r = r • e 1 := by
  rw [← e.map_smul]
  simp only [smul_eq_mul, mul_one]

/-- Alternation forces the bracket of a free rank-one Lie algebra to vanish. -/
theorem cyclic_lie_zero (x y : L) : ⁅x, y⁆ = 0 := by
  obtain ⟨r, rfl⟩ := e.surjective x
  obtain ⟨s, rfl⟩ := e.surjective y
  rw [cyclicGenerator_scalar R L e r, cyclicGenerator_scalar R L e s,
    smul_lie, lie_smul, lie_self,
    smul_zero, smul_zero]

/-- Every explicit coefficient relation vanishes over a free rank-one Lie algebra. -/
theorem cyclic_relationTensor_zero (x y : L) (m : M) :
    relationTensor R L M x y m = 0 := by
  obtain ⟨r, rfl⟩ := e.surjective x
  obtain ⟨s, rfl⟩ := e.surjective y
  rw [relationTensor, cyclic_lie_zero R L e, TensorProduct.zero_tmul, zero_add]
  simp only [cyclicGenerator_scalar R L e r, cyclicGenerator_scalar R L e s,
    smul_lie, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul]
  rw [mul_comm, sub_self]

/-- The actual native relation span is zero, with arbitrary Lie coefficients. -/
theorem cyclic_relationSpan_eq_bot : relationSpan R L M = ⊥ := by
  apply Submodule.span_eq_bot.mpr
  rintro _ ⟨p, rfl⟩
  apply Subtype.ext
  exact cyclic_relationTensor_zero R L M e p.1 p.2.1 p.2.2

/-- The tensor-coordinate second boundary vanishes as an actual linear map. -/
theorem cyclic_boundaryToTensor_zero : boundaryToTensor R L M = 0 := by
  ext p
  have hp := boundaryRange_le_relationSpan R L M (LinearMap.mem_range_self _ p)
  rw [cyclic_relationSpan_eq_bot R L M e, Submodule.mem_bot] at hp
  exact hp

/-- The actual native second coefficient differential is zero. -/
theorem cyclic_d_two_zero : (coefficientComplex R L M).d 2 1 = 0 := by
  ext p
  apply (oneEquiv R L M).injective
  have h := congrArg (fun f => (f p).val) (cyclic_boundaryToTensor_zero R L M e)
  simpa only [map_zero] using h

end ChevalleyEilenberg.CoefficientHomologyOne
