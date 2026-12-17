/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TraceCoordinates

/-! # Trace coordinates for the quadratic extension of the binary field -/

namespace InformationTheory.TraceCoordinatesTests

open Module Polynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev K := ZMod 2
private abbrev L := GaloisField 2 2

private theorem hdim : finrank K L = 2 := GaloisField.finrank 2 (by decide)

-- Unlike a trace-one hypothesis, the theorem applies when the trace of one is zero.
example : Algebra.trace K L 1 = 0 := by
  calc Algebra.trace K L 1 = 2 := by simpa [hdim] using Algebra.trace_algebraMap (S := L) (1 : K)
       _ = 0 := by decide

-- Start from a chosen field basis, then exchange its coordinates. The polynomials must
-- represent this prescribed map, not merely some choice of coordinates on the field.
private noncomputable def φ : L ≃ₗ[K] (Fin 2 → K) :=
  (finBasisOfFinrankEq K L hdim).equivFun.trans (LinearEquiv.funCongrLeft K K (Equiv.swap 0 1))

example : ∃ a : Fin 2 → L, LinearIndependent K a ∧ ∀ i,
    let P : L[X] := C (a i) * X + (C (a i) * X) ^ 2
    (∀ z, φ z i = Algebra.trace K L (a i * z) ∧ algebraMap K L (φ z i) = P.eval z) ∧
      P.coeff 2 = a i ^ 2 ∧ a i ^ 2 ≠ 0 ∧ P.degree = 2 := by
  obtain ⟨a, ha, h⟩ := exists_trace_coordinate_polynomials φ
  refine ⟨a, ha, fun i ↦ ?_⟩
  have hcard : Nat.card K = 2 := Nat.card_eq_fintype_card.trans (ZMod.card 2)
  simpa [hcard, Finset.sum_range_succ] using h i

end InformationTheory.TraceCoordinatesTests
