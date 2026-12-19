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

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Algebra.Star.StarAlgHom

/-!
# Unitary transport of a nonunital Hilbert-space representation

A unitary U:H→K transports the representation φ to a↦Uφ(a)U* on K.
Both Hilbert spaces retain their original norms and are complete. The
coefficient algebra may be nonunital; a representation of a unital algebra
is also allowed to be nonunital. The transport is computed from the given
unitary and the given representation.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace NonUnitalStarAlgHom

universe uA uH uK

variable {A : Type uA} [NonUnitalCStarAlgebra A]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a nonunital complex C-star algebra A, complete complex Hilbert spaces H,K
and a unitary U:H→K, transport the given possibly degenerate nonunital
representation to a↦Uφ(a)U* on K with its original norm. -/
def hilbertConjugate (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (U : H ≃ₗᵢ[ℂ] K) :
    A →⋆ₙₐ[ℂ] (K →L[ℂ] K) :=
  U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp phi

/-- For complete complex Hilbert spaces H,K, a nonunital complex C-star algebra A,
a given nonunital representation φ and unitary U:H→K, the transported
coefficient operator is the unitary conjugate of φ(a). -/
theorem hilbertConjugate_apply (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (U : H ≃ₗᵢ[ℂ] K) (a : A) :
    phi.hilbertConjugate U a = U.conjStarAlgEquiv (phi a) := rfl

/-- For complete complex Hilbert spaces H,K and a nonunital representation of a
complex C-star algebra A, transport along unitary U:H→K has action
y↦U(φ(a)(U.symm(y))) on K. -/
theorem hilbertConjugate_apply_apply (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (U : H ≃ₗᵢ[ℂ] K) (a : A) (y : K) :
    phi.hilbertConjugate U a y = U (phi a (U.symm y)) := rfl

/-- For complete complex Hilbert spaces H,K, a nonunital complex C-star algebra A,
a given nonunital representation φ and unitary U:H→K, U intertwines φ(a)
with its transported operator on every vector of H. -/
theorem hilbertConjugate_intertwine (phi : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (U : H ≃ₗᵢ[ℂ] K) (a : A) (x : H) :
    U (phi a x) = phi.hilbertConjugate U a (U x) := by
  rw [hilbertConjugate_apply_apply, LinearIsometryEquiv.symm_apply_apply]

end NonUnitalStarAlgHom
