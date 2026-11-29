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

public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Diagonal operators on Hilbert sums

A bounded family of operators acts diagonally on the canonical Hilbert sum.
The diagonal preserves addition, complex scalars, products, and adjoints, and
its norm is bounded by the family norm. Adjoint preservation requires complete
Hilbert fibres. The family index may be arbitrary or empty, and fibres may be zero.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ENNReal

namespace lp

universe uI uH
variable {I : Type uI} {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- For an arbitrary family of complex inner product spaces Hᵢ, a bounded family Tᵢ of operators
defines a diagonal operator on lp H 2. It sends each vector coordinate zᵢ to Tᵢ(zᵢ).
Completeness is not required. -/
def operatorDiagonal (T : lp (fun i => H i →L[ℂ] H i) ∞) :
    lp H 2 →L[ℂ] lp H 2 :=
  lp.mapCLM 2 (fun i => T i) (norm_nonneg T)
    (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero T i)

/-- For a bounded operator family on complex inner product spaces Hᵢ, a vector z in lp H 2, and
any index i, the diagonal operator has coordinate Tᵢ(zᵢ) at i. -/
@[simp]
theorem operatorDiagonal_apply (T : lp (fun i => H i →L[ℂ] H i) ∞)
    (z : lp H 2) (i : I) : operatorDiagonal T z i = T i (z i) :=
  rfl

/-- For an arbitrary family of complex inner product spaces and a bounded operator family T, the
operator norm of the diagonal on lp H 2 is at most the lp∞ norm of T. -/
theorem norm_operatorDiagonal_le (T : lp (fun i => H i →L[ℂ] H i) ∞) :
    ‖operatorDiagonal T‖ ≤ ‖T‖ :=
  lp.norm_mapCLM_le 2 (fun i => T i) (norm_nonneg T)
    (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero T i)

/-- For any family of complex inner product spaces, the zero bounded operator family induces the
zero operator on lp H 2. This includes an empty family index. -/
@[simp]
theorem operatorDiagonal_zero :
    operatorDiagonal (0 : lp (fun i => H i →L[ℂ] H i) ∞) = 0 := by
  ext z i
  rfl

/-- For two bounded operator families S and T on the same complex inner product spaces, the
diagonal of S + T is the sum of their diagonal operators on lp H 2. -/
theorem operatorDiagonal_add (S T : lp (fun i => H i →L[ℂ] H i) ∞) :
    operatorDiagonal (S + T) = operatorDiagonal S + operatorDiagonal T := by
  ext z i
  simp only [operatorDiagonal_apply, lp.coeFn_add, Pi.add_apply,
    ContinuousLinearMap.add_apply]

/-- For complex inner product spaces Hᵢ, a bounded operator family T, and c ∈ ℂ, the diagonal of c
• T is c times the diagonal operator on lp H 2. -/
theorem operatorDiagonal_smul (c : ℂ) (T : lp (fun i => H i →L[ℂ] H i) ∞) :
    operatorDiagonal (c • T) = c • operatorDiagonal T := by
  ext z i
  simp only [operatorDiagonal_apply, lp.coeFn_smul, Pi.smul_apply,
    ContinuousLinearMap.smul_apply]

/-- For two bounded families of endomorphisms of complex inner product spaces, the diagonal sends
their pointwise operator product to composition on lp H 2. -/
theorem operatorDiagonal_mul (S T : lp (fun i => H i →L[ℂ] H i) ∞) :
    operatorDiagonal (S * T) = operatorDiagonal S * operatorDiagonal T := by
  ext z i
  rfl

variable [∀ i, CompleteSpace (H i)]

/-- For an arbitrary family of complete complex inner product spaces and a bounded operator family
T, taking the diagonal commutes with adjoints on lp H 2. -/
theorem operatorDiagonal_star (T : lp (fun i => H i →L[ℂ] H i) ∞) :
    operatorDiagonal (star T) = star (operatorDiagonal T) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  change (∑' i, inner ℂ (star (T i) (x i)) (y i)) =
    ∑' i, inner ℂ (x i) (T i (y i))
  apply tsum_congr
  intro i
  exact ContinuousLinearMap.adjoint_inner_left (T i) (y i) (x i)

/-- For an arbitrary family of complete complex inner product spaces, taking the diagonal defines
a nonunital complex star-algebra homomorphism from bounded operator families to operators on
lp H 2. Zero fibres are allowed. -/
def operatorDiagonalStarAlgHom :
    lp (fun i => H i →L[ℂ] H i) ∞ →⋆ₙₐ[ℂ] (lp H 2 →L[ℂ] lp H 2) where
  toFun := operatorDiagonal
  map_zero' := operatorDiagonal_zero
  map_add' := operatorDiagonal_add
  map_smul' := operatorDiagonal_smul
  map_mul' := operatorDiagonal_mul
  map_star' := operatorDiagonal_star

/-- For complete complex inner product spaces Hᵢ and a bounded operator family T, the diagonal
star-algebra homomorphism evaluates to the diagonal operator of T on lp H 2. -/
@[simp]
theorem operatorDiagonalStarAlgHom_apply
    (T : lp (fun i => H i →L[ℂ] H i) ∞) :
    operatorDiagonalStarAlgHom T = operatorDiagonal T := rfl

end lp
