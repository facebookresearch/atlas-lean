/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import MathlibExt.Analysis.InnerProductSpace.ClosedRangeAdjoint

/-!
# Moore–Penrose generalized inverse

This module defines the Moore–Penrose generalized inverse of a bounded linear operator between
Hilbert spaces as a `LinearPMap`. Its domain is the algebraic direct sum of the range and its
orthogonal complement, so the inverse need not be bounded or defined on the whole codomain.

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer Academic
  Publishers, 1996, Section 2.1, <https://doi.org/10.1007/978-94-009-1740-8>.
* A. Kirsch, *An Introduction to the Mathematical Theory of Inverse Problems*, 3rd ed., Springer,
  2021, Chapter 2, <https://doi.org/10.1007/978-3-030-63343-1>.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The restriction of `T` to the orthogonal complement of its kernel, as a linear equivalence onto
its range. The restriction is injective because the kernel and its orthogonal complement intersect
only at zero, and it has the same range as `T`.

This is the operator denoted `T̃` in the definition of the Moore–Penrose generalized inverse.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1. -/
noncomputable def moorePenroseRestrictedEquiv (T : E →L[𝕜] F) :
    T.kerᗮ ≃ₗ[𝕜] LinearMap.range T.toLinearMap := by
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  exact LinearMap.kerComplementEquivRange T.toLinearMap T.ker.isCompl_orthogonal.symm

/-- The inverse of `T` on its range, regarded as a partial linear map on the codomain. -/
noncomputable def moorePenroseInverseOnRange (T : E →L[𝕜] F) : F →ₗ.[𝕜] E where
  domain := LinearMap.range T.toLinearMap
  toFun := T.kerᗮ.subtype.comp (moorePenroseRestrictedEquiv T).symm.toLinearMap

/-- The zero partial linear map on the orthogonal complement of `range T`. -/
def moorePenroseZeroOnRangeOrthogonal (T : E →L[𝕜] F) : F →ₗ.[𝕜] E where
  domain := (LinearMap.range T.toLinearMap)ᗮ
  toFun := 0

/-- **Moore–Penrose generalized inverse of a bounded linear operator.** For a bounded linear
operator `T : E →L[𝕜] F` between Hilbert spaces, `T.moorePenroseInverse` is the partial linear map
with domain

`range T ⊔ (range T)ᗮ`

that sends `y₁ + y₂` to the inverse image of `y₁` under the restriction
`T : ker Tᗮ → range T`, for `y₁ ∈ range T` and `y₂ ∈ (range T)ᗮ`. In particular it vanishes on
`(range T)ᗮ`. No boundedness is imposed on the generalized inverse.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1. -/
noncomputable def moorePenroseInverse (T : E →L[𝕜] F) : F →ₗ.[𝕜] E :=
  (moorePenroseInverseOnRange T).sup (moorePenroseZeroOnRangeOrthogonal T)
    (LinearPMap.sup_h_of_disjoint _ _ (LinearMap.range T.toLinearMap).orthogonal_disjoint)

@[simp]
theorem moorePenroseInverse_domain (T : E →L[𝕜] F) :
    T.moorePenroseInverse.domain =
      LinearMap.range T.toLinearMap ⊔ (LinearMap.range T.toLinearMap)ᗮ :=
  rfl

private theorem moorePenroseInverse_apply_add_aux (T : E →L[𝕜] F)
    (y₁ : LinearMap.range T.toLinearMap) (y₂ : (LinearMap.range T.toLinearMap)ᗮ)
    (z : T.moorePenroseInverse.domain) (hz : (y₁ : F) + (y₂ : F) = z) :
    T.moorePenroseInverse z = ((T.moorePenroseRestrictedEquiv).symm y₁ : E) := by
  apply (LinearPMap.sup_apply
    (LinearPMap.sup_h_of_disjoint (moorePenroseInverseOnRange T)
      (moorePenroseZeroOnRangeOrthogonal T)
      (LinearMap.range T.toLinearMap).orthogonal_disjoint)
    y₁ y₂ z hz).trans
  simp [moorePenroseInverseOnRange, moorePenroseZeroOnRangeOrthogonal]

@[simp]
theorem moorePenroseInverse_apply_add (T : E →L[𝕜] F)
    (y₁ : LinearMap.range T.toLinearMap) (y₂ : (LinearMap.range T.toLinearMap)ᗮ) :
    T.moorePenroseInverse
      ⟨(y₁ : F) + (y₂ : F), by
        rw [moorePenroseInverse_domain]
        exact Submodule.add_mem_sup y₁.2 y₂.2⟩ =
      ((T.moorePenroseRestrictedEquiv).symm y₁ : E) :=
  moorePenroseInverse_apply_add_aux T y₁ y₂ _ rfl

end ContinuousLinearMap
