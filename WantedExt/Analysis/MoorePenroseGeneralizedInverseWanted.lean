/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import MathlibExt.Analysis.InnerProductSpace.ClosedRangeAdjoint

/-!
# Moore–Penrose generalized inverse

This module states the Moore–Penrose generalized inverse of a bounded linear operator between
Hilbert spaces as a `LinearPMap`. Its domain is the algebraic direct sum of the range and its
orthogonal complement, so the inverse need not be bounded or defined on the whole codomain.

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Section 2.1, Definition 2.2 and Proposition 2.3, <https://doi.org/10.1007/978-94-009-1740-8>.
* A. Kirsch, *An Introduction to the Mathematical Theory of Inverse Problems*, 3rd ed., Springer,
  2021, Chapter 2, <https://doi.org/10.1007/978-3-030-63343-1>.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The restriction of `T` to the orthogonal complement of its kernel, as a linear equivalence onto
its range. The restriction is injective because the kernel and its orthogonal complement intersect
only at zero, and it has the same range as `T`.

This is the operator denoted `T̃` in the definition of the Moore–Penrose generalized inverse.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1,
Definition 2.2. -/
noncomputable def moorePenroseRestrictedEquiv (T : E →L[𝕜] F) :
    T.kerᗮ ≃ₗ[𝕜] LinearMap.range T.toLinearMap := by
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  exact LinearMap.kerComplementEquivRange T.toLinearMap T.ker.isCompl_orthogonal.symm

/-- `S` has the defining properties of the Moore–Penrose generalized inverse of `T`.

Its domain is `range T ⊔ (range T)ᗮ`. On the range component it is the inverse of the restriction of
`T` to `ker Tᗮ`, and on the orthogonal component it vanishes. Its range is `ker Tᗮ`, its kernel is
`(range T)ᗮ`, and its domain is dense. -/
structure IsMoorePenroseGeneralizedInverse (T : E →L[𝕜] F) (S : F →ₗ.[𝕜] E) : Prop where
  /-- The domain is the range of `T` plus its orthogonal complement. -/
  domain_eq : S.domain = LinearMap.range T.toLinearMap ⊔ (LinearMap.range T.toLinearMap)ᗮ
  /-- On `range T ⊕ (range T)ᗮ`, the map inverts the range component and kills the orthogonal
  component. -/
  apply_add (y₁ : LinearMap.range T.toLinearMap) (y₂ : (LinearMap.range T.toLinearMap)ᗮ) :
    S ⟨(y₁ : F) + (y₂ : F), by
      rw [domain_eq]
      exact Submodule.add_mem_sup y₁.2 y₂.2⟩ =
        ((moorePenroseRestrictedEquiv T).symm y₁ : E)
  /-- The range is the orthogonal complement of the kernel of `T`. -/
  range_eq : LinearMap.range S.toFun = T.kerᗮ
  /-- The kernel is the orthogonal complement of the range of `T`. -/
  ker_eq : S.ker = (LinearMap.range T.toLinearMap)ᗮ
  /-- The domain is dense in the codomain of `T`. -/
  dense_domain : Dense (S.domain : Set F)

/-- **Moore–Penrose generalized inverse of a bounded linear operator.** For a bounded linear
operator `T : E →L[𝕜] F` between Hilbert spaces, this is the unique partial linear map `T†` whose
domain is

`range T ⊔ (range T)ᗮ`,

which sends `y₁ + y₂` to the inverse image of `y₁` under the restriction
`T : ker Tᗮ → range T`, for `y₁ ∈ range T` and `y₂ ∈ (range T)ᗮ`. Equivalently, its range is
`ker Tᗮ`, its kernel is `(range T)ᗮ`, and its domain is dense. The definition imposes no boundedness
on `T†`; boundedness is a separate closed-range result.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1,
Definition 2.2 and Proposition 2.3. -/
public def_wanted moorePenroseGeneralizedInverse (T : E →L[𝕜] F) :
    {S : F →ₗ.[𝕜] E //
      IsMoorePenroseGeneralizedInverse T S ∧
        ∀ U : F →ₗ.[𝕜] E, IsMoorePenroseGeneralizedInverse T U → U = S}

end ContinuousLinearMap
