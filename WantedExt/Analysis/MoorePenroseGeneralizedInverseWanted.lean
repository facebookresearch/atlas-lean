/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.MoorePenroseInverse

/-!
# Characterizations of the Moore–Penrose generalized inverse

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer Academic
  Publishers, 1996, Section 2.1, <https://doi.org/10.1007/978-94-009-1740-8>.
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

/-- The range of the Moore–Penrose generalized inverse of `T` is the orthogonal complement of
`ker T`.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1. -/
public theorem_wanted range_moorePenroseInverse (T : E →L[𝕜] F) :
    LinearMap.range T.moorePenroseInverse.toFun = T.kerᗮ

/-- The kernel of the Moore–Penrose generalized inverse of `T` is the orthogonal complement of
`range T`.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1. -/
public theorem_wanted ker_moorePenroseInverse (T : E →L[𝕜] F) :
    T.moorePenroseInverse.ker = (LinearMap.range T.toLinearMap)ᗮ

/-- The domain of the Moore–Penrose generalized inverse of `T` is dense in the codomain of `T`.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1. -/
public theorem_wanted dense_domain_moorePenroseInverse (T : E →L[𝕜] F) :
    Dense (T.moorePenroseInverse.domain : Set F)

/-- The Moore–Penrose generalized inverse is the unique partial linear map with its defining domain
and value on every decomposition into a range component and an orthogonal component.

Source: Engl, Hanke and Neubauer, *Regularization of Inverse Problems* (1996), Section 2.1. -/
public theorem_wanted eq_moorePenroseInverse (T : E →L[𝕜] F) (S : F →ₗ.[𝕜] E)
    (hdomain : S.domain =
      LinearMap.range T.toLinearMap ⊔ (LinearMap.range T.toLinearMap)ᗮ)
    (happly : ∀ (y₁ : LinearMap.range T.toLinearMap)
      (y₂ : (LinearMap.range T.toLinearMap)ᗮ),
      S ⟨(y₁ : F) + (y₂ : F), by
        rw [hdomain]
        exact Submodule.add_mem_sup y₁.2 y₂.2⟩ =
          ((T.moorePenroseRestrictedEquiv).symm y₁ : E)) :
    S = T.moorePenroseInverse

end ContinuousLinearMap
