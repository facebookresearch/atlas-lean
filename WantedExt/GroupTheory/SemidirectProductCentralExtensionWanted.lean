/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.GroupExtension.Defs
public import WantedExt.GroupTheory.CentralExtensionWanted

@[expose] public section

namespace MathlibExt.GroupTheory.SemidirectProductCentralExtensionWanted

open MathlibExt.GroupTheory.CentralExtensionWanted

/-- **Centrality of a semidirect-product extension.** For groups `N` and `Q` and an action
`θ : Q →* MulAut N`, the canonical extension `1 → N → N ⋊[θ] Q → Q → 1`, whose inclusion
sends `n` to `(n, 1)` and whose projection sends `(n, q)` to `q`, is central if and only if
`θ` is the trivial homomorphism and `N` is abelian.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
pp. 50–51, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted semidirect_product_extension_central_iff
    {N Q : Type*} [Group N] [Group Q] (θ : Q →* MulAut N) :
    IsCentral (SemidirectProduct.toGroupExtension θ) ↔ θ = 1 ∧ IsMulCommutative N

end MathlibExt.GroupTheory.SemidirectProductCentralExtensionWanted
