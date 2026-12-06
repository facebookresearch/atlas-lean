/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.Function
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

namespace MathlibExt.Analysis.EllipticLiouvilleWanted

open Filter
open scoped Topology

/-- **The normal form of a pole-free elliptic function is constant.** If `f` is elliptic
for the period pair `L` and has nonnegative meromorphic order at every point of `ℂ`,
there is one constant `c : ℂ` such that `f` agrees with `c` on a punctured neighbourhood
of every point. Orders lie in `WithTop ℤ`, so order `⊤` is allowed.

Source: the ATLAS planned page *The normal form of a pole-free elliptic function is constant*
(https://github.com/facebookresearch/atlas-lean), worked out there as the classical first
Liouville theorem for elliptic functions. -/
theorem_wanted exists_eventuallyEq_const_of_nonneg_order (L : PeriodPair) (f : ℂ → ℂ)
    (hf : L.IsEllipticFunction f) (horder : ∀ z, 0 ≤ meromorphicOrderAt f z) :
    ∃ c : ℂ, ∀ z : ℂ, f =ᶠ[𝓝[≠] z] fun _ ↦ c

end MathlibExt.Analysis.EllipticLiouvilleWanted
