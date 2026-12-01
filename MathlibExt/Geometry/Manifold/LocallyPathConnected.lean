/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Charted spaces over models with corners are locally path-connected

Let `I : ModelWithCorners 𝕜 E H` be a model with corners over a nontrivially normed field `𝕜`,
where `E` is also a real normed space (for instance `𝕜 = ℝ`, or `𝕜 = ℂ` with `E` viewed as a real
normed space). The range of `I` is a convex subset of the real normed space `E`, and `I` is an
embedding, so the model space `H` is locally path-connected. Hence
every charted space modelled on `H` is locally path-connected, and in particular locally
connected. Mathlib proves the latter statements under the assumption that `H` itself is locally
(path-)connected (`ChartedSpace.locallyConnectedSpace`, `ChartedSpace.locallyPathConnectedSpace`);
here that assumption is derived from the model with corners.

## Main results

* `ModelWithCorners.locallyPathConnectedSpace`: the model space of such a model with corners is
  locally path-connected.
* `ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace` and
  `ModelWithCorners.locallyConnectedSpace_of_chartedSpace`: a charted space over such a model
  space is locally path-connected, hence locally connected.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Propositions 1.11 and 1.40 (manifolds,
  with or without boundary, are locally path-connected).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- For a model with corners `I : ModelWithCorners 𝕜 E H` over a nontrivially normed field `𝕜`,
where `E` is also a real normed space, the model space `H` is locally path-connected. -/
theorem locallyPathConnectedSpace (I : ModelWithCorners 𝕜 E H) : LocallyPathConnectedSpace H :=
  have := I.convex_range.locallyPathConnectedSpace
  I.isClosedEmbedding.isEmbedding.toHomeomorph.symm.locallyPathConnectedSpace

/-- For a model with corners `I : ModelWithCorners 𝕜 E H` over a nontrivially normed field `𝕜`,
where `E` is also a real normed space, every charted space modelled on `H` is locally
path-connected. -/
theorem locallyPathConnectedSpace_of_chartedSpace (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : LocallyPathConnectedSpace M :=
  have := I.locallyPathConnectedSpace
  ChartedSpace.locallyPathConnectedSpace H M

/-- For a model with corners `I : ModelWithCorners 𝕜 E H` over a nontrivially normed field `𝕜`,
where `E` is also a real normed space, every charted space modelled on `H` is locally
connected. -/
theorem locallyConnectedSpace_of_chartedSpace (I : ModelWithCorners 𝕜 E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : LocallyConnectedSpace M :=
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  inferInstance

end ModelWithCorners
