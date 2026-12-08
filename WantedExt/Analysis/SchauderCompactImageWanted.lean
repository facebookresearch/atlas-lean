/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Schauder's fixed-point theorem for maps with relatively compact image

A continuous self-map of a nonempty closed convex subset of a Banach space has a
fixed point as soon as the closure of its image is compact. Only the image needs
to be relatively compact: the image need not be closed, and the domain need be
neither compact nor bounded.
-/

namespace MathlibExt.Analysis.SchauderCompactImage

/-- **Schauder's fixed-point theorem for maps with compact image closure.** Let `C` be a
nonempty closed convex subset of a Banach space `E` over a field `𝕜` with `RCLike 𝕜`
(so `𝕜 = ℝ` or `𝕜 = ℂ`), with convexity over `ℝ` in both cases. Let `f : E → E` map
`C` into itself and be continuous on `C`. If the closure `K = closure (f '' C)` of the
whole image in `E` is compact, then `f x = x` for some `x ∈ C`. The domain need be
neither compact nor bounded, and the image need not be closed.

Sources: F. Paulin, *Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.27
and Exercise E.54, p. 136 (ENS 2008–09); S. Cobzaș, "Fixed point theorems in locally
convex spaces—the Schauder mapping method", *Fixed Point Theory and Applications*
(2006), Article 57950, Theorem 2.3. -/
theorem_wanted exists_fixedPoint
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {f : E → E} (hmaps : Set.MapsTo f C C) (hcont : ContinuousOn f C)
    (hcompact : IsCompact (closure (f '' C))) :
    ∃ x ∈ C, f x = x

end MathlibExt.Analysis.SchauderCompactImage
