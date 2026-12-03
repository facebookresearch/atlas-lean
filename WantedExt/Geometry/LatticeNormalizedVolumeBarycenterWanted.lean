/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Convex.LatticeCenteredBody
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lattice-normalized volume and barycenter

In `ℝⁿ` (real coordinate space `Fin n → ℝ`) with lattice `ℤⁿ` (`Fin n → ℤ`),
Lebesgue measure is normalized so the unit cube has volume one. The normalized
volume `V(K)` of a convex compact body `K` with nonempty interior is this
Lebesgue measure as a real number, without an extra factor of `n!`; its
barycenter is `V(K)⁻¹ ∫ x in K, x ∂volume`. A centered body has barycenter zero
and exactly the origin as an interior lattice point.
-/

@[expose] public noncomputable section

namespace WantedExt.Geometry.LatticeNormalizedVolumeBarycenterWanted

open MeasureTheory Set MathlibExt.Geometry.Convex

/-- **Lattice-normalized volume.** For a set `K ⊆ ℝⁿ` (as `Fin n → ℝ`), the
normalized volume `V(K)` is the real Lebesgue volume `volume.real K`, with no
factor of `n!`. The ambient `volume` is product Lebesgue measure, under which
the closed unit cube has volume one (`Real.volume_Icc_pi_toReal`). Strict
positivity on compact bodies with nonempty interior is
`MathlibExt.Geometry.Convex.volume_real_pos_of_isCompact_of_nonempty_interior`.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
`ComparatorChallenges/F_EhrhartVolumeInequality.lean`, `normalizedVolume`
(lines 24–25):
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L42 -/
def latticeNormalizedVolume {n : ℕ} (K : Set (Fin n → ℝ)) : ℝ :=
  volume.real K

/-- **Barycenter.** For a set `K ⊆ ℝⁿ` (as `Fin n → ℝ`), the barycenter is
`V(K)⁻¹ ∫ x in K, x ∂volume`, the inverse normalized volume scaling the vector
(Bochner) integral of the identity over `K` with respect to Lebesgue measure.
By `MeasureTheory.setAverage_eq` this unfolds to the set average
`⨍ x in K, x ∂volume`, so on compact `K` the coordinatewise reading holds by
`MathlibExt.Geometry.Convex.setAverage_id_apply`: coordinate `i` is
`V(K)⁻¹ ∫ x in K, x i ∂volume`. Integrability on compact bodies is by
`ContinuousOn.integrableOn_compact` applied to the identity.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
`ComparatorChallenges/F_EhrhartVolumeInequality.lean`, `barycenter`
(lines 27–28):
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L42 -/
def latticeBarycenter {n : ℕ} (K : Set (Fin n → ℝ)) : Fin n → ℝ :=
  (latticeNormalizedVolume K)⁻¹ • ∫ x in K, x ∂volume

/-- **Centered body.** A bundled centered convex body in `ℝⁿ`: a carrier set
that is convex and compact with nonempty ambient interior, whose barycenter is
zero and whose only interior lattice point is the origin. Interior lattice
points are reused from `MathlibExt.Geometry.Convex.interiorLatticePoints`
(an integer vector belongs to them exactly when its coordinatewise real cast
lies in the interior of `K`, by `mem_interiorLatticePoints`); no condition is
placed on boundary lattice points.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
`ComparatorChallenges/F_EhrhartVolumeInequality.lean`, `CenteredBody`
(lines 33–39):
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L42 -/
structure CenteredBody (n : ℕ) where
  carrier : Set (Fin n → ℝ)
  convex : Convex ℝ carrier
  compact : IsCompact carrier
  fullDimensional : (interior carrier).Nonempty
  centered : latticeBarycenter carrier = 0
  uniqueInteriorLatticePoint : interiorLatticePoints carrier = {0}

namespace CenteredBody

/-- **Bundling a lattice-centered body.** Packages a set satisfying the
unbundled predicate `MathlibExt.Geometry.Convex.IsLatticeCenteredBody` into
the bundled `CenteredBody` data, preserving the carrier. The packaging
construction is deferred. -/
public def_wanted ofIsLatticeCenteredBody {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsLatticeCenteredBody K) : { B : CenteredBody n // B.carrier = K }

end CenteredBody

end WantedExt.Geometry.LatticeNormalizedVolumeBarycenterWanted
