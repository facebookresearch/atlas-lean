/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/A_SpherePacking.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
Copyright (c) OpenAI. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: `EuclideanPacking`, `occupiedRegion`, `densityAtRadius`, `upperDensity`,
and `euclideanPackingDensity`.
-/

module

public import Mathlib.Topology.MetricSpace.Thickening
public import MathlibExt.Geometry.SpherePackingDensityFour

/-!
# Upper density of a Euclidean sphere packing

In any dimension, centers at pairwise distance at least $s>0$ carry open balls of radius $s/2$.
Their covered fraction in an origin-centered open observation ball gives an upper density by
limsup as the radius tends to infinity. The supremum over all such packings is taken in
`ℝ≥0∞`. The center set may be empty, and dimension zero is allowed.

## References

* OpenAI, `ten-proofs`, `ComparatorChallenges/A_SpherePacking.lean`, lines 58–77.
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L58-L77>
* `MathlibExt.Geometry.SpherePackingDensityFour`, for the four-dimensional radius convention
  and the finite-radius fraction using closed packed balls.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathlibExt.Geometry

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **Euclidean sphere packing.** In any natural-number dimension $d$, a packing consists of
centers in $\mathbb{R}^d$ and a separation $s>0$ such that distinct centers have distance at
least $s$. Empty center sets are allowed. Source: OpenAI, `A_SpherePacking.lean`, lines 58–62. -/
structure EuclideanPacking (d : ℕ) where
  /-- The set of centers, which may be empty. -/
  centers : Set (E d)
  /-- The common lower bound on distances between distinct centers. -/
  separation : ℝ
  /-- The specified separation is strictly positive. -/
  separation_pos : 0 < separation
  /-- Distinct centers have distance at least the specified separation. -/
  separated : centers.Pairwise (fun x y ↦ separation ≤ dist x y)

namespace EuclideanPacking

variable {d : ℕ} (P : EuclideanPacking d)

/-- **Occupied region of a Euclidean packing.** For a packing with separation $s>0$, the
occupied region is the union of open balls of radius $s/2$ about its centers. It is empty if
there are no centers. Source: OpenAI, `A_SpherePacking.lean`, lines 64–66. -/
def occupiedRegion : Set (E d) := Metric.thickening (P.separation / 2) P.centers

/-- **Covered fraction at radius $R$.** Intersect the occupied region with the open ball
$B(0,R)$, and divide the Lebesgue volume of the intersection by that of $B(0,R)$, in $[0,\infty]$.
For $R\le 0$ the observation ball is empty and the quotient is zero by the convention $0/0=0$.
Source: OpenAI, `A_SpherePacking.lean`, lines 68–70. -/
def densityAtRadius (R : ℝ) : ℝ≥0∞ := coveredBallFraction volume P.occupiedRegion 0 R

/-- **Upper density of a Euclidean packing.** The limit superior of the covered fraction
in origin-centered open balls as their real radius tends to infinity, in $[0,\infty]$.
Nonpositive radii do not affect the limit superior. Source: OpenAI, `A_SpherePacking.lean`,
lines 72–74. -/
def upperDensity : ℝ≥0∞ := limsup P.densityAtRadius atTop

/-- **Membership in the occupied region.** A point is occupied exactly when its distance to
some center is strictly less than half the packing's separation. -/
lemma mem_occupiedRegion_iff {x : E d} :
    x ∈ P.occupiedRegion ↔ ∃ c ∈ P.centers, dist x c < P.separation / 2 :=
  Metric.mem_thickening_iff

/-- **Disjoint open packed balls.** Open balls of radius half the separation about distinct
centers of a Euclidean packing are disjoint, including if the centers are exactly one
separation apart. -/
lemma pairwiseDisjoint_ball : IsBallPacking P.centers (P.separation / 2) :=
  isBallPacking_iff_pairwise_dist.mpr (by simpa only [add_halves] using P.separated)

/-- **Local finiteness of packing centers.** Every closed ball of real radius contains only
finitely many centers of a Euclidean packing. -/
lemma finite_centers_inter_closedBall (x : E d) (R : ℝ) :
    (P.centers ∩ closedBall x R).Finite := by
  have hb := (isCompact_closedBall x R).totallyBounded.subset
    (inter_subset_right : P.centers ∩ closedBall x R ⊆ closedBall x R)
  obtain ⟨t, ht, hfin, hcover⟩ := finite_approx_of_totallyBounded hb _ P.separation_pos
  refine hfin.subset fun y hy ↦ ?_
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  have heq : y = z := by
    by_contra hne
    exact (not_lt_of_ge (P.separated hy.1 (ht hz).1 hne)) (mem_ball.mp hyz)
  exact heq ▸ hz

/-- **Countability of packing centers.** The center set of every Euclidean packing is countable. -/
lemma centers_countable : P.centers.Countable :=
  P.pairwiseDisjoint_ball.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun _ _ ↦ nonempty_ball.mpr (half_pos P.separation_pos))

/-- **Measurability of the occupied region.** The occupied region of a Euclidean packing is
Lebesgue measurable, since it is a union of open balls. -/
lemma measurableSet_occupiedRegion : MeasurableSet P.occupiedRegion :=
  Metric.isOpen_thickening.measurableSet

/-- **Recovery of the covered volume.** For a positive observation radius, multiplying the
covered fraction by the volume of the observation ball recovers the volume of its occupied
part. -/
lemma densityAtRadius_mul_volume_ball {R : ℝ} (hR : 0 < R) :
    P.densityAtRadius R * volume (ball (0 : E d) R) =
      volume (P.occupiedRegion ∩ ball 0 R) := by
  exact ENNReal.div_mul_cancel (Metric.measure_ball_pos volume _ hR).ne' measure_ball_ne_top

/-- **Empty observation balls have zero covered fraction.** For any nonpositive real observation
radius the covered fraction is zero. -/
lemma densityAtRadius_of_nonpos {R : ℝ} (hR : R ≤ 0) : P.densityAtRadius R = 0 := by
  simp [densityAtRadius, coveredBallFraction, ball_eq_empty.mpr hR]

/-- **The covered fraction is at most one.** This holds for all real observation radii,
including nonpositive radii where the fraction is zero. -/
lemma densityAtRadius_le_one (R : ℝ) : P.densityAtRadius R ≤ 1 := by
  obtain hR | hR := le_or_gt R 0
  · simp [P.densityAtRadius_of_nonpos hR]
  rw [densityAtRadius, ENNReal.div_le_iff (Metric.measure_ball_pos volume _ hR).ne'
    measure_ball_ne_top, one_mul]
  exact measure_mono inter_subset_right

/-- **Upper density of a convergent covered fraction.** If the covered fractions tend to $a$
as the real observation radius tends to infinity, the packing's upper density is $a$. -/
lemma upperDensity_eq_of_tendsto {a : ℝ≥0∞}
    (ha : Tendsto P.densityAtRadius atTop (𝓝 a)) : P.upperDensity = a :=
  ha.limsup_eq

/-- **Eventually upper bounds bound upper density.** If the covered fraction is at most $a$
for all sufficiently large observation radii, then the upper density is at most $a$. -/
lemma upperDensity_le_of_eventually_le {a : ℝ≥0∞}
    (h : ∀ᶠ R in atTop, P.densityAtRadius R ≤ a) : P.upperDensity ≤ a :=
  limsup_le_of_le (h := h)

/-- **Arbitrarily late lower bounds bound upper density from below.** If arbitrarily large
observation radii have covered fraction at least $a$, then the upper density is at least $a$. -/
lemma le_upperDensity_of_frequently_le {a : ℝ≥0∞}
    (h : ∃ᶠ R in atTop, a ≤ P.densityAtRadius R) : a ≤ P.upperDensity :=
  le_limsup_of_frequently_le h

/-- **Upper density is at most one.** A packing's upper density cannot exceed one. -/
lemma upperDensity_le_one : P.upperDensity ≤ 1 :=
  P.upperDensity_le_of_eventually_le (Eventually.of_forall P.densityAtRadius_le_one)

/-- **Comparison with four-dimensional packed-ball radii.** A separated-center packing in
$\mathbb{R}^4$ gives a packing with the same centers and packed-ball radius $s/2$ in
`SpherePackingDensityFour`. For every positive observation radius their finite-radius
fractions at the origin agree: including the countably many sphere boundaries does not change
the volume. This compares the fractions at the origin, not a supremum over observation centers. -/
lemma exists_packingFour (P : EuclideanPacking 4) :
    ∃ Q : SpherePackingDensityFourWanted.Packing,
      Q.centers = P.centers ∧ Q.radius = P.separation / 2 ∧
      ∀ R : SpherePackingDensityFourWanted.PositiveRadius,
        SpherePackingDensityFourWanted.finiteRadiusDensity Q 0 R = P.densityAtRadius R := by
  let Q : SpherePackingDensityFourWanted.Packing :=
    ⟨P.separation / 2, half_pos P.separation_pos, P.centers, P.pairwiseDisjoint_ball⟩
  refine ⟨Q, rfl, rfl, fun R ↦ ?_⟩
  simp only [SpherePackingDensityFourWanted.finiteRadiusDensity, densityAtRadius,
    coveredBallFraction]
  congr 1
  apply measure_congr
  have : Countable P.centers := P.centers_countable.to_subtype
  have h₁ : SpherePackingDensityFourWanted.packingRegion Q =
      ⋃ c : P.centers, closedBall c.val (P.separation / 2) := by
    simp only [SpherePackingDensityFourWanted.packingRegion,
      SpherePackingDensityFourWanted.packedBall, iUnion_subtype]
    rfl
  have hopen : P.occupiedRegion = ⋃ c : P.centers, ball c.val (P.separation / 2) := by
    rw [occupiedRegion, Metric.thickening_eq_biUnion_ball, iUnion_subtype]
  rw [h₁, hopen]
  refine (EventuallyEqSet.countable_iUnion fun c ↦ ?_).inter .rfl
  rw [ae_eq_set, closedBall_sdiff_ball, sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  exact ⟨Measure.addHaar_sphere_of_ne_zero volume c.val (half_pos P.separation_pos).ne', rfl⟩

end EuclideanPacking

/-- **Euclidean sphere-packing constant.** In any natural-number dimension $d$, $\Delta_d$ is
the supremum in $[0,\infty]$ of upper densities over all packings by positively separated
centers in $\mathbb{R}^d$. The densities use the occupied open balls of half the separation
and origin-centered open observation balls. No attainment is required. Source: OpenAI,
`A_SpherePacking.lean`, lines 76–77. -/
def euclideanPackingDensity (d : ℕ) : ℝ≥0∞ := ⨆ P : EuclideanPacking d, P.upperDensity

/-- **Upper bounds on the Euclidean sphere-packing constant.** An extended nonnegative real
bounds $\Delta_d$ exactly when it bounds the upper density of every packing in dimension $d$. -/
lemma euclideanPackingDensity_le_iff {d : ℕ} {a : ℝ≥0∞} :
    euclideanPackingDensity d ≤ a ↔ ∀ P : EuclideanPacking d, P.upperDensity ≤ a :=
  iSup_le_iff

/-- **A packing gives a lower bound on the Euclidean sphere-packing constant.** In any dimension,
the upper density of a packing is at most the supremum over all packings in that dimension. -/
lemma EuclideanPacking.upperDensity_le_euclideanPackingDensity {d : ℕ} (P : EuclideanPacking d) :
    P.upperDensity ≤ euclideanPackingDensity d :=
  le_iSup (fun Q : EuclideanPacking d ↦ Q.upperDensity) P

end MathlibExt.Geometry
