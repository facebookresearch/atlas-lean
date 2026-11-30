/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.EuclideanPackingDensity
public import WantedExt.Geometry.KeplerConjectureWanted

/-!
# Comparison with the Kepler packing convention

The open unit balls in the Kepler formulation are the open balls at separation two.
At that separation the real-valued covered fraction and upper density agree with the
real values of the corresponding extended nonnegative densities.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise

namespace MathlibExt.Geometry.KeplerPackingComparison

open KeplerConjectureWanted.Geometry.KeplerConjectureProblem

/-- **Separation for unit-ball packings.** A Euclidean center set has disjoint open unit balls
in the Kepler convention exactly when distinct centers have distance at least two. -/
lemma isPacking_iff_pairwise_dist_two {d : ℕ} {C : Set (E d)} :
    IsPacking C ↔ C.Pairwise (fun x y ↦ 2 ≤ dist x y) := by
  simpa only [IsPacking, IsBallPacking, Set.PairwiseDisjoint, one_add_one_eq_two] using
    (isBallPacking_iff_pairwise_dist (C := C) (r := 1))

/-- **Agreement of unit-ball covered fractions.** At separation two, the real value of the
extended covered fraction is Kepler's covered fraction for the same centers at every real
observation radius, including the zero fraction at nonpositive radii. -/
lemma densityAtRadius_toReal_eq {d : ℕ} (P : EuclideanPacking d) (hP : P.separation = 2) (R : ℝ) :
    (P.densityAtRadius R).toReal = coveredFraction P.centers R := by
  simp only [EuclideanPacking.densityAtRadius, EuclideanPacking.occupiedRegion, coveredBallFraction,
    ballPackingRegion, hP, show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.toReal_div, coveredFraction]

/-- **Agreement of unit-ball upper densities.** At separation two, the real value of the
extended upper density agrees with Kepler's fixed-origin upper density of the same centers. -/
lemma upperDensity_toReal_eq {d : ℕ} (P : EuclideanPacking d) (hP : P.separation = 2) :
    P.upperDensity.toReal = density P.centers := by
  have h₁ : ∀ᶠ R in atTop, P.densityAtRadius R ≠ ⊤ :=
    Eventually.of_forall fun R ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (P.densityAtRadius_le_one R)
  have h₂ : IsBoundedUnder (· ≤ ·) atTop (fun R ↦ (P.densityAtRadius R).toReal) :=
    isBoundedUnder_of ⟨1, fun R ↦ by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.densityAtRadius_le_one R)⟩
  simp only [EuclideanPacking.upperDensity, ENNReal.toReal_limsup h₁ h₂, density,
    densityAtRadius_toReal_eq P hP]

private lemma exists_unit_scale {d : ℕ} (P : EuclideanPacking d) :
    ∃ Q : EuclideanPacking d, Q.separation = 2 ∧ Q.upperDensity = P.upperDensity := by
  let a : ℝ := 2 / P.separation
  have ha : 0 < a := div_pos (by norm_num) P.separation_pos
  have ha₂ : a * P.separation = 2 := div_mul_cancel₀ _ P.separation_pos.ne'
  let Q : EuclideanPacking d :=
    { centers := a • P.centers
      separation := 2
      separation_pos := by norm_num
      separated := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        have h := P.separated hx hy (fun h ↦ hxy (congrArg (a • ·) h))
        rw [dist_smul₀, Real.norm_of_nonneg ha.le, ← ha₂]
        exact mul_le_mul_of_nonneg_left h ha.le }
  refine ⟨Q, rfl, ?_⟩
  have hball (x : E d) : a • ball x (P.separation / 2) = ball (a • x) (2 / 2) := by
    rw [smul_ball ha.ne', Real.norm_of_nonneg ha.le, ← mul_div_assoc, ha₂]
  have hregion : Q.occupiedRegion = a • P.occupiedRegion := by
    simp only [EuclideanPacking.occupiedRegion, ballPackingRegion, smul_set_iUnion, hball]
    ext y
    change y ∈ (⋃ c ∈ a • P.centers, ball c (2 / 2)) ↔ _
    simp only [mem_iUnion, exists_prop, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
      exact ⟨c, hc, hy⟩
    · rintro ⟨c, hc, hy⟩
      exact ⟨a • c, ⟨c, hc, rfl⟩, hy⟩
  have hdensity (R : ℝ) : Q.densityAtRadius (a * R) = P.densityAtRadius R := by
    have hobs : a • ball (0 : E d) R = ball 0 (a * R) := by
      rw [smul_ball ha.ne', smul_zero, Real.norm_of_nonneg ha.le]
    simp only [EuclideanPacking.densityAtRadius, coveredBallFraction, hregion, ← hobs,
      ← smul_set_inter₀ ha.ne']
    simpa only [Set.singleton_zero, zero_add] using
      Measure.addHaar_singleton_add_smul_div_singleton_add_smul volume ha.ne' (0 : E d) 0
        (P.occupiedRegion ∩ ball 0 R) (ball 0 R)
  have hcomp : P.densityAtRadius = Q.densityAtRadius ∘ (OrderIso.mulLeft₀ a ha) :=
    funext fun R ↦ (hdensity R).symm
  rw [EuclideanPacking.upperDensity, EuclideanPacking.upperDensity, hcomp, limsup_comp,
    OrderIso.map_atTop]

private def unitPacking {d : ℕ} (C : Set (E d)) (hC : IsPacking C) : EuclideanPacking d :=
  ⟨C, 2, by norm_num, isPacking_iff_pairwise_dist_two.mp hC⟩

/-- **Agreement of the optimal sphere-packing constants.** In every natural-number dimension,
Kepler's real supremum over open unit-ball packings is the real value of the extended
nonnegative supremum over packings of arbitrary positive separation. The proof normalizes a
packing of separation `s` by scaling its centers, its separation, and the observation radii by
`2 / s`; this rescaling preserves the upper density. -/
lemma optimalDensity_eq_toReal (d : ℕ) : Δ d = (euclideanPackingDensity d).toReal := by
  let V : Set ℝ := {δ | ∃ C : Set (E d), IsPacking C ∧ density C = δ}
  let f (P : EuclideanPacking d) : ℝ := P.upperDensity.toReal
  have hrange : V = range f := by
    ext δ
    constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨unitPacking C hC, upperDensity_toReal_eq _ rfl⟩
    · rintro ⟨P, rfl⟩
      obtain ⟨Q, hs, hQ⟩ := exists_unit_scale P
      exact ⟨Q.centers, isPacking_iff_pairwise_dist_two.mpr (hs ▸ Q.separated),
        (upperDensity_toReal_eq Q hs).symm.trans (congrArg ENNReal.toReal hQ)⟩
  change sSup V = _
  rw [hrange, sSup_range, euclideanPackingDensity, ENNReal.toReal_iSup]
  exact fun P ↦ ne_top_of_le_ne_top ENNReal.one_ne_top P.upperDensity_le_one

end MathlibExt.Geometry.KeplerPackingComparison
