/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.CoveringRademacher

/-!
# Single-scale covering bound tests

The empty set has covering number zero; singletons have covering number one and
complexity zero. At scale zero on a three-point set in dimension two, the covering
number is the cardinality and the bound is the Massart root form. At scale two a
two-point set of empirical diameter at most two has covering number at most one, so
the complexity is at most two. A constant-function class exercises the value-vector
adapter, and a direct computation exercises the empirical `L2` distance. The empty-sample
bound, the general-form bound at norm bound two, and the tight-scaling check at scale
one are covered as well.
-/

namespace Cslib.MachineLearning.Rademacher

open Real
open scoped NNReal

/-! Empty set -/

/-- The empty set has covering number zero at any scale. -/
example (α : ℝ≥0) : empiricalCoveringNumber α (∅ : Set (Fin 2 → ℝ)) = 0 := by
  simp [empiricalCoveringNumber]

/-- The covering-number bound on the empty set at a positive scale. -/
example : rademacherComplexity (∅ : Set (Fin 2 → ℝ)) ≤ 1 := by
  have hN : empiricalCoveringNumber 1 (∅ : Set (Fin 2 → ℝ)) = 0 := by
    simp [empiricalCoveringNumber]
  have hle :=
    rademacherComplexity_le_add_sqrt_log_coveringNumber (A := ∅) (α := 1)
      (fun a ha => absurd ha (Set.notMem_empty a)) (by rw [hN]; decide)
  rw [hN] at hle
  simpa using hle

/-! Empty sample -/

/-- At sample size zero the complexity is zero, so the bound reads zero at most the scale. -/
example (α : ℝ≥0) : rademacherComplexity ({0} : Set (Fin 0 → ℝ)) ≤ α := by
  have hN : empiricalCoveringNumber α ({0} : Set (Fin 0 → ℝ)) = 1 := by
    simp [empiricalCoveringNumber]
  have hle :=
    rademacherComplexity_le_add_sqrt_log_coveringNumber (A := ({0} : Set (Fin 0 → ℝ)))
      (α := α)
      (by
        intro a ha
        simp only [Set.mem_singleton_iff] at ha
        subst ha
        simp)
      (by rw [hN]; decide)
  rw [hN] at hle
  simpa using hle

/-! Singletons -/

/-- A singleton has covering number one at any scale. -/
example (v : Fin 2 → ℝ) (α : ℝ≥0) :
    empiricalCoveringNumber α ({v} : Set (Fin 2 → ℝ)) = 1 := by
  simp [empiricalCoveringNumber]

/-- A singleton has complexity zero, matching the existing supplier value. -/
example (v : Fin 2 → ℝ) : rademacherComplexity ({v} : Set (Fin 2 → ℝ)) = 0 :=
  rademacherComplexity_singleton v

/-- The covering-number bound on a concrete singleton is at most the scale. -/
example : rademacherComplexity ({![0, 0]} : Set (Fin 2 → ℝ)) ≤ (1 : ℝ≥0) := by
  have hN : empiricalCoveringNumber 1 ({![0, 0]} : Set (Fin 2 → ℝ)) = 1 := by
    simp [empiricalCoveringNumber]
  have hle :=
    rademacherComplexity_le_add_sqrt_log_coveringNumber (A := {![0, 0]}) (α := 1)
      (by
        intro a ha
        simp only [Set.mem_singleton_iff] at ha
        subst ha
        norm_num [Fin.sum_univ_two])
      (by rw [hN]; decide)
  rw [hN] at hle
  simpa using hle

/-! Scale zero -/

/-- Three points in dimension two with coordinates in the unit interval. -/
private def threePoints : Set (Fin 2 → ℝ) := {![0, 0], ![0, 1], ![1, 0]}

private lemma threePoints_ncard : threePoints.ncard = 3 := by
  have e1 : (![0, 0] : Fin 2 → ℝ) ∉ ({![0, 1], ![1, 0]} : Set (Fin 2 → ℝ)) := by
    simp
  have e2 : (![0, 1] : Fin 2 → ℝ) ∉ ({![1, 0]} : Set (Fin 2 → ℝ)) := by
    simp
  simp only [threePoints, Set.ncard_insert_of_notMem e1, Set.ncard_insert_of_notMem e2,
    Set.ncard_singleton]

private lemma threePoints_fin : threePoints.Finite := by
  simp only [threePoints]
  exact ((Set.finite_singleton _).insert _).insert _

/-- At scale zero the covering number is the set cardinality. -/
example : empiricalCoveringNumber 0 threePoints = ((3 : ℕ) : ℕ∞) := by
  have hfin : (WithLp.toLp 2 '' threePoints).Finite := threePoints_fin.image _
  have hEcard : (WithLp.toLp 2 '' threePoints).ncard = 3 := by
    rw [Set.ncard_image_of_injective _ (WithLp.toLp_injective 2), threePoints_ncard]
  simp only [empiricalCoveringNumber, zero_mul, Metric.coveringNumber_zero,
    ← hfin.cast_ncard_eq, hEcard]

/-- At scale zero the bound reduces to the Massart root form. -/
example : rademacherComplexity threePoints ≤ √(2 * Real.log 3 / 2) := by
  have hN : empiricalCoveringNumber 0 threePoints = ((3 : ℕ) : ℕ∞) := by
    have hfin : (WithLp.toLp 2 '' threePoints).Finite := threePoints_fin.image _
    have hEcard : (WithLp.toLp 2 '' threePoints).ncard = 3 := by
      rw [Set.ncard_image_of_injective _ (WithLp.toLp_injective 2), threePoints_ncard]
    simp only [empiricalCoveringNumber, zero_mul, Metric.coveringNumber_zero,
      ← hfin.cast_ncard_eq, hEcard]
  have hnorm : ∀ a ∈ threePoints, ((2 : ℕ) : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ 1 := by
    intro a ha
    simp only [threePoints, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [Fin.sum_univ_two]
  have hle := rademacherComplexity_le_add_sqrt_log_coveringNumber hnorm
    (by rw [hN]; decide)
  rw [hN] at hle
  simpa using hle

/-- Massart's lemma gives the same root form on the three-point set. -/
example : rademacherComplexity threePoints ≤
    √2 * √(2 * Real.log ↑threePoints.ncard) / ↑(2 : ℕ) :=
  rademacherComplexity_le_of_finite threePoints_fin ⟨![0, 0], by simp [threePoints]⟩
    (Real.sqrt_nonneg 2) (by
      intro a ha
      simp only [threePoints, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl <;> rw [Real.sq_sqrt (by norm_num)] <;>
        norm_num [Fin.sum_univ_two])

/-- The Massart root form agrees with the scale-zero covering bound. -/
example : √2 * √(2 * Real.log 3) / 2 = √(2 * Real.log 3 / 2) := by
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hY : (0 : ℝ) ≤ 2 * Real.log 3 := mul_nonneg (by norm_num) hlog3
  have e1 : (0 : ℝ) ≤ √2 * √(2 * Real.log 3) / 2 := by positivity
  have e2 : (√2 * √(2 * Real.log 3) / 2) ^ 2 = 2 * Real.log 3 / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hY]
    ring
  rw [← e2, Real.sqrt_sq e1]

/-- The general form at norm bound two through the explicit covering-number upper bound five. -/
example : rademacherComplexity threePoints ≤ 0 + 2 * √(2 * Real.log 5 / 2) := by
  have hN3 : empiricalCoveringNumber 0 threePoints = ((3 : ℕ) : ℕ∞) := by
    have hfin : (WithLp.toLp 2 '' threePoints).Finite := threePoints_fin.image _
    have hEcard : (WithLp.toLp 2 '' threePoints).ncard = 3 := by
      rw [Set.ncard_image_of_injective _ (WithLp.toLp_injective 2), threePoints_ncard]
    simp only [empiricalCoveringNumber, zero_mul, Metric.coveringNumber_zero,
      ← hfin.cast_ncard_eq, hEcard]
  have hN : empiricalCoveringNumber 0 threePoints ≤ ((5 : ℕ) : ℕ∞) := by
    rw [hN3]
    decide
  have hnorm : ∀ a ∈ threePoints, ((2 : ℕ) : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ (2 : ℝ) ^ 2 := by
    intro a ha
    simp only [threePoints, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [Fin.sum_univ_two]
  have hle := rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le (B := 2)
    (N := 5) (by norm_num) hnorm hN
  simpa using hle

/-! Large scale -/

/-- Two points in dimension two with coordinates in the unit interval. -/
private def twoPoints : Set (Fin 2 → ℝ) := {![0, 0], ![1, 1]}

/-- The empirical `L2` distance between the two points is one. -/
private lemma twoPoints_edist :
    empiricalL2Dist (![0, 0] : Fin 2 → ℝ) ![1, 1] = 1 := by
  have hsum : ∑ i, (((![0, 0] : Fin 2 → ℝ) i - ![1, 1] i) ^ 2) = 2 := by
    norm_num [Fin.sum_univ_two]
  unfold empiricalL2Dist
  rw [hsum, show ((↑(2 : ℕ) : ℝ))⁻¹ * 2 = 1 by norm_num, Real.sqrt_one]

/-- The two-point set has empirical diameter at most two. -/
example : empiricalL2Dist (![0, 0] : Fin 2 → ℝ) ![1, 1] ≤ 2 := by
  rw [twoPoints_edist]
  norm_num

private lemma twoPoints_ediam : Metric.ediam (WithLp.toLp 2 '' twoPoints) ≤
    ↑((2 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ))) := by
  have hdist :
      dist (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) (WithLp.toLp 2 ![1, 1]) = √2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    show √(dist (0 : ℝ) 1 ^ 2 + dist (0 : ℝ) 1 ^ 2) = √2
    norm_num [Real.dist_eq]
  have hpair : WithLp.toLp 2 '' twoPoints =
      {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]} := by
    simp [twoPoints]
  have hle : (√2 : ℝ) ≤ (((2 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ))) : ℝ) := by
    have h2 : (((2 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ))) : ℝ) = 2 * √2 := by
      simp only [Real.coe_sqrt, NNReal.coe_natCast]
      norm_num
    rw [h2]
    calc (√2 : ℝ) = 1 * √2 := (one_mul _).symm
      _ ≤ 2 * √2 := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg 2)
  rw [hpair, Metric.ediam_pair, edist_dist, hdist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hle

/-- At scale two the two-point set has covering number at most one. -/
example : empiricalCoveringNumber 2 twoPoints ≤ 1 := by
  have hle : Metric.coveringNumber ((2 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ)))
      (WithLp.toLp 2 '' twoPoints) ≤ 1 :=
    Metric.coveringNumber_le_one_of_ediam_le twoPoints_ediam
  simpa [empiricalCoveringNumber] using hle

/-- At scale two the complexity is at most two. -/
example : rademacherComplexity twoPoints ≤ 2 := by
  have hNle : empiricalCoveringNumber 2 twoPoints ≤ 1 := by
    have hle : Metric.coveringNumber ((2 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ)))
        (WithLp.toLp 2 '' twoPoints) ≤ 1 :=
      Metric.coveringNumber_le_one_of_ediam_le twoPoints_ediam
    simpa [empiricalCoveringNumber] using hle
  have hN : empiricalCoveringNumber 2 twoPoints ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hNle
  have hnorm : ∀ a ∈ twoPoints, ((2 : ℕ) : ℝ)⁻¹ * ∑ i, a i ^ 2 ≤ 1 := by
    intro a ha
    simp only [twoPoints, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> norm_num [Fin.sum_univ_two]
  have hle := rademacherComplexity_le_add_sqrt_log_coveringNumber hnorm hN
  have htoNat : (empiricalCoveringNumber 2 twoPoints).toNat ≤ 1 :=
    ENat.toNat_le_toNat hNle (by decide)
  have hlog : Real.log ↑(empiricalCoveringNumber 2 twoPoints).toNat = 0 := by
    rcases Nat.eq_zero_or_pos (empiricalCoveringNumber 2 twoPoints).toNat with h0 | hpos
    · simp [h0]
    · have h1 : (empiricalCoveringNumber 2 twoPoints).toNat = 1 := by omega
      simp [h1]
  rw [hlog] at hle
  simpa using hle

private lemma twoPoints_ediam_one : Metric.ediam (WithLp.toLp 2 '' twoPoints) ≤
    ↑((1 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ))) := by
  have hdist :
      dist (WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ)) (WithLp.toLp 2 ![1, 1]) = √2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    show √(dist (0 : ℝ) 1 ^ 2 + dist (0 : ℝ) 1 ^ 2) = √2
    norm_num [Real.dist_eq]
  have hpair : WithLp.toLp 2 '' twoPoints =
      {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1]} := by
    simp [twoPoints]
  have hle : (√2 : ℝ) ≤ (((1 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ))) : ℝ) := by
    have h2 : (((1 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ))) : ℝ) = 1 * √2 := by
      simp only [Real.coe_sqrt, NNReal.coe_natCast]
      norm_num
    rw [h2, one_mul]
  rw [hpair, Metric.ediam_pair, edist_dist, hdist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hle

/-- At scale one the two-point set has covering number at most one: the radius `√2`
meets the Euclidean distance exactly, so this check fails without the `√n` factor in the
radius. -/
example : empiricalCoveringNumber 1 twoPoints ≤ 1 := by
  have hle : Metric.coveringNumber ((1 : ℝ≥0) * NNReal.sqrt (↑(2 : ℕ)))
      (WithLp.toLp 2 '' twoPoints) ≤ 1 :=
    Metric.coveringNumber_le_one_of_ediam_le twoPoints_ediam_one
  simpa [empiricalCoveringNumber] using hle

/-! Value-vector adapter -/

/-- A constant-function class through `sampleValues`. -/
example : rademacherComplexity
    (sampleValues ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)) id) ≤ 1 := by
  have hF : ∀ f ∈ ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)), ∀ i,
      |f (id i)| ≤ 1 := by
    intro f hf i
    simp only [Set.mem_singleton_iff] at hf
    subst hf
    simp
  have hsing : sampleValues ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)) id =
      {(fun _ : Fin 2 => (1 : ℝ))} := by
    simp [sampleValues]
  have hN : empiricalCoveringNumber 1
      (sampleValues ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)) id) ≠ ⊤ := by
    rw [hsing]
    simp only [empiricalCoveringNumber, Set.image_singleton,
      Metric.coveringNumber_singleton]
    decide
  have hN1 : empiricalCoveringNumber 1
      (sampleValues ({fun _ : Fin 2 => (1 : ℝ)} : Set (Fin 2 → ℝ)) id) = 1 := by
    rw [hsing]
    simp [empiricalCoveringNumber]
  have hle := rademacherComplexity_sampleValues_le hF hN
  rw [hN1] at hle
  simpa using hle

/-- Direct `empiricalL2Dist` computation on a two-dimensional example. -/
example : empiricalL2Dist (![0, 0] : Fin 2 → ℝ) ![1, 1] = 1 := twoPoints_edist

#print axioms rademacherComplexity_le_of_finiteCover
#print axioms sqrt_mul_empiricalL2Dist
#print axioms rademacherComplexity_le_add_mul_sqrt_log_of_coveringNumber_le
#print axioms rademacherComplexity_le_add_sqrt_log_coveringNumber
#print axioms rademacherComplexity_sampleValues_le_of_le
#print axioms rademacherComplexity_sampleValues_le

end Cslib.MachineLearning.Rademacher
