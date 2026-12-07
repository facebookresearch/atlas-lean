/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.LatticeCenteredBody
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Geometry.Convex.LatticeCenteredBody

open MathlibExt.Geometry.Convex MeasureTheory Set

private def box (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun _ => a) (fun _ => b)

private theorem mem_interior_box {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ interior (box n a b) ↔ ∀ i, a < x i ∧ x i < b := by
  rw [box, ← pi_univ_Icc, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

-- The normalization is product Lebesgue volume, also in dimension zero.
example (n : ℕ) : volume.real (box n 0 1) = 1 := by
  change (volume (box n 0 1)).toReal = 1
  rw [box, Real.volume_Icc_pi_toReal (fun _ => zero_le_one)]
  simp

-- Side length 3/2 in both coordinates: area 9/4, not 2! times 9/4.
private theorem square_volume : volume.real (box 2 (-(3 / 4)) (3 / 4)) = 9 / 4 := by
  change (volume (box 2 (-(3 / 4)) (3 / 4))).toReal = 9 / 4
  rw [box, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
  norm_num [Fin.prod_univ_succ]

-- Independently compute zero first moments by applying the change of variables x ↦ -x.
private theorem symmetric_box_moment {n : ℕ} (a : ℝ) (i : Fin n) :
    (∫ x in box n (-a) a, x i ∂volume) = 0 := by
  have hpre : (fun x : Fin n → ℝ => -x) ⁻¹' box n (-a) a = box n (-a) a := by
    ext x
    change (-x ∈ Icc _ _) ↔ x ∈ Icc _ _
    simp only [mem_Icc, Pi.le_def, Pi.neg_apply, neg_le_neg_iff, neg_le]
    exact and_comm
  have h := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding (fun x => x i) (box n (-a) a)
  rw [hpre] at h
  change (∫ x in box n (-a) a, -(x i) ∂volume) = _ at h
  rw [integral_neg] at h
  linarith

example (i : Fin 2) : (⨍ x in box 2 (-(3 / 4)) (3 / 4), x ∂volume) i = 0 := by
  rw [setAverage_id_apply (by exact isCompact_Icc), square_volume, symmetric_box_moment, mul_zero]

-- This also checks the boundary at radius one: the integer faces do not count.
private theorem symmetric_box_lattice {n : ℕ} {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    interiorLatticePoints (box n (-a) a) = {0} := by
  ext z
  rw [mem_interiorLatticePoints, mem_interior_box, mem_singleton_iff]
  constructor
  · intro hz
    funext i
    have hlo : (-1 : ℝ) < (z i : ℝ) := by linarith [(hz i).1]
    have hhi : (z i : ℝ) < 1 := (hz i).2.trans_le hb
    have hlo' : (-1 : ℤ) < z i := by exact_mod_cast hlo
    have hhi' : z i < 1 := by exact_mod_cast hhi
    change z i = 0
    omega
  · rintro rfl i
    simpa using ha

example : interiorLatticePoints (box 2 (-1) 1) = {0} :=
  symmetric_box_lattice (by norm_num) le_rfl

-- A boundary lattice point is present in the closed square but is not in its interior.
example : (1 : Fin 2 → ℝ) ∈ box 2 (-1) 1 ∧ (1 : Fin 2 → ℤ) ∉
    interiorLatticePoints (box 2 (-1) 1) := by
  refine ⟨⟨fun _ => by norm_num, le_rfl⟩, ?_⟩
  rw [mem_interiorLatticePoints, mem_interior_box]
  intro h
  simpa using (h 0).2

-- Application to a genuine convex body with nonintegral vertices.
example : IsLatticeCenteredBody (box 2 (-(3 / 4)) (3 / 4)) := by
  apply isLatticeCenteredBody_iff.mpr
  exact ⟨convex_Icc _ _, isCompact_Icc, ⟨0, mem_interior_box.mpr (by intro i; norm_num)⟩,
    symmetric_box_moment _, symmetric_box_lattice (by norm_num) (by norm_num)⟩

-- For [1/4, 3/2], length = 5/4 and the integral of x is (9/4 - 1/16)/2 = 35/32.
private theorem translated_volume : volume.real (box 1 (1 / 4) (3 / 2)) = 5 / 4 := by
  change (volume (box 1 (1 / 4) (3 / 2))).toReal = 5 / 4
  rw [box, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
  norm_num [Fin.prod_univ_succ]

private theorem translated_moment :
    (∫ x in box 1 (1 / 4) (3 / 2), x 0 ∂volume) = 35 / 32 := by
  calc
    (∫ x in box 1 (1 / 4) (3 / 2), x 0 ∂volume) = ∫ t in Icc (1 / 4 : ℝ) (3 / 2), t := by
      have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding id (Icc (1 / 4 : ℝ) (3 / 2))
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc (1 / 4 : ℝ) (3 / 2) =
          box 1 (1 / 4) (3 / 2) := by
        ext x
        change (1 / 4 ≤ x 0 ∧ x 0 ≤ 3 / 2) ↔ (∀ i, 1 / 4 ≤ x i) ∧ (∀ i, x i ≤ 3 / 2)
        simp [Fin.forall_fin_one]
      rw [hpre] at h
      exact h
    _ = 35 / 32 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 2)]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t ^ 2 / 2) (f' := fun t : ℝ => t)
        (a := 1 / 4) (b := 3 / 2) (fun t _ => by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1
          ring)
        (continuous_id.intervalIntegrable _ _)
      rw [h]
      norm_num

-- The mean is 7/8, not the unnormalized first moment 35/32.
example : (⨍ x in box 1 (1 / 4) (3 / 2), x ∂volume) 0 = 7 / 8 := by
  rw [setAverage_id_apply (by exact isCompact_Icc), translated_volume, translated_moment]
  norm_num

example : interiorLatticePoints (box 1 (1 / 4) (3 / 2)) = {1} := by
  ext z
  rw [mem_interiorLatticePoints, mem_interior_box, mem_singleton_iff]
  constructor
  · intro hz
    have hlo : (0 : ℝ) < (z 0 : ℝ) := by linarith [(hz 0).1]
    have hhi : (z 0 : ℝ) < 2 := by linarith [(hz 0).2]
    have hlo' : (0 : ℤ) < z 0 := by exact_mod_cast hlo
    have hhi' : z 0 < 2 := by exact_mod_cast hhi
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change z 0 = 1
    omega
  · rintro rfl i
    norm_num

example : ¬ IsLatticeCenteredBody (box 1 (1 / 4) (3 / 2)) := by
  intro h
  have hm := (isLatticeCenteredBody_iff.mp h).2.2.2.1 0
  rw [translated_moment] at hm
  norm_num at hm

-- Zero moments do not suffice: widening the symmetric interval makes 1 an interior point.
example : ¬ IsLatticeCenteredBody (box 1 (-(3 / 2)) (3 / 2)) := by
  intro h
  have hlat := (isLatticeCenteredBody_iff.mp h).2.2.2.2
  have hone : (1 : Fin 1 → ℤ) ∈ interiorLatticePoints (box 1 (-(3 / 2)) (3 / 2)) := by
    rw [mem_interiorLatticePoints, mem_interior_box]
    intro i
    norm_num
  rw [hlat, mem_singleton_iff] at hone
  have hcoord := congrFun hone (0 : Fin 1)
  norm_num at hcoord

-- The singleton at coordinate 1 has zero volume, so its coordinate average is zero.
example : (⨍ x in ({1} : Set (Fin 1 → ℝ)), x ∂volume) 0 = 0 := by
  have hK : IsCompact ({1} : Set (Fin 1 → ℝ)) := isCompact_singleton
  have hvol : volume.real ({1} : Set (Fin 1 → ℝ)) = 0 := by simp [Measure.real]
  rw [setAverage_id_apply hK, hvol, inv_zero, zero_mul]

end MathlibExtTest.Geometry.Convex.LatticeCenteredBody
