/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.Acoustics.MachCone
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for the Mach cone of a supersonic point source

With wave speed `1` and source speed `2`, the half-angle `π / 6` has sine `1 / 2` and the
contact circle at `s = 1` contains `(-3 / 2, √3 / 2, 0)` with radius `√3 / 2`; it lies on the
wavefront, in the cone and on its boundary, and in the envelope union. With wave speed `2`
and source speed `1`, the point `(1, 0, 0)` on the `s' = 1` sphere lies strictly inside the
`s = 2` ball at distance `3 < 4`. With equal speeds `1`, the `s' = 1` and `s = 2` spheres meet
exactly at the origin, which lies on both, while `(-2, 0, 0)` lies only on the first.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 51-1 and 51-2,
https://www.feynmanlectures.caltech.edu/I_51.html. Figure 51–1 and Eq. (51.1) give the supersonic
cone and its half-angle. The source does not prove the contact-circle coordinate formulas or the
nesting and single-point intersection for `v ≤ c`.
-/

namespace MathlibExtTest.Physics.MachCone

open Set

private noncomputable def pSup : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-3/2, Real.sqrt 3 / 2, 0]

private lemma pSup_rho : Real.sqrt (pSup 1 ^ 2 + pSup 2 ^ 2) = Real.sqrt 3 / 2 := by
  have e1 : pSup 1 = Real.sqrt 3 / 2 := rfl
  have e2 : pSup 2 = 0 := rfl
  rw [e1, e2]
  have hsq : (Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma pSup_ne_zero : pSup ≠ 0 := by
  intro h
  have e0 : pSup 0 = -3/2 := rfl
  rw [h] at e0
  have e00 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  rw [e00] at e0
  exact (by norm_num : (0:ℝ) ≠ -3/2) e0

private lemma pi_six_mem : Real.pi / 6 ∈ Ioo 0 (Real.pi / 2) := by
  constructor
  · apply div_pos Real.pi_pos (by norm_num)
  · have hpi : 0 < Real.pi := Real.pi_pos
    linarith [hpi]

-- Supersonic: contact circle point lies on wavefront, cone boundary and envelope.
example : pSup ∈ Metric.sphere (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (1:ℝ) ∧
    pSup ∈ {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * Real.tan (Real.pi / 6)} ∧
    pSup ∈ frontier {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * Real.tan (Real.pi / 6)} ∧
    pSup ∈ frontier {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * Real.tan (Real.pi / 6)} \ {0} ∧
    pSup ∈ ⋃ (s : ℝ) (_hs : 0 < s), {p : EuclideanSpace ℝ (Fin 3) |
      p 0 = -((2:ℝ) ^ 2 - (1:ℝ) ^ 2) * s / 2 ∧
        Real.sqrt (p 1 ^ 2 + p 2 ^ 2) =
          (1:ℝ) * s * Real.sqrt ((2:ℝ) ^ 2 - (1:ℝ) ^ 2) / 2} ∧
    0 < (1:ℝ) * 1 * Real.sqrt ((2:ℝ) ^ 2 - (1:ℝ) ^ 2) / 2 := by
  have hmain := MathlibExt.Physics.machCone_of_pointSource (c := 1) (v := 2) (by norm_num)
    (by norm_num)
  obtain ⟨hsup, -⟩ := hmain
  have hsup' := hsup (by norm_num) (Real.pi / 6) pi_six_mem Real.sin_pi_div_six
  obtain ⟨-, hFront, hS, hEnv⟩ := hsup'
  have h1 := hS 1 (by norm_num)
  obtain ⟨hsub, hRpos, hinter⟩ := h1
  have hp0 : pSup 0 = -3/2 := rfl
  have htan_eq : -pSup 0 * Real.tan (Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [hp0, Real.tan_pi_div_six]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith [h3, hsqrt_ne]
  have hfront_mem : pSup ∈ Metric.sphere (WithLp.toLp 2 ![(-(2:ℝ)) * 1, 0, 0]) ((1:ℝ) * 1) ∩
      frontier {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ≤ 0 ∧ (fun q => Real.sqrt (q 1 ^ 2 + q 2 ^ 2)) p ≤
          -p 0 * Real.tan (Real.pi / 6)} := by
    rw [hinter]
    constructor
    · have e0 : pSup 0 = -3/2 := rfl
      rw [e0]
      norm_num
    · show (fun q : EuclideanSpace ℝ (Fin 3) => Real.sqrt (q 1 ^ 2 + q 2 ^ 2)) pSup =
        (fun s : ℝ => (1:ℝ) * s * Real.sqrt ((2:ℝ) ^ 2 - (1:ℝ) ^ 2) / 2) 1
      dsimp only
      rw [pSup_rho]
      norm_num
  obtain ⟨hpS, -⟩ := hfront_mem
  have hK : pSup ∈ {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * Real.tan (Real.pi / 6)} :=
    hsub hpS
  have hpS' : pSup ∈ Metric.sphere (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (1:ℝ) := by
    have hc : (-(2:ℝ)) * 1 = -2 := by norm_num
    have hr : (1:ℝ) * 1 = 1 := by norm_num
    rw [hc, hr] at hpS
    exact hpS
  have hp0le : pSup 0 ≤ 0 := by rw [hp0]; norm_num
  have hρeq : Real.sqrt (pSup 1 ^ 2 + pSup 2 ^ 2) = -pSup 0 * Real.tan (Real.pi / 6) := by
    rw [pSup_rho]
    exact htan_eq.symm
  have hF : pSup ∈ frontier {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * Real.tan (Real.pi / 6)} := by
    rw [hFront]
    exact ⟨hp0le, hρeq⟩
  have hsdiff : pSup ∈ frontier {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * Real.tan (Real.pi / 6)} \ {0} :=
    ⟨hF, pSup_ne_zero⟩
  have hunion : pSup ∈ ⋃ (s : ℝ) (_hs : 0 < s), {p : EuclideanSpace ℝ (Fin 3) |
      p 0 = -((2:ℝ) ^ 2 - (1:ℝ) ^ 2) * s / 2 ∧
        Real.sqrt (p 1 ^ 2 + p 2 ^ 2) =
          (1:ℝ) * s * Real.sqrt ((2:ℝ) ^ 2 - (1:ℝ) ^ 2) / 2} := by
    rw [← hEnv]
    exact hsdiff
  exact ⟨hpS', hK, hF, hsdiff, hunion, hRpos⟩


private def pSub : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

private lemma pSub_mem_sphere :
    pSub ∈ Metric.sphere (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) ((2:ℝ) * 1) := by
  rw [Metric.mem_sphere]
  have h1 : dist pSub (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) ^ 2 = ((2:ℝ) * 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs]
    have e0 : pSub 0 = 1 := rfl
    have e1 : pSub 1 = 0 := rfl
    have e2 : pSub 2 = 0 := rfl
    have c0 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 0 = (-(1:ℝ)) * 1 := rfl
    have c1 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 1 = 0 := rfl
    have c2 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 2 = 0 := rfl
    rw [e0, e1, e2, c0, c1, c2]
    norm_num
  have hdist : 0 ≤ dist pSub (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) := dist_nonneg
  have hr : 0 ≤ (2:ℝ) * 1 := by norm_num
  exact (pow_left_inj₀ hdist hr two_ne_zero).mp h1

private lemma pSub_dist : dist pSub (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) = 3 := by
  have h1 : dist pSub (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) ^ 2 = (3:ℝ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs]
    have e0 : pSub 0 = 1 := rfl
    have e1 : pSub 1 = 0 := rfl
    have e2 : pSub 2 = 0 := rfl
    have c0 : ((![(-(1:ℝ)) * 2, 0, 0] : Fin 3 → ℝ)) 0 = (-(1:ℝ)) * 2 := rfl
    have c1 : ((![(-(1:ℝ)) * 2, 0, 0] : Fin 3 → ℝ)) 1 = 0 := rfl
    have c2 : ((![(-(1:ℝ)) * 2, 0, 0] : Fin 3 → ℝ)) 2 = 0 := rfl
    rw [e0, e1, e2, c0, c1, c2]
    norm_num
  have hdist : 0 ≤ dist pSub (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) := dist_nonneg
  have hr : 0 ≤ (3:ℝ) := by norm_num
  exact (pow_left_inj₀ hdist hr two_ne_zero).mp h1

-- Subsonic strict: point on inner sphere lies strictly inside outer ball.
example : pSub ∈ Metric.closedBall (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (4:ℝ) ∧
    pSub ∈ Metric.ball (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (4:ℝ) ∧
    dist pSub (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) = 3 := by
  have hmain := MathlibExt.Physics.machCone_of_pointSource (c := 2) (v := 1) (by norm_num)
    (by norm_num)
  obtain ⟨-, hsub⟩ := hmain
  have h1 := hsub (by norm_num) 1 2 (by norm_num) (by norm_num)
  obtain ⟨hclosed, hopen, -⟩ := h1
  have hmem_closed : pSub ∈ Metric.closedBall (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0])
      ((2:ℝ) * 2) := hclosed pSub_mem_sphere
  have hmem_open : pSub ∈ Metric.ball (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) ((2:ℝ) * 2) :=
    hopen (by norm_num) pSub_mem_sphere
  have hc : (-(1:ℝ)) * 2 = -2 := by norm_num
  have hr : (2:ℝ) * 2 = 4 := by norm_num
  rw [hc, hr] at hmem_closed hmem_open
  have hdist : dist pSub (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) = 3 := by
    have h := pSub_dist
    norm_num at h
    exact h
  exact ⟨hmem_closed, hmem_open, hdist⟩


private def pOut : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2, 0, 0]

private lemma pOut_mem_sphere1 :
    pOut ∈ Metric.sphere (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) ((1:ℝ) * 1) := by
  rw [Metric.mem_sphere]
  have h1 : dist pOut (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) ^ 2 = ((1:ℝ) * 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs]
    have e0 : pOut 0 = -2 := rfl
    have e1 : pOut 1 = 0 := rfl
    have e2 : pOut 2 = 0 := rfl
    have c0 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 0 = (-(1:ℝ)) * 1 := rfl
    have c1 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 1 = 0 := rfl
    have c2 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 2 = 0 := rfl
    rw [e0, e1, e2, c0, c1, c2]
    norm_num
  have hdist : 0 ≤ dist pOut (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) := dist_nonneg
  have hr : 0 ≤ (1:ℝ) * 1 := by norm_num
  exact (pow_left_inj₀ hdist hr two_ne_zero).mp h1

private lemma pOut_ne_zero : pOut ≠ 0 := by
  intro h
  have e0 : pOut 0 = -2 := rfl
  rw [h] at e0
  have e00 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  rw [e00] at e0
  exact (by norm_num : (0:ℝ) ≠ -2) e0

private lemma zero_mem_sphere1 :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) ((1:ℝ) * 1) := by
  rw [Metric.mem_sphere]
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) ^ 2 = ((1:ℝ) * 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs]
    have e0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
    have e1 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
    have e2 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
    have c0 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 0 = (-(1:ℝ)) * 1 := rfl
    have c1 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 1 = 0 := rfl
    have c2 : ((![(-(1:ℝ)) * 1, 0, 0] : Fin 3 → ℝ)) 2 = 0 := rfl
    rw [e0, e1, e2, c0, c1, c2]
    norm_num
  have hdist : 0 ≤ dist (0 : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![(-(1:ℝ)) * 1, 0, 0]) := dist_nonneg
  have hr : 0 ≤ (1:ℝ) * 1 := by norm_num
  exact (pow_left_inj₀ hdist hr two_ne_zero).mp h1

private lemma zero_mem_sphere2 :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) ((1:ℝ) * 2) := by
  rw [Metric.mem_sphere]
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) ^ 2 = ((1:ℝ) * 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs]
    have e0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
    have e1 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
    have e2 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
    have c0 : ((![(-(1:ℝ)) * 2, 0, 0] : Fin 3 → ℝ)) 0 = (-(1:ℝ)) * 2 := rfl
    have c1 : ((![(-(1:ℝ)) * 2, 0, 0] : Fin 3 → ℝ)) 1 = 0 := rfl
    have c2 : ((![(-(1:ℝ)) * 2, 0, 0] : Fin 3 → ℝ)) 2 = 0 := rfl
    rw [e0, e1, e2, c0, c1, c2]
    norm_num
  have hdist : 0 ≤ dist (0 : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![(-(1:ℝ)) * 2, 0, 0]) := dist_nonneg
  have hr : 0 ≤ (1:ℝ) * 2 := by norm_num
  exact (pow_left_inj₀ hdist hr two_ne_zero).mp h1

-- Sonic: equal speeds give single-point intersection at the origin.
example : Metric.sphere (WithLp.toLp 2 ![(-1:ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) (1:ℝ) ∩
      Metric.sphere (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (2:ℝ) = ({0} : Set _) ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (WithLp.toLp 2 ![(-1:ℝ), 0, 0]) (1:ℝ) ∩
        Metric.sphere (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (2:ℝ) ∧
    pOut ∈ Metric.sphere (WithLp.toLp 2 ![(-1:ℝ), 0, 0]) (1:ℝ) ∧ pOut ∉
      Metric.sphere (WithLp.toLp 2 ![(-1:ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) (1:ℝ) ∩
        Metric.sphere (WithLp.toLp 2 ![(-2:ℝ), 0, 0]) (2:ℝ) := by
  have hmain := MathlibExt.Physics.machCone_of_pointSource (c := 1) (v := 1) (by norm_num)
    (by norm_num)
  obtain ⟨-, hsub⟩ := hmain
  have h1 := hsub (by norm_num) 1 2 (by norm_num) (by norm_num)
  obtain ⟨-, -, hsonic⟩ := h1
  have heq := hsonic (by norm_num : (1:ℝ) = 1)
  dsimp only at heq
  have hc1 : (-(1:ℝ)) * 1 = -1 := by norm_num
  have hr1 : (1:ℝ) * 1 = 1 := by norm_num
  have hc2 : (-(1:ℝ)) * 2 = -2 := by norm_num
  have hr2 : (1:ℝ) * 2 = 2 := by norm_num
  rw [hc1, hr1, hc2, hr2] at heq
  refine ⟨heq, ?_, ?_, ?_⟩
  · have h1 := zero_mem_sphere1
    have h2 := zero_mem_sphere2
    rw [hc1, hr1] at h1
    rw [hc2, hr2] at h2
    exact ⟨h1, h2⟩
  · have h := pOut_mem_sphere1
    rw [hc1, hr1] at h
    exact h
  · rw [heq]
    simp only [mem_singleton_iff]
    exact pOut_ne_zero

end MathlibExtTest.Physics.MachCone
