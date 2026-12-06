/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ArakelovGromovInequality

/-!
# Tests for Gromov's inequality

Corollaries of `MetaMathlibExt.gromov_sup_pow_le_integral` for exponents in each range of the
ceiling `⌈p⌉`: for `0 < p ≤ 1` the factor `⌈p⌉ ^ (2n)` is `1`; for `p = 5/2` it is `3 ^ (2n)`; for
`p = 2` and one line bundle the inequality compares the sup norm with the `L²` norm,
`|s|(x) ≤ C' (m + 1)^n ‖s‖_{L²}`. A section whose `p`-th power of the norm has integral zero
has vanishing pointwise norm.
-/

open MeasureTheory MetaMathlibExt
open scoped Manifold ContDiff

namespace MathlibExtTest.AlgebraicGeometry.ArakelovGromovInequality

/-- The pointwise norm of a section is nonnegative. -/
theorem pointwiseNorm_nonneg {n k l : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] {U : Gromov.ChartCover n k M} {H : Gromov.HermitianLines U l}
    {m : Fin l → ℕ} (s : Gromov.Section H m) (x : M) : 0 ≤ s.pointwiseNorm x :=
  mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun a _ ↦
    pow_nonneg (H.weight_pos a _ x (U.covers x).choose_spec).le _)

variable {n k l : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
  [MeasurableSpace M] [BorelSpace M]

/-- For exponents `0 < p ≤ 1` the ceiling factor is `1`. -/
theorem sup_rpow_le_of_le_one (U : Gromov.ChartCover n k M) (Ω : Gromov.PositiveVolume U)
    (H : Gromov.HermitianLines U l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (m : Fin l → ℕ) (s : Gromov.Section H m)
      (x : M), s.pointwiseNorm x ^ p ≤
        C * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) * ∫ y, s.pointwiseNorm y ^ p ∂Ω.measure := by
  obtain ⟨C, hC, h⟩ := gromov_sup_pow_le_integral U Ω H
  refine ⟨C, hC, fun p hp hp1 m s x ↦ ?_⟩
  have hceil : ⌈p⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num [hp], by norm_num [hp1]⟩
  simpa [hceil] using h p hp m s x

/-- For `p = 5/2` the ceiling factor is `3 ^ (2n)`. -/
theorem sup_rpow_five_halves_le (U : Gromov.ChartCover n k M) (Ω : Gromov.PositiveVolume U)
    (H : Gromov.HermitianLines U l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fin l → ℕ) (s : Gromov.Section H m) (x : M),
      s.pointwiseNorm x ^ (5 / 2 : ℝ) ≤ C * 3 ^ (2 * n) * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) *
        ∫ y, s.pointwiseNorm y ^ (5 / 2 : ℝ) ∂Ω.measure := by
  obtain ⟨C, hC, h⟩ := gromov_sup_pow_le_integral U Ω H
  refine ⟨C, hC, fun m s x ↦ ?_⟩
  have hceil : ⌈(5 / 2 : ℝ)⌉ = 3 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa [hceil] using h (5 / 2) (by norm_num) m s x

/-- **Sup norm and `L²` norm.** For one Hermitian line bundle, `p = 2` gives a constant `C' > 0`
with `|s|(x) ≤ C' (m + 1)^n (∫ |s|² dΩ)^{1/2}` for every degree `m` and section `s` of `mH`. -/
theorem sup_le_mul_sqrt_integral_sq (U : Gromov.ChartCover n k M)
    (Ω : Gromov.PositiveVolume U) (H : Gromov.HermitianLines U 1) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (m : ℕ) (s : Gromov.Section H fun _ ↦ m) (x : M),
      s.pointwiseNorm x ≤
        C' * ((m : ℝ) + 1) ^ n * Real.sqrt (∫ y, s.pointwiseNorm y ^ 2 ∂Ω.measure) := by
  obtain ⟨C, hC, h⟩ := gromov_sup_pow_le_integral U Ω H
  refine ⟨2 ^ n * Real.sqrt C, by positivity, fun m s x ↦ ?_⟩
  have hceil : ⌈(2 : ℝ)⌉ = 2 := by norm_num
  have hx := h 2 two_pos (fun _ ↦ m) s x
  simp only [hceil, Real.rpow_eq_pow, Real.rpow_two, Finset.univ_unique, Finset.sum_singleton,
    Int.cast_ofNat] at hx
  have hI : 0 ≤ ∫ y, s.pointwiseNorm y ^ 2 ∂Ω.measure :=
    integral_nonneg fun y ↦ sq_nonneg _
  calc s.pointwiseNorm x = Real.sqrt (s.pointwiseNorm x ^ 2) :=
        (Real.sqrt_sq (pointwiseNorm_nonneg s x)).symm
    _ ≤ Real.sqrt (C * 2 ^ (2 * n) * (1 + (m : ℝ)) ^ (2 * n) *
          ∫ y, s.pointwiseNorm y ^ 2 ∂Ω.measure) := Real.sqrt_le_sqrt hx
    _ = 2 ^ n * Real.sqrt C * ((m : ℝ) + 1) ^ n *
          Real.sqrt (∫ y, s.pointwiseNorm y ^ 2 ∂Ω.measure) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul hC.le, pow_mul', pow_mul', Real.sqrt_sq (by positivity),
          Real.sqrt_sq (by positivity)]
        ring

/-- A section whose norm to a power `p > 0` has integral zero has vanishing pointwise norm. -/
theorem pointwiseNorm_eq_zero_of_integral_eq_zero (U : Gromov.ChartCover n k M)
    (Ω : Gromov.PositiveVolume U) (H : Gromov.HermitianLines U l) {p : ℝ} (hp : 0 < p)
    {m : Fin l → ℕ} (s : Gromov.Section H m)
    (hs : ∫ y, s.pointwiseNorm y ^ p ∂Ω.measure = 0) (x : M) : s.pointwiseNorm x = 0 := by
  obtain ⟨C, -, h⟩ := gromov_sup_pow_le_integral U Ω H
  have hx := h p hp m s x
  simp only [Real.rpow_eq_pow, hs, mul_zero] at hx
  exact (Real.rpow_eq_zero (pointwiseNorm_nonneg s x) hp.ne').mp
    (le_antisymm hx (Real.rpow_nonneg (pointwiseNorm_nonneg s x) p))

end MathlibExtTest.AlgebraicGeometry.ArakelovGromovInequality
