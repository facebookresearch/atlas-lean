/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import MathlibExt.Probability.CdfContinuityPoints

/-!
# Strictly increasing functions with derivative zero almost everywhere

Placing positive mass at a dense sequence makes every interval carry mass. The cumulative
function therefore increases strictly, while its Stieltjes measure is singular. Its jumps
record exactly the distinct points of the sequence, even when some points occur repeatedly.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set Filter Function
open scoped ENNReal Topology

open MathlibExt.Probability.CdfContinuityPoints

namespace MeasureTheory

/-- **A dense atomic distribution has a strictly increasing CDF with derivative zero a.e.**
Let $(d_n)$ be a dense sequence in the real line, with positive weights $w_n$ summing to one.
For $\mu=\sum_n w_n\delta_{d_n}$, the cumulative function $F(x)=\mu((-\infty,x])$ is strictly
increasing and has derivative zero at almost every point for Lebesgue measure. It is continuous
at $x$ exactly when $x$ is not one of the $d_n$.

Source: derived here. The existence question is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §14.6, Exercise 14.10, p. 139,
https://bass.math.uconn.edu/. The hint on p. 439 uses scaled Cantor–Lebesgue functions and
translates. The dense atomic construction and its precise set of jumps are derived here. -/
theorem dense_atomic_cdf_strictMono_flat {d : ℕ → ℝ} (hd : DenseRange d) {w : ℕ → ℝ≥0∞}
    (hw : ∀ n, 0 < w n) (hs : ∑' n, w n = 1) :
    let μ := Measure.sum fun n ↦ w n • dirac (d n)
    StrictMono (cdf μ) ∧ (∀ᵐ x : ℝ, HasDerivAt (cdf μ) 0 x) ∧
      ∀ x : ℝ, ContinuousAt (cdf μ) x ↔ x ∉ range d := by
  let μ := Measure.sum fun n ↦ w n • dirac (d n)
  have hprob : IsProbabilityMeasure μ := ⟨by simpa [μ, Measure.sum_apply] using hs⟩
  have ha (n : ℕ) {s : Set ℝ} (h : d n ∈ s) : 0 < μ s := by
    have hle := (Measure.le_sum (fun k ↦ w k • dirac (d k)) n) s
    exact (hw n).trans_le (by simpa [μ, smul_apply, dirac_apply_of_mem h] using hle)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨n, hn⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hxy)
    have hpos := ha n (s := Ioc x y) ⟨hn.1, hn.2.le⟩
    rw [measure_Ioc_eq_ofReal_cdf μ] at hpos
    exact sub_pos.mp (ENNReal.ofReal_pos.mp hpos)
  · have hm : μ ⟂ₘ volume := MutuallySingular.sum_left.mpr fun n ↦
      (mutuallySingular_dirac (d n) volume).smul (w n)
    have H := (cdf μ).ae_hasDerivAt
    rw [measure_cdf] at H
    filter_upwards [H, (rnDeriv_eq_zero μ volume).mpr hm] with x hx hz
    simpa [hz] using hx
  · intro x
    change ContinuousAt (cdf μ) x ↔ _
    rw [continuousAt_cdf_iff_measure_singleton_eq_zero]
    constructor
    · rintro h ⟨n, rfl⟩
      exact (ha n (s := {d n}) rfl).ne' h
    · intro h
      rw [show μ = Measure.sum (fun n ↦ w n • dirac (d n)) from rfl, Measure.sum_apply _
        (measurableSet_singleton x)]
      have hh (n : ℕ) : d n ≠ x := fun hn ↦ h ⟨n, hn⟩
      simp [hh]

/-- **A strictly increasing real function can have derivative zero almost everywhere.**
There exists a real function on the line which is strictly increasing, takes values in
$[0,1]$, and has derivative zero Lebesgue almost everywhere. In particular it is not
constant on any nonempty open interval. The witness is discontinuous precisely at the rationals.

Source: the existence question is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §14.6, Exercise 14.10, p. 139, https://bass.math.uconn.edu/.
The hint on p. 439 constructs an example using Cantor–Lebesgue functions. The bounded
example with jumps precisely at the rationals is an alternative constructed here. -/
theorem exists_strictMono_ae_hasDerivAt_zero_rational_jumps :
    ∃ f : ℝ → ℝ, StrictMono f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x : ℝ, HasDerivAt f 0 x) ∧ ∀ x : ℝ, ContinuousAt f x ↔ x ∉ range ((↑) : ℚ → ℝ) := by
  let q (n : ℕ) : ℚ := (Encodable.decode n).getD 0
  have hq : Surjective q := Encodable.surjective_decode_getD ℚ 0
  let d (n : ℕ) := (q n : ℝ)
  have he : range d = range ((↑) : ℚ → ℝ) := by
    change range (((↑) : ℚ → ℝ) ∘ q) = _
    rw [range_comp, hq.range_eq, image_univ]
  have hd : DenseRange d := by rw [DenseRange, he]; exact Rat.denseRange_cast
  let w (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have hs : ∑' n, w n = 1 := by
    rw [show (∑' n, w n) = _ from ENNReal.tsum_geometric_add_one (2⁻¹ : ℝ≥0∞),
      ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)
  have hw (n : ℕ) : 0 < w n := pos_iff_ne_zero.mpr
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))
  have H := dense_atomic_cdf_strictMono_flat hd hw hs
  let μ := Measure.sum fun n ↦ w n • dirac (d n)
  exact ⟨cdf μ, H.1, fun x ↦ ⟨cdf_nonneg μ x, cdf_le_one μ x⟩, H.2.1, he ▸ H.2.2⟩

end MeasureTheory
