/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Increment bound for planar continuous Turán numbers

For every planar pattern, increasing the side length from $n > 0$ to $n + \delta$ with
$0 < \delta < n$ increases the continuous Turán number by at most the area of the discarded
shell, which is strictly less than $3n\delta$.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Lemma 2.6 (p. 6) and Proposition 2.7 (p. 7); monotonicity is Lemma 2.4 (p. 5).
  <https://math.colgate.edu/~integers/y1/y1.pdf>
* The shell estimate uses the same decomposition as `opxD_add_lt` in
  `MathlibExt.Combinatorics.ContinuousTuran`.
-/

namespace MetaMathlibExt

open Set MeasureTheory in
/-- **Increment bound for the continuous Turán number.** Let $P \subseteq \mathbb{R}^2$ and let
$n, \delta$ be real numbers with $n > 0$ and $0 < \delta < n$. Then the continuous Turán number
$\mathrm{opx}$ satisfies $\mathrm{opx}(n, P) \le \mathrm{opx}(n + \delta, P)$ and
$\mathrm{opx}(n + \delta, P) < \mathrm{opx}(n, P) + 3 n \delta$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Lemma 2.6
(`integers-2024-A1-lem-2-6`). -/
public theorem opx_add_lt (P : Set (ℝ × ℝ)) {n δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hδn : δ < n)
:
    opx n P ≤ opx (n + δ) P ∧ opx (n + δ) P < opx n P + 3 * n * δ := by
  have hle : n ≤ n + δ := le_add_of_nonneg_right hδ.le
  refine ⟨opx_mono_left P hle, ?_⟩
  let U : Set (ℝ × ℝ) := Ioo 0 n ×ˢ Ioo 0 n
  let B : Set (ℝ × ℝ) := Icc 0 (n + δ) ×ˢ Icc 0 (n + δ)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUn : U ⊆ Icc 0 n ×ˢ Icc 0 n := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hB : volume B ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hUB : U ⊆ B := hUn.trans (prod_mono (Icc_subset_Icc_right hle) (Icc_subset_Icc_right hle))
  have hshell : volume.real (B \ U) = (n + δ) ^ 2 - n ^ 2 := by
    rw [measureReal_sdiff hUB hU.measurableSet hB]
    simp only [B, U, Measure.volume_eq_prod, measureReal_prod_prod]
    simp only [Measure.real, Real.volume_Icc, Real.volume_Ioo, sub_zero, pow_two,
      ENNReal.toReal_ofReal hn.le, ENNReal.toReal_ofReal (add_pos hn hδ).le]
  have hbound : opx (n + δ) P ≤ opx n P + volume.real (B \ U) := by
    apply (opx_le_iff (add_nonneg (opx_nonneg n P) measureReal_nonneg)).2
    intro S hS hSB hfree
    have hinner : volume.real (S ∩ U) ≤ opx n P := by
      refine (opx_le_iff (opx_nonneg n P)).1 le_rfl (hS.inter hU)
        (inter_subset_right.trans hUn) ?_
      intro h
      apply hfree
      rw [pointSetContainsPattern_iff_monotoneOn] at h ⊢
      obtain ⟨f, g, hf, hg, hmem⟩ := h
      exact ⟨f, g, hf, hg, fun _ hp => (hmem hp).1⟩
    have houter : volume.real (S \ U) ≤ volume.real (B \ U) :=
      measureReal_mono (sdiff_subset_sdiff_left hSB) (measure_ne_top_of_subset sdiff_subset hB)
    exact (measureReal_inter_add_sdiff hU.measurableSet (measure_ne_top_of_subset hSB hB)).ge.trans
      (add_le_add hinner houter)
  rw [hshell] at hbound
  refine hbound.trans_lt (add_lt_add_right ?_ (opx n P))
  nlinarith only [mul_lt_mul_of_pos_right hδn hδ]

/-- **Continuity of the continuous Turán number.** For every $P \subseteq \mathbb{R}^2$, the
continuous Turán number $\mathrm{opx}(n, P)$ is a continuous function of $n$ on $(0, \infty)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Proposition 2.7
(`integers-2024-A1-prop-2-7`). -/
public theorem opx_continuousOn (P : Set (ℝ × ℝ)) :
    ContinuousOn (fun n => opx n P) (Set.Ioi 0) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hx₀ : 0 < x := hx
  let δ := min (x / 3) (ε / (3 * x))
  have hx₃ : 0 < 3 * x := by positivity
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hε hx₃)
  have hδ₁ : δ ≤ x / 3 := min_le_left _ _
  have hδ₂ : δ ≤ ε / (3 * x) := min_le_right _ _
  have hεδ : 3 * x * δ ≤ ε := by
    simpa only [mul_comm δ (3 * x)] using (le_div_iff₀ hx₃).mp hδ₂
  have hbase : 0 < x - δ := by linarith
  have hsmall : δ < x - δ := by linarith
  have hu := (opx_add_lt P hx₀ hδ (by linarith)).2
  have hl := (opx_add_lt P hbase hδ hsmall).2
  rw [sub_add_cancel] at hl
  refine ⟨δ, hδ, ?_⟩
  intro y _ hy
  rw [Real.dist_eq, abs_lt] at hy ⊢
  have hyu := opx_mono_left P (show y ≤ x + δ by linarith [hy.2])
  have hyl := opx_mono_left P (show x - δ ≤ y by linarith [hy.1])
  have hbound : 3 * (x - δ) * δ ≤ 3 * x * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ.le
  constructor <;> linarith only [hyu, hyl, hu, hl, hbound, hεδ]

end MetaMathlibExt
