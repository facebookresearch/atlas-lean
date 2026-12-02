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
  Lemma 2.6, p. 6; the lower bound uses Lemma 2.4, p. 5.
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
    apply Real.sSup_le _ (add_nonneg (opx_nonneg n P) measureReal_nonneg)
    rintro _ ⟨S, ⟨hS, hSB, hfree⟩, rfl⟩
    have hinner : volume.real (S ∩ U) ≤ opx n P := by
      refine le_csSup ?_ ⟨S ∩ U, ⟨hS.inter hU, inter_subset_right.trans hUn, ?_⟩, rfl⟩
      · refine ⟨volume.real (Icc 0 n ×ˢ Icc 0 n), ?_⟩
        rintro _ ⟨T, ⟨_, hTn, _⟩, rfl⟩
        exact measureReal_mono hTn (isCompact_Icc.prod isCompact_Icc).measure_ne_top
      · rintro ⟨f, g, hf, hg, hmem⟩
        exact hfree ⟨f, g, hf, hg, fun p hp => (hmem p hp).1⟩
    have houter : volume.real (S \ U) ≤ volume.real (B \ U) :=
      measureReal_mono (sdiff_subset_sdiff_left hSB) (measure_ne_top_of_subset sdiff_subset hB)
    exact (measureReal_inter_add_sdiff hU.measurableSet (measure_ne_top_of_subset hSB hB)).ge.trans
      (add_le_add hinner houter)
  rw [hshell] at hbound
  refine hbound.trans_lt (add_lt_add_right ?_ (opx n P))
  nlinarith only [mul_lt_mul_of_pos_right hδn hδ]

end MetaMathlibExt
