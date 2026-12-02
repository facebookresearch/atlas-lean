/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
import Mathlib.Data.Fintype.Fin

/-!
# From add/remove to replace-one differential privacy

For a finite record type with decidable equality, a histogram mechanism with values in measures on
a measurable output space transfers its add/remove guarantee `(ε, δ)` to a replace-one guarantee
`(2ε, (1 + exp ε) * δ)` on databases of any fixed number of rows, for real `ε ≥ 0` and extended
nonnegative `δ`. Here add/remove adjacency is integer `ℓ₁` distance at most one between histograms,
whereas replace-one adjacency allows at most one differing row. Deleting that row from both
databases gives a common intermediate histogram. Equal databases, including empty ones, are also
neighbours.

## References

* Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*,
  Chapter 3 of *Differential Privacy in Artificial Intelligence: From Theory to Practice*, edited by
  Ferdinando Fioretto and Pascal Van Hentenryck, Now Publishers, 2025, pp. 77–155,
  §3.6.2, pp. 122–123: <https://doi.org/10.1561/9781638284772.ch3>.
* Cynthia Dwork and Aaron Roth, *The Algorithmic Foundations of Differential Privacy*,
  Foundations and Trends in Theoretical Computer Science 9(3–4), 2014, pp. 211–407,
  Definitions 2.3–2.4 for histogram adjacency and the privacy inequality.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

private theorem histogramAdj_add_count {U : Type*} [Fintype U] [DecidableEq U]
    (x : U → ℕ) (u : U) :
    histogramAdj (fun v ↦ x v + if u = v then 1 else 0) x ∧
      histogramAdj x (fun v ↦ x v + if u = v then 1 else 0) := by
  have hdist : ∑ v : U, |((x v + if u = v then 1 else 0 : ℕ) : ℤ) - x v| = 1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  refine ⟨hdist.le, ?_⟩
  simpa only [histogramAdj, abs_sub_comm] using hdist.le

/-- **Add/remove differential privacy implies replace-one differential privacy.** Let `U` be a
finite record type with decidable equality, `n` any natural number, `ε : ℝ` nonnegative, and
`δ : ℝ≥0∞`. For a database `S : Fin n → U`, its histogram `h(S)` counts the occurrences of each
record in `List.ofFn S`. If a histogram mechanism `M` is `(ε, δ)`-differentially private for
histograms at integer `ℓ₁` distance at most one, then `S ↦ M (h(S))` is
`(2ε, (1 + exp ε) * δ)`-differentially private for row databases differing in at most one row.
Equal databases count as neighbours, also when `n = 0`. The inequality is for every measurable
event. There is no upper bound on `δ`; at `ε = 0` the new budget is `(0, 2 * δ)`. The mechanism may
return arbitrary measures on the measurable output space, not just probability measures as in
Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*
(2025), §3.6.2, pp. 122–123. -/
theorem DifferentiallyPrivate.add_remove_to_replace_one {U Ω : Type*} [Fintype U] [DecidableEq U]
    [MeasurableSpace Ω] {n : ℕ} {M : (U → ℕ) → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate histogramAdj M ε δ) (hε : 0 ≤ ε) :
    DifferentiallyPrivate hammingAdj (fun S : Fin n → U ↦ M (fun u ↦ (List.ofFn S).count u))
      (2 * ε) ((1 + ENNReal.ofReal (Real.exp ε)) * δ) := by
  intro S T hST A hA
  let hist (R : Fin n → U) : U → ℕ := fun u ↦ (List.ofFn R).count u
  rcases hST with rfl | ⟨i, hi⟩
  · have hfactor : 1 ≤ ENNReal.ofReal (Real.exp (2 * ε)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (mul_nonneg zero_le_two hε))
    calc
      M (hist S) A = 1 * M (hist S) A := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp (2 * ε)) * M (hist S) A := mul_le_mul' hfactor le_rfl
      _ ≤ _ := le_self_add
  -- Count only the remaining rows, so the intermediate histogram needs no subtraction.
  let z₁ (u : U) : ℕ := ∑ j ∈ Finset.univ.erase i, if S j = u then 1 else 0
  have hist_eq (R : Fin n → U) (hR : ∀ j, j ≠ i → S j = R j) :
      hist R = fun u ↦ z₁ u + (if R i = u then 1 else 0) := by
    funext u
    change (List.ofFn R).count u = _
    rw [List.count_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter]
    calc
      (∑ j : Fin n, if R j = u then 1 else 0) =
          (∑ j ∈ Finset.univ.erase i, if R j = u then 1 else 0) +
            (if R i = u then 1 else 0) := (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by rw [← hR j (Finset.ne_of_mem_erase hj)]
  let z : ℕ → U → ℕ
    | 0 => hist S
    | 1 => z₁
    | _ + 2 => hist T
  have hz : ∀ j < 2, histogramAdj (z j) (z (j + 1)) := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · change histogramAdj (hist S) z₁
      rw [hist_eq S fun _ _ ↦ rfl]
      exact (histogramAdj_add_count z₁ (S i)).1
    · change histogramAdj z₁ (hist T)
      rw [hist_eq T hi]
      exact (histogramAdj_add_count z₁ (T i)).2
  simpa [z, hist, Finset.sum_range_succ] using h.group_sum (k := 2) hz hA

end Cslib.Crypto.Privacy
