/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Testing Lebesgue measurability by splitting finite windows

A measurable envelope of the complement leaves a measurable inner approximation. Equality in
the subadditivity bound makes its loss null, because the window has finite measure. Applying
this one-window criterion along a countable cover gives a test for arbitrary sets.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Outer-measure splitting in a finite window.** Let $D$ be measurable for a measure $\mu$,
with $\mu(D)<\infty$, and let $A\subseteq D$. Then $A$ is measurable for the completion
of $\mu$ if and only if $\mu^*(A)+\mu^*(D\setminus A)=\mu(D)$, where $\mu^*$ denotes the
outer measure associated to $\mu$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2D, Exercise 12,
p. 61 (version read: the open-access PDF dated 12 June 2026),
https://measure.axler.net/; the exercise concerns a bounded open interval on the
Lebesgue line. The finite measurable window for any measure is derived here. -/
theorem nullMeasurableSet_iff_measure_add_sdiff {D A : Set X} (hD : MeasurableSet D)
    (hf : μ D ≠ ∞) (hAD : A ⊆ D) :
    NullMeasurableSet A μ ↔ μ A + μ (D \ A) = μ D := by
  constructor
  · intro h
    simpa [inter_eq_right.mpr hAD] using measure_inter_add_sdiff₀ D h
  · intro he
    let E := toMeasurable μ (D \ A)
    have hm : MeasurableSet E := measurableSet_toMeasurable _ _
    have hsub : D \ A ⊆ E := subset_toMeasurable _ _
    have hinner : D \ E ⊆ A := by
      rintro x ⟨hx, hxe⟩
      exact by_contra fun hn ↦ hxe (hsub ⟨hx, hn⟩)
    have hμ : μ (D ∩ E) = μ (D \ A) := le_antisymm
      ((measure_mono inter_subset_right).trans_eq (measure_toMeasurable (μ := μ) _))
      (measure_mono (fun _ hx ↦ ⟨hx.1, hsub hx⟩))
    have hf' : μ (D \ A) ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono sdiff_subset)
    have hsplit := measure_sdiff_add_inter (μ := μ) D hm
    rw [hμ, ← he] at hsplit
    have hEq := (ENNReal.add_left_inj hf').mp hsplit
    have hm' := (hD.diff hm).nullMeasurableSet (μ := μ)
    exact hm'.congr (ae_eq_of_subset_of_measure_ge hinner hEq.ge hm'
      (ne_top_of_le_ne_top hf (measure_mono hAD)))

/-- **Testing measurability on a countable cover.**
Let $\mu$ be a measure on a measurable space $X$, and let measurable sets $D_n$, $n\ge0$, cover $X$,
with each $\mu(D_n)<\infty$. A set $A\subseteq X$ is measurable for the completion of $\mu$ exactly
when, for every $n$, its two parts in $D_n$ have outer measures adding to $\mu(D_n)$:
$\mu^*(D_n\cap A)+\mu^*(D_n\setminus A)=\mu(D_n)$, where $\mu^*$ denotes the outer measure
associated to $\mu$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2D, Exercise 13,
p. 61 (version read: the open-access PDF dated 12 June 2026),
https://measure.axler.net/; the exercise uses expanding intervals for real Lebesgue
measure. The criterion for a countable cover by finite-measure sets is derived here. -/
theorem nullMeasurableSet_iff_forall_measure_inter_add_sdiff {D : ℕ → Set X}
    (hm : ∀ n, MeasurableSet (D n)) (hf : ∀ n, μ (D n) ≠ ∞) (hc : ⋃ n, D n = univ) (A : Set X) :
    NullMeasurableSet A μ ↔ ∀ n, μ (D n ∩ A) + μ (D n \ A) = μ (D n) := by
  constructor
  · exact fun h n ↦ measure_inter_add_sdiff₀ _ h
  · intro h
    have hn (n : ℕ) : NullMeasurableSet (D n ∩ A) μ := by
      apply (nullMeasurableSet_iff_measure_add_sdiff (hm n) (hf n) inter_subset_left).mpr
      have he : D n \ (D n ∩ A) = D n \ A := by grind
      simpa only [he] using h n
    simpa only [← iUnion_inter, hc, univ_inter] using NullMeasurableSet.iUnion hn

end MeasureTheory

namespace Real

/-- **Lebesgue measurability within an interval.** For real $b,c$ and $A\subseteq(b,c)$,
$A$ belongs to the Lebesgue σ-algebra precisely when the sum of the outer measures of
$A$ and $(b,c)\setminus A$ equals $\max(c-b,0)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2D, Exercise 12,
p. 61 (version read: the open-access PDF dated 12 June 2026),
https://measure.axler.net/; the empty-interval cases are included here. -/
theorem nullMeasurableSet_iff_volume_add_Ioo_sdiff {b c : ℝ} {A : Set ℝ} (hA : A ⊆ Ioo b c) :
    NullMeasurableSet A volume ↔ volume A + volume (Ioo b c \ A) = ENNReal.ofReal (c - b) := by
  rw [nullMeasurableSet_iff_measure_add_sdiff measurableSet_Ioo
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hA, volume_Ioo]

/-- **Testing Lebesgue measurability on symmetric integer windows.** For $A\subseteq\mathbb R$,
membership in the Lebesgue σ-algebra is equivalent to this sequence of equalities: for each
positive integer $n$, the outer measures of $(-n,n)\cap A$ and $(-n,n)\setminus A$ sum to $2n$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2D, Exercise 13,
p. 61 (version read: the open-access PDF dated 12 June 2026),
https://measure.axler.net/. -/
theorem nullMeasurableSet_iff_volume_split_Ioo_nat (A : Set ℝ) : NullMeasurableSet A volume ↔
    ∀ n : ℕ, 0 < n → volume (Ioo (-(n : ℝ)) n ∩ A) + volume (Ioo (-(n : ℝ)) n \ A) = 2 * n := by
  let D (n : ℕ) := Ioo (-(n : ℝ)) n
  have hμ (n : ℕ) : volume (D n) = 2 * n := by
    change volume (Ioo (-(n : ℝ)) n) = 2 * n
    rw [volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul (by norm_num)]
    simp
  have hcov : ⋃ n, D n = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (|x|)
    exact mem_iUnion.mpr ⟨n, abs_lt.mp hn⟩
  rw [nullMeasurableSet_iff_forall_measure_inter_add_sdiff (D := D) (fun _ ↦ measurableSet_Ioo)
    (fun n ↦ by rw [hμ]; finiteness) hcov]
  simp_rw [hμ]
  constructor
  · exact fun h n _ ↦ h n
  · intro h n
    cases n with
    | zero => simp [D]
    | succ n => exact h _ (Nat.zero_lt_succ _)

end Real
