/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging inequalities for a bounded observable -/

public section

namespace ProbabilityTheory.BoundedAveraging

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_unit {X : Ω → ℝ} (hm : Measurable X)
    (h : ∀ᵐ x ∂μ, X x ∈ Set.Icc (0 : ℝ) 1) : Integrable X μ := by
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [h] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

/-- **A bounded mean limits the fraction below a threshold.** Let $X$ be a measurable real
observable on a probability space with $0\le X\le1$ almost surely and mean $m$. For any real
$t<1$, the probability of $X\le t$ is at most $(1-m)/(1-t)$. Values equal to the threshold
belong to the lower event.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma A.13, p. 452,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book uses a relative cutoff $cm$
with $c<1$; the arbitrary absolute threshold and almost-sure formulation are proved here. -/
theorem mass_le_threshold {X : Ω → ℝ} (hm : Measurable X) (h : ∀ᵐ x ∂μ, X x ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t < 1) :
    μ.real {x | X x ≤ t} ≤ (1 - ∫ x, X x ∂μ) / (1-t) := by
  have hX := integrable_unit hm h
  let E := {x | X x ≤ t}
  have hE : MeasurableSet E := measurableSet_le hm measurable_const
  have hcmp : E.indicator (fun _ => 1-t) ≤ᵐ[μ] (fun x => 1-X x) := by
    filter_upwards [h] with x hx
    by_cases hxE : x ∈ E
    · simpa [Set.indicator_of_mem hxE] using sub_le_sub_left hxE 1
    · simp [Set.indicator_of_notMem hxE, hx.2]
  have hi := integral_mono_ae ((integrable_const (1-t)).indicator hE)
    ((integrable_const (1 : ℝ)).sub hX) hcmp
  rw [integral_indicator_const _ hE, smul_eq_mul] at hi
  change _ ≤ ∫ x, 1-X x ∂μ at hi
  rw [integral_sub (integrable_const _) hX] at hi
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  simpa [integral_const, probReal_univ] using hi

/-- **Relative lower tail of a unit-bounded random variable.** Let a measurable observable
$X$ take values in $[0,1]$ almost surely on a probability space. If its mean is $m$ and
$c<1$ is real, then $\Pr[X\le cm]\le(1-m)/(1-cm)$. This includes $m=0$ and permits negative
$c$; the denominator is strictly positive.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma A.13, p. 452,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for $X$ bounded in $[0,1]$, mean $m$
and $c<1$. The measure-theoretic almost-sure bounds are used here. -/
theorem mass_le_mul_mean {X : Ω → ℝ} (hm : Measurable X) (h : ∀ᵐ x ∂μ, X x ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : c < 1) :
    let m := ∫ x, X x ∂μ
    μ.real {x | X x ≤ c*m} ≤ (1-m)/(1-c*m) := by
  intro m
  have h0 : 0 ≤ m := integral_nonneg_of_ae (h.mono fun _ hx => hx.1)
  have h1 : m ≤ 1 := by
    calc m ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_ae (integrable_unit hm h) (integrable_const _)
            (h.mono fun _ hx => hx.2)
         _ = 1 := by simp
  apply mass_le_threshold hm h
  by_cases hc0 : c < 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hc0.le h0]
  · calc c*m ≤ c*1 := mul_le_mul_of_nonneg_left h1 (le_of_not_gt hc0)
         _ < 1 := by simpa using hc

/-- **At least half the mean fraction reaches half the mean.** For a nonempty finite list of
real values in $[0,1]$ indexed by $n$ positions, write $m$ for their arithmetic mean. At least
a fraction $m/2$ of the positions have value at least $m/2$, with positions of value exactly
$m/2$ included. Repeated values are counted separately.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma A.12, p. 452,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the uniform finite average with
both fractions equal to $m/2$. The indexed counting form is proved here. -/
theorem fraction_ge_half_mean {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (h : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) :
    let m := (∑ i, v i) / n
    m/2 ≤ ((univ.filter fun i => m/2 ≤ v i).card : ℝ) / n := by
  intro m
  have den : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : m * n = ∑ i, v i := by dsimp only [m]; exact div_mul_cancel₀ _ den.ne'
  have hm0 : 0 ≤ m := div_nonneg (sum_nonneg fun i _ => (h i).1) den.le
  have each (i : Fin n) : v i ≤ m/2 + (if m/2 ≤ v i then (1 : ℝ) else 0) := by
    split_ifs with hi
    · linarith [(h i).2]
    · linarith
  have total := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => each i
  rw [sum_add_distrib] at total
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_boole] at total
  apply (le_div_iff₀ den).mpr
  linarith

/-- **Two-point observables attain the bounded-mean tail bound.** On a probability space let
$X$ be measurable, and suppose its only values almost surely are $t$ and $1$, with $0\le t<1$.
Writing $m$ for its mean, the probability of $X\le t$ is exactly $(1-m)/(1-t)$, including
when either one of the two values has probability zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma A.13, p. 452,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the relative-threshold inequality.
The equality for two-point support at an absolute threshold is proved here. -/
theorem mass_eq_of_two_values {X : Ω → ℝ} (hm : Measurable X) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (h : ∀ᵐ x ∂μ, X x = t ∨ X x = 1) :
    μ.real {x | X x ≤ t} = (1 - ∫ x, X x ∂μ) / (1-t) := by
  let E := {x | X x ≤ t}
  have hE : MeasurableSet E := measurableSet_le hm measurable_const
  have hX := integrable_unit hm (μ := μ) (h.mono fun x hx => by
    rcases hx with hx | hx <;> simp [hx, ht, ht1.le])
  have eq : E.indicator (fun _ => 1-t) =ᵐ[μ] (fun x => 1-X x) := by
    filter_upwards [h] with x hx
    rcases hx with hx | hx <;> simp [E, Set.indicator, hx, ht1.not_ge]
  have hi := integral_congr_ae eq
  rw [integral_indicator_const _ hE, smul_eq_mul] at hi
  change _ = ∫ x, 1 - X x ∂μ at hi
  rw [integral_sub (integrable_const _) hX] at hi
  apply (eq_div_iff (sub_ne_zero.mpr ht1.ne')).mpr
  simpa [integral_const, probReal_univ] using hi

end ProbabilityTheory.BoundedAveraging
