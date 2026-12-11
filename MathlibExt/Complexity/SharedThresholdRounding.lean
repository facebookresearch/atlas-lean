/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Set MeasureTheory Finset
open scoped symmDiff

private lemma massGap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    |μ.real A-μ.real B| ≤ μ.real (A ∆ B) := by
  have a := measureReal_sdiff_add_inter (μ := μ) (s := A) mb
  have b := measureReal_sdiff_add_inter (μ := μ) (s := B) ma
  rw [inter_comm B A] at b
  have h : Disjoint (A\B) (B\A) := Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  rw [Set.symmDiff_def,measureReal_union h (mb.diff ma)]; apply abs_le.mpr
  constructor <;> linarith only [a,b,measureReal_nonneg (μ := μ) (s := A\B),
    measureReal_nonneg (μ := μ) (s := B\A)]

/-- **One uniform threshold minimizes all pairwise rounding disagreements simultaneously.**
Clip each real score to $[-1,1]$, then declare its bit true below the corresponding
rank $(1+s)/2$ in the unit interval. With one threshold shared by all scores, the
expected weighted number of mismatches is half the weighted sum of absolute clipped
score differences. It is minimal over joint laws with those output marginals. A target
sign already in $\{-1,1\}$ therefore costs at most half its original absolute error.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.34, p. 89, which asks for an expected sign-classification
error bound after a uniform random threshold. The exact disagreement identity for two arbitrary
clipped scores, optimality against other couplings of their Bernoulli outputs, and the resulting
simultaneous finite average are proved here. -/
theorem shared_threshold_rounding {I : Type*} [Fintype I] (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let clip := fun x : ℝ => max (-1) (min 1 x)
    let rank := fun x : ℝ => (1+clip x)/2
    let E := fun x => Set.Ioc 0 (rank x)
    let cost := (∑ i,w i*|clip (a i)-clip (b i)|)/2
    (∫ t in Set.Ioc (0:ℝ) 1, ∑ i,w i*(E (a i) ∆ E (b i)).indicator (fun _ => (1:ℝ)) t) = cost ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A B : I → Set Ω), (∀ i,MeasurableSet (A i)) → (∀ i,MeasurableSet (B i)) →
        (∀ i,μ.real (A i)=rank (a i)) → (∀ i,μ.real (B i)=rank (b i)) →
        cost ≤ ∑ i,w i*μ.real (A i ∆ B i)) ∧
      ((∀ i,a i=1 ∨ a i= -1) → cost ≤ (∑ i,w i*|a i-b i|)/2) := by
  classical
  intro clip rank E cost
  have bounds x : rank x∈Set.Icc (0:ℝ) 1 := by
    have l : -1 ≤ clip x := le_max_left ..
    have u : clip x ≤ 1 := max_le (by norm_num) (min_le_left ..)
    dsimp only [rank]; constructor <;> linarith
  have meas i : MeasurableSet (E (a i) ∆ E (b i)) := measurableSet_Ioc.symmDiff measurableSet_Ioc
  have subset x y : E x ∆ E y ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht; rcases ht with ⟨h,_⟩|⟨h,_⟩ <;> exact ⟨h.1,h.2.trans (bounds _).2⟩
  have length x y : volume.real (E x ∆ E y)=|rank x-rank y| := by
    wlog h : rank x ≤ rank y generalizing x y
    · rw [symmDiff_comm,abs_sub_comm]; exact this y x (le_of_not_ge h)
    have eq : E x ∆ E y=Set.Ioc (rank x) (rank y) := by
      ext t; simp only [E,Set.mem_symmDiff,Set.mem_Ioc]; have := (bounds x).1; grind
    rw [eq,Real.volume_real_Ioc_of_le h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have diff x y : |rank x-rank y|=|clip x-clip y|/2 := by
    rw [show rank x-rank y=(clip x-clip y)/2 by dsimp [rank]; ring,abs_div]; norm_num
  have prob i : (volume.restrict (Set.Ioc (0:ℝ) 1)).real (E (a i) ∆ E (b i))=
      |clip (a i)-clip (b i)|/2 := by
    rw [measureReal_restrict_apply (meas i),Set.inter_eq_left.mpr (subset _ _),length,diff]
  constructor
  · rw [integral_finsetSum]
    · dsimp only [cost]; rw [sum_div]; apply sum_congr rfl; intro i _
      rw [integral_const_mul,integral_indicator_const 1 (meas i),prob,smul_eq_mul,mul_one]; ring
    · intro i _; apply Integrable.const_mul; apply Integrable.indicator _ (meas i)
      exact integrable_const _
  refine ⟨?_,?_⟩
  · intro Ω _ μ _ A B ma mb pa pb; dsimp only [cost]; rw [sum_div]; apply sum_le_sum; intro i _
    rw [mul_div_assoc,← diff,← pa,← pb]
    exact mul_le_mul_of_nonneg_left (massGap μ (ma i) (mb i)) (hw i)
  · intro sign; dsimp only [cost]; apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (hw i)
    rcases sign i with h|h <;> rw [h] <;> dsimp only [clip] <;> simp only [min_def,max_def]
    all_goals split_ifs <;> rw [abs_le] <;> constructor <;>
      grind [le_abs_self (1-b i),neg_le_abs (1-b i),le_abs_self (-1-b i),neg_le_abs (-1-b i)]

end MathlibExt.Complexity
