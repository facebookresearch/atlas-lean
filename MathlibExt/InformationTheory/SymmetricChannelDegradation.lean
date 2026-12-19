/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.MarkovMixing
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **Symmetric binary experiments lie between a bit-flip and an erasure channel.**
Let $p,q$ be the two output laws (nonnegative, summing to one) on a finite alphabet, and suppose
a permutation $e$ of the alphabet satisfies $p(e(y))=q(y)$ and $q(e(y))=p(y)$ for every $y$.
Let $s=\sum_y|p_y-q_y|/2$ be their total variation distance (`MarkovMixing.tvDist p q`). Then
$0\le s\le1$. There is an output-only randomized decision $t$ with values in $[0,1]$ such that
$\sum_y p_y t_y=\sum_y q_y(1-t_y)=(1-s)/2$, which turns the experiment into a binary symmetric
channel with crossover $(1-s)/2$. There are output laws $c,u,v$ with $p=(1-s)c+su$ and
$q=(1-s)c+sv$, so an erasure channel retaining its input with probability $s$ simulates the
experiment: after an erasure use $c$, and after a revealed bit use $u$ or $v$. These row-wise
identities need no input prior, and they include equal rows and rows with disjoint supports.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.21(a), p. 669. The exercise asks for the BSC and BEC
comparisons for a symmetric binary-input channel with a fair input in terms of TV information.
For a fair input that TV information is $s/2$, so the exercise's $\delta$ is $(1-s)/2$ and the
erasure probability is $2\delta=1-s$. The finite row-distance parametrization, explicit
stochastic postprocessings and endpoint cases are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_channel_degradation {Y : Type*} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (pn : ∑ y, p y = 1) (qn : ∑ y, q y = 1)
    (e : Y ≃ Y) (ep : ∀ y, p (e y) = q y) (eq : ∀ y, q (e y) = p y) :
    let s := MathlibExt.Probability.MarkovMixing.tvDist p q
    let law := fun u : Y → ℝ => (∀ y, 0 ≤ u y) ∧ (∑ y, u y) = 1
    s ∈ Set.Icc 0 1 ∧ (∃ t : Y → ℝ, (∀ y, t y ∈ Set.Icc 0 1) ∧
      (∑ y, p y * t y) = (1 - s) / 2 ∧ (∑ y, q y * (1 - t y)) = (1 - s) / 2) ∧
      ∃ c u v, law c ∧ law u ∧ law v ∧ ∀ y,
        p y = (1 - s) * c y + s * u y ∧ q y = (1 - s) * c y + s * v y := by
  classical
  intro s law
  have hs : s = (∑ y, |p y - q y|) / 2 :=
    MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two p q
  let m := fun y => min (p y) (q y)
  let t := fun y => if p y < q y then (1:ℝ) else if q y < p y then 0 else 1/2
  have mm y : 2*m y=p y+q y-|p y-q y| := by
    rcases le_total (p y) (q y) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; dsimp [m]; rw [min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; dsimp [m]; rw [min_eq_right h]; ring
  have ms : ∑ y, m y=1-s := by
    have h := sum_congr (rfl : univ = (univ : Finset Y)) fun y _ => mm y
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,pn,qn] at h; rw [hs]; linarith
  have m0 y : 0≤m y := le_min (hp _) (hq _)
  have s0 : 0≤s := hs ▸ div_nonneg (sum_nonneg fun y _ => abs_nonneg _) (by norm_num)
  have s1 : s≤1 := by linarith [sum_nonneg (s := univ) fun y _ => m0 y]
  have te y : t (e y)=1-t y := by
    dsimp only [t]; rw [ep,eq]; rcases lt_trichotomy (p y) (q y) with h|h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h]; norm_num
    · simp [h,not_lt.mpr h.le]
  have same : (∑ y, q y*(1-t y))=∑ y, p y*t y := by
    simpa only [ep,te] using e.sum_comp (fun y => p y*t y)
  have am y : p y*t y+q y*(1-t y)=m y := by
    dsimp only [m,t]; rcases lt_trichotomy (p y) (q y) with h|h|h
    · simp [h,h.le]
    · simp [h]; ring
    · simp [h,not_lt.mpr h.le,min_eq_right h.le]
  have er : (∑ y, p y*t y)=(1-s)/2 := by
    have h := sum_congr (rfl : univ = (univ : Finset Y)) fun y _ => am y
    rw [sum_add_distrib,same,ms] at h
    linarith
  let norm := fun (f : Y → ℝ) (a : ℝ) y => if a=0 then p y else f y/a
  have normal f a (nn : ∀ y, 0≤f y) (total : ∑ y, f y=a) :
      law (norm f a) ∧ ∀ y, a*norm f a y=f y := by
    by_cases h : a=0
    · refine ⟨by simpa [norm,h,law] using And.intro hp pn,fun y => ?_⟩
      have le := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ y)
      simp [norm,h]
      linarith [nn y]
    · have aa : 0≤a := total ▸ sum_nonneg fun y _ => nn y
      refine ⟨⟨fun y => by simp [norm,h,div_nonneg (nn y) aa],?_⟩,?_⟩
      · simp only [norm,h,↓reduceIte,← sum_div,total,div_self h]
      · intro y; dsimp [norm]; simp only [h,↓reduceIte]; field_simp
  obtain ⟨cm,ce⟩ := normal m _ m0 ms
  obtain ⟨um,ue⟩ := normal (fun y => p y-m y) s (fun y => sub_nonneg.mpr (min_le_left _ _))
    (by rw [sum_sub_distrib,pn,ms]; ring)
  obtain ⟨vm,ve⟩ := normal (fun y => q y-m y) s (fun y => sub_nonneg.mpr (min_le_right _ _))
    (by rw [sum_sub_distrib,qn,ms]; ring)
  refine ⟨⟨s0,s1⟩,⟨t,?_,er,same.trans er⟩,_,_,_,cm,um,vm,fun y => ?_⟩
  · intro y; change 0 ≤ t y ∧ t y ≤ 1; dsimp only [t]
    by_cases h : p y < q y
    · simp [h]
    · by_cases g : q y < p y <;> simp [h,g]; norm_num
  · rw [ce,ue,ve]; constructor <;> ring

end InformationTheory
