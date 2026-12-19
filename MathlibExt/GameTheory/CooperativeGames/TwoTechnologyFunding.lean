/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Stabilizing coalitions with two setup-cost technologies -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoTechnologyFunding
open Finset

/-- **Awards covering every coalition's exit options.** Member $i$ contributes output $a_i$
to the first technology and $b_i$ to the second. A coalition may use either technology,
paying its fixed setup charge $F$ or $G$ once, or take zero. An award table covers all
exit options when its entries are nonnegative and each coalition receives at least what it
could produce net of its chosen charge. Awards may be funded from outside the coalition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, gives the core coalition constraints.
The two-technology funding test is defined here. -/
def Covers {I : Type*} (a b x : I → ℝ) (F G : ℝ) := (∀ i, 0 ≤ x i) ∧ ∀ S : Finset I,
  (∑ i ∈ S, a i) - F ≤ ∑ i ∈ S, x i ∧ (∑ i ∈ S, b i) - G ≤ ∑ i ∈ S, x i

private theorem cut {I : Type*} [Fintype I] (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (v : ℝ)
    (vn : 0 ≤ v) (cap : v ≤ ∑ i, w i) : ∃ r : I → ℝ, (∀ i, r i ∈ Set.Icc 0 (w i)) ∧
      (∑ i, r i)=v := by
  let t := ∑ i, w i
  have nt : 0 ≤ t := sum_nonneg fun i _ => nn i
  rcases nt.eq_or_lt with z|p
  · have e : v=0 := by change v ≤ t at cap; linarith
    exact ⟨fun _ => 0, fun i => ⟨le_rfl, nn i⟩, by simp [e]⟩
  · change v ≤ t at cap; let k := v / t
    have h : k ∈ Set.Icc 0 1 := ⟨div_nonneg vn nt, (div_le_one p).2 cap⟩
    refine ⟨fun i => w i * k,
      fun i => ⟨mul_nonneg (nn i) h.1, mul_le_of_le_one_right (nn i) h.2⟩, ?_⟩
    rw [← sum_mul]; change t * (v / t)=v; field_simp

/-- **Least budget covering both technologies on all coalitions.** With nonnegative
outputs and setup costs, write $A=\sum_i a_i$, $B=\sum_i b_i$ and $M=\sum_i\max(a_i,b_i)$.
The least total funding needed is $\max(0,A-F,B-G,M-F-G)$. Thus each technology's grand
coalition value alone can understate the requirement: different groups can choose different
technologies. A nonnegative award table attains the stated bound, including when the two
technologies coincide, a charge is zero, or there are no members.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, tests coalition improvement against
an allocation. The attaining two-technology budget is proved here. -/
theorem least {I : Type*} [Fintype I] (a b : I → ℝ) (F G : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hf : 0 ≤ F) (hg : 0 ≤ G) :
    let A := ∑ i, a i; let B := ∑ i, b i; let M := ∑ i, max (a i) (b i)
    IsLeast {y : ℝ | ∃ x, Covers a b x F G ∧ (∑ i, x i)=y}
      (max (max 0 (A - F)) (max (B - G) (M - F - G))) := by
  classical
  intro A B M
  let c := fun i => min (a i) (b i); let u := fun i => a i - c i; let v := fun i => b i - c i
  let U := ∑ i, u i; let V := ∑ i, v i; let C := ∑ i, c i
  have cu i : 0 ≤ u i := sub_nonneg.mpr (min_le_left ..)
  have cv i : 0 ≤ v i := sub_nonneg.mpr (min_le_right ..)
  have cc i : 0 ≤ c i := le_min (ha i) (hb i)
  have un : 0 ≤ U := sum_nonneg fun i _ => cu i
  have vn : 0 ≤ V := sum_nonneg fun i _ => cv i
  have cn : 0 ≤ C := sum_nonneg fun i _ => cc i
  have ea : A=U + C := by dsimp [A, U, u, C]; rw [sum_sub_distrib]; ring
  have eb : B=V + C := by dsimp [B, V, v, C]; rw [sum_sub_distrib]; ring
  have em : M=U + V + C := by
    dsimp [M, U, V, C]; simp_rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    dsimp [u, v, c]
    rcases le_total (a i) (b i) with le|le <;> simp [min_eq_left le, min_eq_right le,
      max_eq_left le, max_eq_right le]
  constructor
  · let s := min U F; let t := min V G; let e := min C (min (F - s) (G - t))
    obtain ⟨rs, hs, es⟩ := cut u cu s (le_min un hf) (min_le_left ..)
    obtain ⟨rt, ht, et⟩ := cut v cv t (le_min vn hg) (min_le_left ..)
    have en : 0 ≤ e := le_min cn (le_min (sub_nonneg.mpr (min_le_right ..))
      (sub_nonneg.mpr (min_le_right ..)))
    obtain ⟨re, he, ee⟩ := cut c cc e en (min_le_left ..)
    let x := fun i => u i - rs i + (v i - rt i) + (c i - re i)
    have cover (S : Finset I) (cost : ℝ) (w r : I → ℝ) (rn : ∀ i, 0 ≤ r i)
        (dom : ∀ i, w i - x i ≤ r i + re i) (bud : (∑ i, r i) + e ≤ cost) :
        (∑ i ∈ S, w i) - cost ≤ ∑ i ∈ S, x i := by
      have z := sum_le_sum (s := S) (fun i _ => dom i)
      have up := sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => add_nonneg (rn i) (he i).1)
      simp only [sum_sub_distrib, sum_add_distrib, ee] at z up; linarith
    refine ⟨x,⟨fun i => by dsimp [x]; linarith [(hs i).2, (ht i).2, (he i).2], ?_⟩, ?_⟩
    · intro S; constructor
      · apply cover S F a rs (fun i => (hs i).1)
        · intro i; dsimp [x, u]; linarith [(ht i).2]
        · rw [es]; have := (min_le_right C _).trans (min_le_left (F - s) (G - t)); linarith
      · apply cover S G b rt (fun i => (ht i).1)
        · intro i; dsimp [x, v]; linarith [(hs i).2]
        · rw [et]; have := (min_le_right C _).trans (min_le_right (F - s) (G - t)); linarith
    · dsimp only [x]; simp_rw [sum_add_distrib, sum_sub_distrib, es, et, ee]
      change U - s + (V - t) + (C - e)=_; rw [ea, eb, em]; dsimp [e, s, t]
      simp only [min_def, max_def]; split_ifs <;> linarith
  · rintro _ ⟨x,⟨xn, cov⟩, rfl⟩
    let S := univ.filter fun i => b i ≤ a i; let T := univ.filter fun i => ¬b i ≤ a i
    have partition (f : I → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ T, f i)=∑ i, f i := by
      dsimp [S, T]; rw [sum_filter, sum_filter,← sum_add_distrib]; apply sum_congr rfl
      intro i _; split_ifs <;> simp_all
    have mix : (∑ i ∈ S, a i) + (∑ i ∈ T, b i)=M := by
      dsimp [S, T, M]; rw [sum_filter, sum_filter,← sum_add_distrib]; apply sum_congr rfl
      intro i _; by_cases h : b i ≤ a i <;> simp [h, max_def]; grind
    apply max_le (max_le (sum_nonneg fun i _ => xn i) (cov univ).1)
    apply max_le (cov univ).2; linarith [(cov S).1, (cov T).2, partition x, mix]

end MathlibExt.GameTheory.TwoTechnologyFunding
