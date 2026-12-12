/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import MathlibExt.InformationTheory.FDivergence

open Set Finset
open scoped BigOperators
open MathlibExt.InformationTheory.FDivergence (fDiv)

namespace InformationTheory

noncomputable section

private def marginalProduct {m n : ℕ} (P : Fin m × Fin n → ℝ)
    (z : Fin m × Fin n) : ℝ :=
  (∑ j, P (z.1,j)) * ∑ i, P (i,z.2)

private lemma product_law {m n : ℕ} (P : Fin m × Fin n → ℝ)
    (hp : ∀ z, 0 < P z) (hs : ∑ z, P z = 1) :
    (∀ z, 0 < marginalProduct P z) ∧ ∑ z, marginalProduct P z = 1 := by
  let L := fun i : Fin m => ∑ j, P (i,j)
  let R := fun j : Fin n => ∑ i, P (i,j)
  have hL : ∑ i, L i = 1 := by
    simpa only [L, Fintype.sum_prod_type] using hs
  have hR : ∑ j, R j = 1 := by
    change (∑ j, ∑ i, P (i,j)) = 1
    rw [Finset.sum_comm]
    exact hL
  constructor
  · rintro ⟨i,j⟩
    apply mul_pos
    · exact (hp (i,j)).trans_le (Finset.single_le_sum
        (f := fun v => P (i,v)) (fun v _ => (hp (i,v)).le) (mem_univ j))
    · exact (hp (i,j)).trans_le (Finset.single_le_sum
        (f := fun u => P (u,j)) (fun u _ => (hp (u,j)).le) (mem_univ i))
  · rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, L i * R j) = 1
    simp only [← Finset.mul_sum, hR, mul_one, hL]

private lemma crosses_below {S : Type*} [Fintype S] {P Q : S → ℝ}
    (hs : ∑ i, P i = ∑ i, Q i) (hne : P ≠ Q) :
    ∃ i, P i < Q i := by
  classical
  by_contra! h
  have hz : (∑ i, (P i - Q i)) = 0 := by
    rw [Finset.sum_sub_distrib, hs, sub_self]
  apply hne
  funext i
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (h j))).mp hz i (mem_univ i))

private lemma zero_between {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    (hn : ∀ x, 0 < x → 0 ≤ f x) {l r x : ℝ}
    (hl : 0 < l) (hlr : l < r) (hxl : l ≤ x) (hxr : x ≤ r)
    (hfl : f l = 0) (hfr : f r = 0) : f x = 0 := by
  let a := (r-x)/(r-l)
  let b := (x-l)/(r-l)
  have hd := sub_pos.mpr hlr
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxr) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxl) hd.le
  have hab : a+b = 1 := by
    dsimp only [a, b]
    field_simp [hd.ne']; ring
  have hm : a*l + b*r = x := by
    dsimp only [a, b]
    field_simp [hd.ne']; ring
  have hc := hf.2 (mem_Ioi.mpr hl) (mem_Ioi.mpr (hl.trans hlr))
    ha hb hab
  simp only [smul_eq_mul, hm, hfl, hfr, mul_zero, add_zero] at hc
  exact le_antisymm hc (hn _ (hl.trans_le hxl))

private lemma detect_laws {S : Type*} [Fintype S] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioi 0) f) (hn : ∀ x, 0 < x → 0 ≤ f x)
    (htest : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f (1 - t) + f (1 + t))
    {P Q : S → ℝ} (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (hs : ∑ i, P i = ∑ i, Q i) (hD : fDiv f P Q = 0) : P = Q := by
  classical
  have hterm (i : S) : f (P i / Q i) = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hq j).le
        (hn _ (div_pos (hp j) (hq j))))).mp hD i (mem_univ i)
    exact (mul_eq_zero.mp hz).resolve_left (hq i).ne'
  by_contra hne
  obtain ⟨i, hi⟩ := crosses_below hs hne
  obtain ⟨j, hj⟩ := crosses_below hs.symm (Ne.symm hne)
  let l := P i / Q i
  let r := P j / Q j
  have hl : 0 < l := div_pos (hp i) (hq i)
  have hl1 : l < 1 := (div_lt_one (hq i)).2 hi
  have hr1 : 1 < r := (one_lt_div (hq j)).2 hj
  let t := min (1-l) (r-1)
  have ht : 0 < t := lt_min (sub_pos.mpr hl1) (sub_pos.mpr hr1)
  have htl : t ≤ 1-l := min_le_left _ _
  have htr : t ≤ r-1 := min_le_right _ _
  have ht1 : t < 1 := by linarith only [htl, hl]
  have atzero (x : ℝ) (h₁ : l ≤ x) (h₂ : x ≤ r) : f x = 0 :=
    zero_between hf hn hl (hl1.trans hr1) h₁ h₂ (hterm i) (hterm j)
  have hminus := atzero (1-t) (by linarith only [htl]) (by linarith only [ht, hr1])
  have hplus := atzero (1+t) (by linarith only [ht, hl1]) (by linarith only [htr])
  have h := htest t ⟨ht, ht1⟩
  linarith only [h, hminus, hplus]

-- The two diagonal atoms carry ratio 1+t, the other two ratio 1-t.
private def checker (t : ℝ) (z : Fin 2 × Fin 2) : ℝ :=
  if z.1 = z.2 then (1+t)/4 else (1-t)/4

private lemma checker_row (t : ℝ) (i : Fin 2) :
    (∑ j, checker t (i,j)) = 1/2 := by
  fin_cases i <;> norm_num [Fin.sum_univ_two, checker] <;> ring

private lemma checker_col (t : ℝ) (j : Fin 2) :
    (∑ i, checker t (i,j)) = 1/2 := by
  fin_cases j <;> norm_num [Fin.sum_univ_two, checker] <;> ring

private lemma checker_ref (t : ℝ) (z : Fin 2 × Fin 2) :
    marginalProduct (checker t) z = 1/4 := by
  rw [marginalProduct, checker_row, checker_col]
  norm_num

/-- **When zero f-information detects independence.**
Consider finite joint
probability tables with strictly positive cells. Take a convex generator
on positive likelihood ratios, normalized to be nonnegative and zero at
one. Its divergence from the product of the marginals vanishes exactly at
independence for every such table if and only if, for each $0<t<1$, the
values at $1-t$ and $1+t$ are not both zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part I, Exercise I.40(i), (a)–(c), p. 182, asks for examples distinguishing
independence detection from equality in data processing. The criterion for
all full-support finite tables and the reduction to fair binary marginals
are derived here; no data-processing equality criterion is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem f_information_independence_detector (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Ioi 0) f) (hn : ∀ x, 0 < x → 0 ≤ f x) (h1 : f 1 = 0) :
    (∀ (m n : ℕ) (P : Fin m × Fin n → ℝ),
      (∀ z, 0 < P z) → (∑ z, P z) = 1 →
      let Q := fun z : Fin m × Fin n => (∑ j, P (z.1,j)) * ∑ i, P (i,z.2)
      (fDiv f P Q = 0 ↔ P = Q)) ↔
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f (1 - t) + f (1 + t) := by
  classical
  constructor
  · intro hall t ht
    by_contra! hbad
    have hm := hn (1-t) (sub_pos.mpr ht.2)
    have hp := hn (1+t) (by linarith only [ht.1])
    have hminus : f (1 - t) = 0 := by linarith only [hm, hp, hbad]
    have hplus : f (1 + t) = 0 := by linarith only [hm, hp, hbad]
    have hpos (z : Fin 2 × Fin 2) : 0 < checker t z := by
      unfold checker
      split_ifs <;> linarith only [ht.1, ht.2]
    have hsum : (∑ z, checker t z) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [checker_row]
      norm_num [Fin.sum_univ_two]
    have hz : fDiv f (checker t) (marginalProduct (checker t)) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hr : checker t z / marginalProduct (checker t) z =
          if z.1 = z.2 then 1+t else 1-t := by
        rw [checker_ref, checker]
        split_ifs <;> ring
      rw [hr]
      split_ifs <;> simp [hminus, hplus]
    have he := (hall 2 2 (checker t) hpos hsum).1 hz
    have hd : checker t (0,0) = marginalProduct (checker t) (0,0) := congrFun he _
    rw [checker_ref] at hd
    simp only [checker, ite_true] at hd
    linarith only [ht.1, hd]
  · intro htest m n P hp hs
    change fDiv f P (marginalProduct P) = 0 ↔ P = marginalProduct P
    obtain ⟨hq, hsum⟩ := product_law P hp hs
    constructor
    · exact detect_laws hf hn htest hp hq (hs.trans hsum.symm)
    · intro he
      apply Finset.sum_eq_zero
      intro z _
      have hr : P z / marginalProduct P z = 1 := by
        rw [congrFun he z, div_self (hq z).ne']
      rw [hr, h1, mul_zero]

end
end InformationTheory
