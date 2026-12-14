/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.Dovetailing

open Convexity Finset Matrix ZeroSumLP

private theorem mass_lt {I : Type*} [Fintype I] (x : StdSimplex ℝ I) (f : I → ℝ)
    {a v ε : ℝ} (base : ∀ i, a ≤ f i) (avg : ∑ i, x.weights i * f i ≤ v) (he : 0 < ε) :
    (∑ i, if v + ε*(v-a) < f i then x.weights i else 0) < (1+ε)⁻¹ := by
  classical
  have nn (i) : 0 ≤ x.weights i := x.weights_nonneg i
  have submean : ∑ i, x.weights i * (f i-a) ≤ v-a := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,x.total_of_fintype,one_mul]; linarith
  have va : 0 ≤ v-a :=
    (sum_nonneg fun i _ => mul_nonneg (nn i) (sub_nonneg.mpr (base i))).trans submean
  by_cases pos : ∃ i, v + ε*(v-a) < f i ∧ 0 < x.weights i
  · obtain ⟨j,hj,hp⟩ := pos
    let b i := if v + ε*(v-a) < f i then x.weights i else 0
    have le' i : b i * ((1+ε)*(v-a)) ≤ x.weights i * (f i-a) := by
      dsimp [b]; split_ifs with h
      · apply mul_le_mul_of_nonneg_left _ (nn i); linarith
      · simp only [zero_mul]; exact mul_nonneg (nn i) (sub_nonneg.mpr (base i))
    have lt' : (∑ i, b i) * ((1+ε)*(v-a)) < v-a := by
      rw [sum_mul]; apply lt_of_lt_of_le _ submean
      apply sum_lt_sum (fun i _ => le' i) ⟨j,mem_univ _,?_⟩
      simp only [b,ite_eq_left hj]; apply mul_lt_mul_of_pos_left _ hp; linarith
    have vac : 0 < v-a := lt_of_le_of_ne va (by rintro e; rw [← e] at lt'; linarith)
    change ∑ i, b i < _
    rw [← one_div,lt_div_iff₀ (by linarith : 0 < 1+ε)]
    exact lt_of_mul_lt_mul_right (by nlinarith only [lt']) vac.le
  · have zero (i) : (if v + ε*(v-a) < f i then x.weights i else 0) = 0 := by
      split_ifs with h
      · exact le_antisymm (not_lt.mp fun h' => pos ⟨i,h,h'⟩) (nn i)
      · rfl
    simp only [zero,sum_const_zero]; positivity

private theorem cover {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (A : J → I → ℝ) (x : StdSimplex ℝ I) {a v ε : ℝ} (low : ∀ j i, a ≤ A j i)
    (avg : ∀ j, ∑ i, x.weights i * A j i ≤ v) (he : 0 < ε) (k : ℕ) (hk : 0 < k)
    (hc : (Fintype.card J : ℝ) ≤ (1 + ε) ^ k) :
    ∃ S : Finset I, S.card ≤ k ∧ ∀ j, ∃ i ∈ S, A j i ≤ v + ε*(v-a) := by
  classical
  let W (s : Fin k → I) := ∏ t, x.weights (s t)
  let Z (j : J) (i : I) := if v + ε*(v-a) < A j i then x.weights i else 0
  have wpos (s) : 0 ≤ W s := prod_nonneg fun _ _ => x.weights_nonneg _
  have total : ∑ s, W s = 1 := by
    dsimp only [W]; rw [← Fintype.prod_sum]; simp [x.total_of_fintype]
  have znn j : 0 ≤ ∑ i, Z j i := sum_nonneg fun i _ => ite_nonneg (x.weights_nonneg _) le_rfl
  have rare j : (∑ s : Fin k → I, ∏ t, Z j (s t)) < ((1+ε)⁻¹)^k := by
    rw [← Fintype.prod_sum]; simp only [prod_const,card_univ,Fintype.card_fin]
    exact pow_lt_pow_left₀ (mass_lt x (A j) (low j) (avg j) he) (znn j) hk.ne'
  by_contra! bad
  have contradiction : 1 ≤ ∑ j, ∑ s : Fin k → I, ∏ t, Z j (s t) := by
    rw [← total,sum_comm]; apply sum_le_sum; intro s _
    obtain ⟨j,hj⟩ := bad (univ.image s)
      (by simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := s)))
    have all t : v + ε*(v-a) < A j (s t) := hj _ (mem_image_of_mem s (mem_univ t))
    calc W s = ∏ t, Z j (s t) := by simp [W,Z,all]
         _ ≤ _ := single_le_sum (f := fun b => ∏ t, Z b (s t)) (fun b _ =>
           prod_nonneg fun t _ => ite_nonneg (x.weights_nonneg (s t)) le_rfl) (mem_univ j)
  have bound := sum_lt_sum_of_nonempty (univ_nonempty (α := J)) (fun j _ => rare j)
  simp only [sum_const,card_univ,nsmul_eq_mul,inv_pow] at bound
  have hprod : (Fintype.card J : ℝ) * ((1 + ε) ^ k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity : 0 < (1 + ε) ^ k)]; exact hc
  linarith

/-- **Short response menus in a finite zero-sum game.** The row player maximizes a real
payoff table $A$ with $m>0$ rows and $n>0$ columns; $a,b$ bound all its entries below and
above, and $v$ is its mixed minimax value. For $\varepsilon>0$ and positive integers $k,l$
such that $(1+\varepsilon)^k\ge n$ and $(1+\varepsilon)^l\ge m$, there are at most $k$ rows
and at most $l$ columns with these properties: after seeing any column one can select a listed
row paying at least $v-\varepsilon(b-v)$, and after seeing any row one can select a listed
column paying at most $v+\varepsilon(v-a)$. The selected response may depend on the observed
pure move; uniform mixing over the menu is not required.

Source: R. J. Lipton and N. E. Young, [*Simple Strategies for Large Zero-Sum Games with Applications to Complexity Theory*](http://cs.ucr.edu/~neal/publication/Lipton94Simple.pdf),
STOC 1994, §3.1, Theorem 3, p. 736. The formulation with capacities that may exceed the
number of available actions and with arbitrary enclosing payoff bounds is proved here. -/
theorem exists_dovetailing_menus {m n k l : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (A : Matrix (Fin m) (Fin n) ℝ) {a b ε : ℝ} (he : 0 < ε) (hA : ∀ i j, A i j ∈ Set.Icc a b)
    (hr : (n : ℝ) ≤ (1 + ε) ^ k) (hc : (m : ℝ) ≤ (1 + ε) ^ l) :
    (∃ S : Finset (Fin m), S.card ≤ k ∧ ∀ j, ∃ i ∈ S,
      matrixGameValue A - ε*(b-matrixGameValue A) ≤ A i j) ∧
    (∃ T : Finset (Fin n), T.card ≤ l ∧ ∀ i, ∃ j ∈ T,
      A i j ≤ matrixGameValue A + ε*(matrixGameValue A-a)) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨u,w,hu,hw,eu,ew⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨x,_,hx⟩ := hu.1.exists_stdSimplex; rw [eu] at hx
  obtain ⟨y,_,hy⟩ := hw.1.exists_stdSimplex; rw [ew] at hy
  obtain ⟨S,hS,g⟩ := cover (fun j i => -A i j) x (a := -b) (v := -matrixGameValue A)
    (fun j i => neg_le_neg (hA i j).2) (fun j => by
      simp only [mul_neg,sum_neg_distrib,neg_le_neg_iff]; exact hx j) he k hk (by simpa using hr)
  obtain ⟨T,hT,f⟩ := cover (fun i j => A i j) y (a := a) (v := matrixGameValue A)
    (fun i j => (hA i j).1) (fun i => by simpa [mulVec,dotProduct,mul_comm] using hy i)
    he l hl (by simpa using hc)
  refine ⟨⟨S,hS,fun j => ?_⟩,⟨T,hT,f⟩⟩
  obtain ⟨i,hi,good⟩ := g j; exact ⟨i,hi,by linarith⟩

/-- **Strict menu bounds when there is slack in the size threshold.** Consider a finite
zero-sum matrix game with $m,n>0$ rows and columns and payoffs in $[a,b]$. Suppose the mixed
value $v$ is strictly between $a$ and $b$. Given $\varepsilon>0$ and natural numbers $k,l$
with $n<(1+\varepsilon)^k$ and $m<(1+\varepsilon)^l$, these thresholds force $k,l>0$.
There are menus of at most $k$ rows and $l$ columns. Against each revealed pure column some
listed row scores strictly more than
$v-\varepsilon(b-v)$; against each revealed pure row some listed column holds the score
strictly below $v+\varepsilon(v-a)$.

Source: R. J. Lipton and N. E. Young, [*Simple Strategies for Large Zero-Sum Games with Applications to Complexity Theory*](http://cs.ucr.edu/~neal/publication/Lipton94Simple.pdf),
STOC 1994, §3.1, Theorem 3, p. 736 (strict case); the nondegenerate value assumption is made
explicit here. -/
theorem exists_strict_menus {m n k l : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {a b ε : ℝ} (he : 0 < ε) (hA : ∀ i j, A i j ∈ Set.Icc a b)
    (hv₁ : a < matrixGameValue A) (hv₂ : matrixGameValue A < b)
    (hr : (n : ℝ) < (1 + ε) ^ k) (hc : (m : ℝ) < (1 + ε) ^ l) :
    (∃ S : Finset (Fin m), S.card ≤ k ∧ ∀ j, ∃ i ∈ S,
      matrixGameValue A - ε*(b-matrixGameValue A) < A i j) ∧
    (∃ T : Finset (Fin n), T.card ≤ l ∧ ∀ i, ∃ j ∈ T,
      A i j < matrixGameValue A + ε*(matrixGameValue A-a)) := by
  have capacity_pos {s c : ℕ} (hs : 0 < s) (hthreshold : (s : ℝ) < (1 + ε) ^ c) : 0 < c := by
    by_contra h
    have hc0 : c = 0 := by omega
    have hs₁ : 1 ≤ s := hs
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs₁
    exact (not_lt_of_ge hsR) (by simpa [hc0] using hthreshold)
  have hk : 0 < k := capacity_pos hn hr
  have hl : 0 < l := capacity_pos hm hc
  open Filter Topology in
  have pick : ∃ d : ℝ, 0 < d ∧ d < ε ∧ (n : ℝ) < (1 + d) ^ k ∧ (m : ℝ) < (1 + d) ^ l := by
    have h (a : ℝ) (j : ℕ) (ha : a < (1 + ε) ^ j) : ∀ᶠ d in 𝓝[<] ε, a < (1 + d) ^ j := by
      have near : ∀ᶠ d in 𝓝 ε, a < (1 + d) ^ j := (isOpen_lt continuous_const
        (show Continuous (fun d : ℝ => (1 + d) ^ j) by fun_prop)).mem_nhds ha
      exact near.filter_mono nhdsWithin_le_nhds
    have h₀ : ∀ᶠ d in 𝓝[<] ε, 0 < d := by
      have near : ∀ᶠ d in 𝓝 ε, 0 < d := eventually_gt_nhds he
      exact near.filter_mono nhdsWithin_le_nhds
    have h₁ : ∀ᶠ d in 𝓝[<] ε, d < ε := self_mem_nhdsWithin
    exact (h₀.and (h₁.and ((h n k hr).and (h m l hc)))).exists
  obtain ⟨d,hd,hde,h₁,h₂⟩ := pick
  obtain ⟨⟨S,sz,row⟩,⟨T,tz,col⟩⟩ := exists_dovetailing_menus hm hn hk hl A hd hA h₁.le h₂.le
  refine ⟨⟨S,sz,fun j => ?_⟩,⟨T,tz,fun i => ?_⟩⟩
  · obtain ⟨i,h,resp⟩ := row j
    exact ⟨i,h,by nlinarith [mul_pos (sub_pos.mpr hde) (sub_pos.mpr hv₂)]⟩
  · obtain ⟨j,h,resp⟩ := col i
    exact ⟨j,h,by nlinarith [mul_pos (sub_pos.mpr hde) (sub_pos.mpr hv₁)]⟩

end MathlibExt.GameTheory.Dovetailing
