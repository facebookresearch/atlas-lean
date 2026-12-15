/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LocallySparseColoring.UniformProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Random maps, weighted counts and union bounds

Tools for the two random steps of the colouring lemmas of Section 8 of D. Y. Kang, T. Kelly,
D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of
Math. 198 (2023), 537–618: a random partition of a hypergraph and a random choice among several
colourings. Both are uniform random maps `x : X → α` between finite types, analysed with the
counting-form probability `uprob` and mean `uexp` of the uniform product space.

## Main definitions

* `wcount w T x`: the weighted number $\sum_{i : x(i) \in T} w(i)$ of coordinates of `x` in `T`.

## Main results

* `uprob_le_abs_sub_ge`: McDiarmid's two-sided bound for functions with bounded differences.
* `uexp_wcount`, `abs_wcount_sub_le`: the mean and the bounded differences of a weighted count.
* `exists_forall_not_of_sum_uprob_lt_one`: the union bound.
* `eventually_mul_exp_neg_lt_one`, `eventually_rpow_le_mul`: two elementary asymptotic bounds.
-/

@[expose] public section

open Finset Filter Topology

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open MathlibExt.Combinatorics.SimpleGraph.LocallySparse

variable {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α]

/-- **McDiarmid's two-sided bound on the uniform product space.** Let $X$ be a finite set, $\alpha$
a finite nonempty set, $f$ a real function on the maps $x : X \to \alpha$, and $c_i \ge 0$
($i \in X$) such that $|f(x) - f(y)| \le c_i$ whenever $x$ and $y$ agree outside the coordinate
$i$. If $x$ is a uniformly random map $X \to \alpha$, then for every $t > 0$
$$\mathbb P\bigl(|f(x) - \mathbb E f(x)| \ge t\bigr) \le 2 \exp\Bigl(-\frac{2t^2}{\sum_i c_i^2}
\Bigr),$$
with the convention $2t^2 / 0 = 0$, so that the bound reads $2$ when every $c_i = 0$.
Probability and mean are the normalized counts over all $|\alpha|^{|X|}$ maps.

Source: C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, London
Math. Soc. Lecture Note Ser. 141 (1989). -/
theorem uprob_le_abs_sub_ge [Nonempty α] (f : (X → α) → ℝ) (c : X → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ i (x y : X → α), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) {t : ℝ}
    (ht : 0 < t) :
    uprob (fun x => t ≤ |f x - uexp f|) ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have h1 := uprob_le_uexp_sub_le f c hc hbd ht
  have h2 := uprob_le_uexp_sub_le (fun x => -f x) c hc
    (fun i x y hxy => by
      have := hbd i x y hxy
      rwa [show -f x - -f y = -(f x - f y) by ring, abs_neg]) ht
  have hneg : uexp (fun x => -f x) = -uexp f := by
    have := uexp_const_mul (-1) f
    simpa using this
  rw [hneg] at h2
  calc uprob (fun x => t ≤ |f x - uexp f|)
      ≤ uprob (fun x => f x ≤ uexp f - t ∨ -f x ≤ -uexp f - t) := by
        apply uprob_mono
        intro x hx
        rcases le_or_gt 0 (f x - uexp f) with h | h
        · rw [abs_of_nonneg h] at hx
          right
          linarith
        · rw [abs_of_neg h] at hx
          left
          linarith
    _ ≤ uprob (fun x => f x ≤ uexp f - t) + uprob (fun x => -f x ≤ -uexp f - t) :=
        uprob_or_le _ _
    _ ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by linarith

-- Weighted count. For weights `w : X → ℝ`, a set `T` of states and `x : X → α`,
-- $\mathrm{wcount}(w, T, x) = \sum_{i : x(i) \in T} w(i)$.
noncomputable def wcount [DecidableEq α] (w : X → ℝ) (T : Finset α) (x : X → α) : ℝ :=
  ∑ i, if x i ∈ T then w i else 0

-- Mean of a weighted count. For a uniformly random `x : X → α`,
-- $\mathbb E\,\mathrm{wcount}(w, T, x) = (|T| / |\alpha|) \sum_i w(i)$.
theorem uexp_wcount [DecidableEq α] (w : X → ℝ) (T : Finset α) :
    uexp (wcount w T) = (T.card : ℝ) / Fintype.card α * ∑ i, w i := by
  have h1 : ∀ (i : X) (a : α),
      uexp (fun x : X → α => if x i = a then (1 : ℝ) else 0) = (Fintype.card α : ℝ)⁻¹ :=
    fun i a => by rw [← uprob_eq_uexp]; exact uprob_coord_eq i a
  have key : ∀ (i : X) (x : X → α),
      (if x i ∈ T then w i else 0) = w i * ∑ a ∈ T, (if x i = a then (1 : ℝ) else 0) := by
    intro i x
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  unfold wcount
  rw [uexp_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [key i]
  rw [uexp_const_mul, uexp_sum]
  simp only [h1, sum_const, nsmul_eq_mul]
  ring

omit [DecidableEq X] [Fintype α] in
-- Bounded differences of a weighted count. For nonnegative weights, changing the
-- coordinate `i` changes $\mathrm{wcount}(w, T, x)$ by at most $w(i)$.
theorem abs_wcount_sub_le [DecidableEq α] (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (T : Finset α)
    (i : X) (x y : X → α) (hxy : ∀ j, j ≠ i → x j = y j) :
    |wcount w T x - wcount w T y| ≤ w i := by
  unfold wcount
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · split_ifs <;> simp [abs_of_nonneg (hw i), hw i]
  · intro j _ hj
    rw [hxy j hj]
    simp
  · simp

omit [DecidableEq X] in
-- For weights $0 \le w_i \le B$, $\sum_i w_i^2 \le B \sum_i w_i$.
theorem sum_sq_le_mul_sum (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {B : ℝ} (hB : ∀ i, w i ≤ B) :
    ∑ i, w i ^ 2 ≤ B * ∑ i, w i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [hw i, hB i]

-- Union bound. If the probabilities of the events `P b`, `b ∈ B`, of a uniformly random
-- `x : X → α` sum to less than one, then some `x` lies in none of them.
theorem exists_forall_not_of_sum_uprob_lt_one [Nonempty α] {β : Type*} (B : Finset β)
    (P : β → (X → α) → Prop) [∀ b, DecidablePred (P b)]
    (h : ∑ b ∈ B, uprob (P b) < 1) : ∃ x : X → α, ∀ b ∈ B, ¬ P b x := by
  classical
  by_contra! hne
  have hsub : (univ : Finset (X → α)) ⊆ B.biUnion fun b => univ.filter (P b) := by
    intro x _
    obtain ⟨b, hb, hP⟩ := hne x
    exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨mem_univ _, hP⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  rw [card_univ] at hc
  have hpos := card_fun_pos (V := X) (α := α)
  have : (1 : ℝ) ≤ ∑ b ∈ B, uprob (P b) := by
    unfold uprob
    rw [← sum_div, le_div_iff₀ hpos, one_mul]
    exact_mod_cast hc
  linarith

-- A stretched exponential beats a linear factor. For $c > 0$ and every $A$,
-- $A\, n\, e^{-c n^{2/3}} < 1$ for all sufficiently large $n$.
theorem eventually_mul_exp_neg_lt_one {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * n * Real.exp (-(c * (n : ℝ) ^ (2 / 3 : ℝ))) < 1 := by
  have hbig : ∀ᶠ n : ℕ in atTop, max 1 (6 * |A| / c ^ 3 + 1) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbig] with n hn
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hnA : 6 * |A| / c ^ 3 < n := by linarith [le_max_right 1 (6 * |A| / c ^ 3 + 1)]
  have hc3 : 0 < c ^ 3 := by positivity
  have h2 : 6 * |A| < n * c ^ 3 := by rwa [div_lt_iff₀ hc3] at hnA
  set y := c * (n : ℝ) ^ (2 / 3 : ℝ) with hydef
  have hy : y ^ 3 = c ^ 3 * (n : ℝ) ^ 2 := by
    rw [hydef, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hy0 : 0 ≤ y := by positivity
  have hexp : y ^ 3 / 6 ≤ Real.exp y := by
    have := Real.pow_div_factorial_le_exp y hy0 3
    simpa [Nat.factorial] using this
  have hlt : A * n < y ^ 3 / 6 := by
    rw [hy]
    have h3 : 6 * |A| * n < n * c ^ 3 * n := mul_lt_mul_of_pos_right h2 (by linarith)
    nlinarith [le_abs_self A]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos y)]
  linarith

-- Sublinear powers. For $a < 1$ and $c > 0$, $x^a \le c x$ for all sufficiently large
-- real $x$.
theorem eventually_rpow_le_mul {a : ℝ} (ha : a < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ a ≤ c * x := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).eventually (gt_mem_nhds hc)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  have : x ^ a = x ^ (-(1 - a)) * x := by
    rw [← Real.rpow_add_one hx0.ne']
    congr 1
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hx.le hx0.le

-- Sublinear powers, natural numbers. For $a < 1$ and $c > 0$, $n^a \le c n$ for all
-- sufficiently large $n$.
theorem eventually_nat_rpow_le_mul {a : ℝ} (ha : a < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ c * n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_rpow_le_mul ha hc)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
