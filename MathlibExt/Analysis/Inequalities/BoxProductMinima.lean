/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Analysis.Convex.GreedyMajorization
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith

/-!
# The range of products on a positive box slice

The least product occurs at a tuple of endpoints with at most one residual coordinate;
the largest occurs at the constant tuple. Between these tuples a line segment stays in the
same box and preserves the sum, so there are no gaps in the attainable products.
-/

public section

open Finset

namespace Real

private noncomputable abbrev loss (a t : ℝ) := log a - log (a + t)

private lemma convex_loss {a b : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Icc 0 (b - a)) (loss a) := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy hxy s t hs ht hst
  have h := strictConcaveOn_log_Ioi.2 (show 0 < a + x from add_pos_of_pos_of_nonneg ha hx.1)
    (show 0 < a + y from add_pos_of_pos_of_nonneg ha hy.1) (by simpa using hxy) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  rw [show s * (a+x) + t * (a+y) = a + (s*x + t*y) by nlinarith [congrArg (· * a) hst]] at h
  dsimp [loss]; nlinarith [congrArg (· * log a) hst]

private lemma sum_excess {p q : ℕ} {a b c : ℝ} {x : Fin (p + q + 1) → ℝ}
    (hs : ∑ i, x i = p * a + q * b + c) :
    ∑ i, (x i - a) = q * (b-a) + (c-a) := by
  rw [sum_sub_distrib, hs]; simp [nsmul_eq_mul]; ring

private lemma loss_sum {p q : ℕ} {a b : ℝ} (ha : 0 < a) {x : Fin (p + q + 1) → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) :
    ∑ i, loss a (x i - a) = ((p : ℝ) + q + 1) * log a - log (∏ i, x i) := by
  rw [log_prod (fun i _ ↦ (ha.trans_le (hx i).1).ne')]
  simp [loss, sum_sub_distrib, nsmul_eq_mul]

private lemma loss_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (p q : ℕ) :
    q * loss a (b-a) + loss a (c-a) =
      ((p : ℝ) + q + 1) * log a - log (a^p * b^q * c) := by
  rw [log_mul (mul_pos (pow_pos ha _) (pow_pos hb _)).ne' hc.ne',
    log_mul (pow_pos ha _).ne' (pow_pos hb _).ne', log_pow, log_pow]
  simp [loss]; ring

/-- **Sharp lower product bound with a fixed sum and positive common bounds.**
Take $p + q + 1$ factors in $[a,b]$, where $a>0$, and prescribe their sum as $pa+qb+c$ with
$c\in[a,b]$. Their product is at least $a^p b^q c$.

Source: proved here. -/
theorem box_product_lower {a b c : ℝ} (ha : 0 < a) (hc : c ∈ Set.Icc a b) {p q : ℕ}
    {x : Fin (p + q + 1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) (hs : ∑ i, x i = p * a + q * b + c) :
    a^p * b^q * c ≤ ∏ i, x i := by
  have h := (convex_loss (b := b) ha).convexOn.sum_le_mul_add_of_sum_eq
    (show loss a 0 = 0 by simp [loss])
    (fun i (_ : i ∈ univ) ↦ show x i - a ∈ Set.Icc 0 (b - a) by
      constructor <;> linarith [(hx i).1, (hx i).2])
    (show c-a ∈ Set.Icc 0 (b-a) by constructor <;> linarith [hc.1, hc.2]) (sum_excess hs)
  have hcp := ha.trans_le hc.1
  have hbp := hcp.trans_le hc.2
  rw [loss_sum ha hx, loss_bound ha hbp hcp p q] at h
  apply (log_le_log_iff (mul_pos (mul_pos (pow_pos ha _) (pow_pos hbp _)) hcp)
    (prod_pos (fun i _ ↦ ha.trans_le (hx i).1))).mp
  linarith

/-- **Equality cases for the minimum product on a positive box slice.**
Suppose $a>0$ and $a\le c<b$. For $p + q + 1$ numbers in $[a,b]$ with sum $pa+qb+c$, the
product equals $a^p b^q c$ precisely when each factor lies in $\{a,c,b\}$ and exactly
$q$ factors equal $b$.

Source: proved here. -/
theorem box_product_eq_lower_iff {a b c : ℝ} (ha : 0 < a) (hc : c ∈ Set.Ico a b) {p q : ℕ}
    {x : Fin (p + q + 1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) (hs : ∑ i, x i = p * a + q * b + c) :
    (∏ i, x i) = a^p * b^q * c ↔ (∀ i, x i = a ∨ x i = c ∨ x i = b) ∧
      (univ.filter (fun i ↦ x i = b)).card = q := by
  have h := (convex_loss (b := b) ha).sum_eq_mul_add_iff_of_sum_eq
    (show loss a 0 = 0 by simp [loss])
    (fun i (_ : i ∈ univ) ↦ show x i - a ∈ Set.Icc 0 (b - a) by
      constructor <;> linarith [(hx i).1, (hx i).2])
    (show c-a ∈ Set.Ico 0 (b-a) by constructor <;> linarith [hc.1, hc.2]) (sum_excess hs)
  have hcp := ha.trans_le hc.1
  have hbp := hcp.trans hc.2
  rw [loss_sum ha hx, loss_bound ha hbp hcp p q] at h
  have he : log (∏ i, x i) = log (a^p * b^q * c) ↔ (∏ i, x i) = a^p * b^q * c :=
    ⟨fun e ↦ log_injOn_pos (prod_pos (fun i _ ↦ ha.trans_le (hx i).1))
      (mul_pos (mul_pos (pow_pos ha _) (pow_pos hbp _)) hcp) e, congrArg log⟩
  simpa [sub_eq_zero, he] using h

private def extreme (p q : ℕ) (a b c : ℝ) : Fin (p + q + 1) → ℝ :=
  Fin.cons c (Fin.append (fun _ : Fin p ↦ a) (fun _ : Fin q ↦ b))

private lemma extreme_mem {a b c : ℝ} (hc : c ∈ Set.Icc a b) (p q : ℕ) (i : Fin (p + q + 1)) :
    extreme p q a b c i ∈ Set.Icc a b := by
  have hab := hc.1.trans hc.2
  refine Fin.cases hc (fun j ↦ ?_) i
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp [extreme, Fin.append_left, hab]
  · simp [extreme, Fin.append_right, hab]

private lemma extreme_sum (p q : ℕ) (a b c : ℝ) : ∑ i, extreme p q a b c i = p * a + q * b + c := by
  rw [extreme, Fin.sum_cons, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right, nsmul_eq_mul]; ring

private lemma extreme_prod (p q : ℕ) (a b c : ℝ) : ∏ i, extreme p q a b c i = a^p * b^q * c := by
  rw [extreme, Fin.prod_cons, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]; ring

private lemma prod_le_mean_pow {N : ℕ} (hN : 0 < (N : ℝ)) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    {m : ℝ} (hm : 0 ≤ m) (hs : ∑ i, x i = N * m) : (∏ i, x i) ≤ m ^ N := by
  have H := geom_mean_le_arith_mean univ (fun _ : Fin N ↦ (1 : ℝ)) x (by simp)
    (by simpa using hN) (fun i _ ↦ hx i)
  rw [← rpow_natCast, ← rpow_inv_le_iff_of_pos (prod_nonneg (fun i _ ↦ hx i)) hm hN]
  simpa [hs, hN.ne'] using H

/-- **Every intermediate product is attained on a positive fixed-sum box slice.**
Let $a>0$, $c\in[a,b]$, and $N=p + q + 1$ for natural $p,q$. Among tuples of $N$ factors
from $[a,b]$ with sum $S=pa+qb+c$, the attainable products form the entire closed interval
$[a^p b^q c,(S/N)^N]$.

Source: proved here. -/
theorem image_box_product_eq_Icc {a b c : ℝ} (ha : 0 < a) (hc : c ∈ Set.Icc a b) (p q : ℕ) :
    let N := p + q + 1
    let S := (p : ℝ)*a + q*b + c
    (fun x : Fin N → ℝ ↦ ∏ i, x i) '' {x | (∀ i, x i ∈ Set.Icc a b) ∧ ∑ i, x i = S} =
      Set.Icc (a^p * b^q * c) ((S / N)^N) := by
  let N := p + q + 1
  let S := (p : ℝ)*a + q*b + c
  let m := S / N
  let g := extreme p q a b c
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hsum : S = N * m := by dsimp [m]; field_simp
  have hg : ∀ i, g i ∈ Set.Icc a b := extreme_mem hc p q
  have hgs : ∑ i, g i = S := extreme_sum ..
  have hm : m ∈ Set.Icc a b := by
    have hlo := sum_le_sum (s := univ) (fun i (_ : i ∈ univ) ↦ (hg i).1)
    have hhi := sum_le_sum (s := univ) (fun i (_ : i ∈ univ) ↦ (hg i).2)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hgs] at hlo hhi
    constructor <;> nlinarith
  apply Set.Subset.antisymm
  · rintro y ⟨x, ⟨hx,hs⟩, rfl⟩
    exact ⟨box_product_lower ha hc hx hs, prod_le_mean_pow hN x
      (fun i ↦ ha.le.trans (hx i).1) (ha.le.trans hm.1) (hs.trans hsum)⟩
  · intro y hy
    let v (t : ℝ) (i : Fin N) := (1-t) * g i + t * m
    let P (t : ℝ) := ∏ i, v t i
    have hP : Continuous P := continuous_finsetProd _ fun i _ ↦ by dsimp [v]; fun_prop
    have h₀ : P 0 = a^p * b^q * c := by simpa [P, v, g] using extreme_prod p q a b c
    have h₁ : P 1 = m^N := by simp [P, v]
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc zero_le_one hP.continuousOn
      (show y ∈ Set.Icc (P 0) (P 1) by rw [h₀, h₁]; exact hy)
    refine ⟨v t, ⟨fun i ↦ ?_, ?_⟩, hty⟩
    · exact (convex_Icc a b (hg i) hm (sub_nonneg.mpr ht.2) ht.1 (by ring) : _)
    · dsimp only [v]; rw [sum_add_distrib, ← mul_sum, hgs]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (1 - t) * S + (N : ℝ) * (t * m) = S
      rw [hsum]; ring

end Real
