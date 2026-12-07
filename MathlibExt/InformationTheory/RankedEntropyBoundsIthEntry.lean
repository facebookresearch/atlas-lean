/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.InformationTheory.RankedEntropyBounds

/-!
# Shannon entropy bounds given the `i`-th largest entry

Let `2 ≤ i ≤ n` and let `p : Fin n → ℝ` have nonnegative entries in decreasing order
(`Antitone p`) with `∑ j, p j = 1`. Indices start at `0`, so its `i`-th largest entry is
`x = p (i - 1)`. Write `h = Real.negMulLog` (`h x = -x * log x`, natural logarithm, `h 0 = 0`) and
`H(p) = ∑ j, h (p j)` for its Shannon entropy. Then `0 ≤ x ≤ 1/i` and
`H_min(x) ≤ H(p) ≤ H_max(x, n)`, where

* `H_max(x, n) = i * h x + (n - i) * h ((1 - i * x) / (n - i))` if `1/n ≤ x`, whose second term is
  `0` for `i = n` (its factor `n - i` is `0`; then `x = 1/n` is the only value of the case in
  `[0, 1/i]`), and `H_max(x, n) = (i - 1) * h ((1 - (n - i + 1) * x) / (i - 1)) +
  (n - i + 1) * h x` if `x < 1/n`;
* `H_min(x) = h (1 - (i - 1) * x) + (i - 1) * h x`, which does not involve `n`.

Both bounds are attained by such vectors of length `n` with `p (i - 1) = x`: `H_max` at
`(x, …, x, c, …, c)`, with `i` entries `x` and `n - i` entries `c = (1 - i * x) / (n - i)`, for
`1/n ≤ x ≤ 1/i`, and at `(a, …, a, x, …, x)`, with `i - 1` entries
`a = (1 - (n - i + 1) * x) / (i - 1)` and `n - i + 1` entries `x`, for `0 ≤ x < 1/n`; `H_min` at
`(1 - (i - 1) * x, x, …, x, 0, …, 0)`, with `i - 1` entries `x`, for `0 ≤ x ≤ 1/i`. Both bounds
tend to `log i` as `x` tends to `1/i` from below, so the entropy of such a vector tends to `log i`,
uniformly, as its `i`-th largest entry tends to `1/i`.

The upper bound splits the vector into its first `i - 1` entries, which are at least `x`, and its
entries from the `i`-th on, which are at most `x`. Jensen's inequality `ConcaveOn.le_map_sum`
bounds the first block. The second block, rescaled, is a ranked frequency vector with largest entry
proportional to `x`, so the bound for the largest abundance,
`MathlibExt.InformationTheory.RankedEntropyBounds.entropy_bounds_of_largest_entry`, bounds it. As
the slopes of the concave `h` decrease, moving mass from the first block to the second, as far as
the ranking allows, then raises the bound to `H_max(x, n)`. The lower bound bounds `h` below by
its chord through `0` and `x` on `[0, x]`, where the entries from the `i`-th on lie, and by its
chord through `x` and `1 - (i - 1) * x` on that interval, where the first `i - 1` entries lie.

## Main result

* `entropy_bounds_of_ith_largest_entry`

## References

* M. L. Morrison, N. A. Rosenberg, *Mathematical bounds on Shannon entropy given the abundance
  of the ith most abundant taxon*, J. Math. Biol. 87 (2023), article 76, Theorems 3 and 4,
  Equations (4) and (5), Appendix A, Proposition B.4 and the discussion of Figure 2,
  <https://doi.org/10.1007/s00285-023-01997-3>.
-/

public section

open Finset Filter Real Topology

namespace MathlibExt.InformationTheory.RankedEntropyBounds

/-- A sum over `Fin n` as a sum over `range n` of the sequence extending `p` by `0`. -/
private theorem sum_fin_eq {n : ℕ} (p : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ j, f (p j) = ∑ k ∈ range n, f (if h : k < n then p ⟨k, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (if h : k < n then p ⟨k, h⟩ else 0)) n]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- Facts about a ranked sequence: `q` nonnegative and antitone on `range n`, with sum `1` there,
and `x = q (i - 1)` for `2 ≤ i ≤ n`. Then `0 ≤ x`, `i * x ≤ 1`, the first `i - 1` terms lie in
`[x, 1 - (i - 1) * x]` and add up to at least `(i - 1) * x`, and the terms from the `i`-th on lie in
`[0, x]` and add up to at least `x` and at most `(n - i + 1) * x`. -/
private theorem ranked_facts {q : ℕ → ℝ} {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hq0 : ∀ k < n, 0 ≤ q k) (hanti : ∀ k l, k ≤ l → l < n → q l ≤ q k)
    (hsum : ∑ k ∈ range n, q k = 1) :
    0 ≤ q (i - 1) ∧ (i : ℝ) * q (i - 1) ≤ 1 ∧
      ((i : ℝ) - 1) * q (i - 1) ≤ ∑ k ∈ range (i - 1), q k ∧
      q (i - 1) ≤ ∑ k ∈ Ico (i - 1) n, q k ∧
      ∑ k ∈ Ico (i - 1) n, q k ≤ ((n : ℝ) - i + 1) * q (i - 1) ∧
      ∑ k ∈ range (i - 1), q k + ∑ k ∈ Ico (i - 1) n, q k = 1 ∧
      (∀ k < i - 1, q (i - 1) ≤ q k ∧ q k ≤ 1 - ((i : ℝ) - 1) * q (i - 1)) ∧
      (∀ k, i - 1 ≤ k → k < n → 0 ≤ q k ∧ q k ≤ q (i - 1)) ∧
      (∀ k < n, q k ≤ 1) := by
  have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hx0 : 0 ≤ q (i - 1) := hq0 _ (by omega)
  have hsplit : ∑ k ∈ range (i - 1), q k + ∑ k ∈ Ico (i - 1) n, q k = 1 := by
    rw [sum_range_add_sum_Ico _ (by omega), hsum]
  have hSA : ((i : ℝ) - 1) * q (i - 1) ≤ ∑ k ∈ range (i - 1), q k := by
    have := Finset.card_nsmul_le_sum (range (i - 1)) q (q (i - 1)) fun k hk =>
      hanti k (i - 1) (by rw [Finset.mem_range] at hk; omega) (by omega)
    rwa [card_range, nsmul_eq_mul, hi1] at this
  have hxST : q (i - 1) ≤ ∑ k ∈ Ico (i - 1) n, q k :=
    Finset.single_le_sum (f := q) (fun k hk => hq0 k (Finset.mem_Ico.1 hk).2)
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hSTx : ∑ k ∈ Ico (i - 1) n, q k ≤ ((n : ℝ) - i + 1) * q (i - 1) := by
    have := Finset.sum_le_card_nsmul (Ico (i - 1) n) q (q (i - 1)) fun k hk =>
      hanti (i - 1) k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega), hi1] at this
    linarith
  have hle1 : ∀ k < n, q k ≤ 1 := fun k hk => hsum ▸
    Finset.single_le_sum (fun j hj => hq0 j (Finset.mem_range.1 hj)) (Finset.mem_range.2 hk)
  have hq00 : q 0 ≤ 1 - ((i : ℝ) - 1) * q (i - 1) := by
    have h1 : ∑ k ∈ range i, q k ≤ 1 := hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hin) (fun k hk _ => hq0 k (Finset.mem_range.1 hk))
    have h2 : ∑ k ∈ range i, q k = q 0 + ∑ k ∈ Ico 1 i, q k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h3 : ((i : ℝ) - 1) * q (i - 1) ≤ ∑ k ∈ Ico 1 i, q k := by
      have := Finset.card_nsmul_le_sum (Ico 1 i) q (q (i - 1)) fun k hk =>
        hanti k (i - 1) (by rw [Finset.mem_Ico] at hk; omega) (by omega)
      rwa [Nat.card_Ico, nsmul_eq_mul, hi1] at this
    linarith
  refine ⟨hx0, by linarith, hSA, hxST, hSTx, hsplit, fun k hk =>
    ⟨hanti k (i - 1) hk.le (by omega), (hanti 0 k (Nat.zero_le _) (by omega)).trans hq00⟩,
    fun k hk1 hk2 => ⟨hq0 k hk2, hanti (i - 1) k hk1 hk2⟩, hle1⟩

/-- Jensen's inequality for `h`: a nonnegative family over a finite set `s` has
`∑ k ∈ s, h (q k) ≤ #s * h ((∑ k ∈ s, q k) / #s)`. -/
private theorem sum_negMulLog_le_card_mul {ι : Type*} (s : Finset ι) {q : ι → ℝ}
    (hq : ∀ k ∈ s, 0 ≤ q k) :
    ∑ k ∈ s, negMulLog (q k) ≤ #s * negMulLog ((∑ k ∈ s, q k) / #s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hJ := concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => 1 / (#s : ℝ)) (p := q)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun k hk => hq k hk)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  rw [show (∑ k ∈ s, q k) / #s = 1 / #s * ∑ k ∈ s, q k by ring]
  have h2 := mul_le_mul_of_nonneg_left hJ hc.le
  rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h2

/-- The upper bound for the largest abundance, rescaled: a nonnegative antitone vector `t` of length
`m + 1` with positive sum `S` has `∑ j, h (t j) ≤ h (t 0) + m * h ((S - t 0) / m)`. -/
private theorem sum_negMulLog_le_of_antitone {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hanti : Antitone t) (hS : 0 < ∑ j, t j) :
    ∑ j, negMulLog (t j) ≤ negMulLog (t 0) + m * negMulLog ((∑ j, t j - t 0) / m) := by
  set S := ∑ j, t j with hSdef
  obtain ⟨-, -, -, hup⟩ := (entropy_bounds_of_largest_entry (m + 1)).1 (fun j => t j / S)
    (fun j => div_nonneg (ht j) hS.le) (fun a b hab => div_le_div_of_nonneg_right (hanti hab) hS.le)
    (by rw [← Finset.sum_div, div_self hS.ne'])
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [hcast] at hup
  have hscale : ∀ y : ℝ, negMulLog y = y / S * negMulLog S + S * negMulLog (y / S) := fun y => by
    rw [← negMulLog_mul, mul_div_cancel₀ y hS.ne']
  have hL : ∑ j, negMulLog (t j) = negMulLog S + S * ∑ j, negMulLog (t j / S) := by
    rw [Finset.sum_congr rfl fun j _ => hscale (t j), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div, div_self hS.ne', one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h1 := hscale ((S - t 0) / m)
  have he : (S - t 0) / m / S = (1 - t 0 / S) / m := by field_simp
  rw [he] at h1
  have key := mul_le_mul_of_nonneg_left hup hS.le
  have e : negMulLog (t 0) + m * negMulLog ((S - t 0) / m) =
      negMulLog S + S * (negMulLog (t 0 / S) + m * negMulLog ((1 - t 0 / S) / m)) := by
    rw [h1, hscale (t 0)]; field_simp; ring
  rw [e, hL]
  linarith

/-- If `0 ≤ a` and `a * (x - y) = 0`, then `a * f x = a * f y` for every function `f`: either
`a = 0`, or `a > 0` and `x = y`. -/
private theorem mul_apply_eq_of_mul_sub_eq_zero (f : ℝ → ℝ) {a x y : ℝ} (ha : 0 ≤ a)
    (h : a * (x - y) = 0) : a * f x = a * f y := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha'.ne')]

/-- Moving mass between two blocks: if `0 ≤ β ≤ v ≤ u ≤ α` and `k * α + m * β = k * u + m * v`
with `0 ≤ k` and `0 ≤ m`, then `k * h α + m * h β ≤ k * h u + m * h v`, as the slopes of the
concave `h` decrease. -/
private theorem two_blocks_le {k m α β u v : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hβ : 0 ≤ β)
    (hβv : β ≤ v) (hvu : v ≤ u) (huα : u ≤ α) (hsum : k * α + m * β = k * u + m * v) :
    k * negMulLog α + m * negMulLog β ≤ k * negMulLog u + m * negMulLog v := by
  have hD : k * (α - u) = m * (v - β) := by linear_combination hsum
  rcases huα.eq_or_lt with rfl | hlt
  · have : m * negMulLog v = m * negMulLog β :=
      mul_apply_eq_of_mul_sub_eq_zero negMulLog hm (by rw [← hD]; ring)
    linarith
  rcases hβv.eq_or_lt with rfl | hlt'
  · have : k * negMulLog α = k * negMulLog u :=
      mul_apply_eq_of_mul_sub_eq_zero negMulLog hk (by rw [hD]; ring)
    linarith
  have hαu : 0 < α - u := by linarith
  have hvβ : 0 < v - β := by linarith
  have hs : (negMulLog α - negMulLog u) / (α - u) ≤ (negMulLog v - negMulLog β) / (v - β) := by
    rcases hvu.eq_or_lt with rfl | hvu'
    · exact concaveOn_negMulLog.slope_anti_adjacent (x := β) (y := v) (z := α) hβ
        (show (0 : ℝ) ≤ α by linarith) hlt' hlt
    · exact (concaveOn_negMulLog.slope_anti_adjacent (x := v) (y := u) (z := α)
        (show (0 : ℝ) ≤ v by linarith) (show (0 : ℝ) ≤ α by linarith) hvu' hlt).trans
        (concaveOn_negMulLog.slope_anti_adjacent (x := β) (y := v) (z := u) hβ
          (show (0 : ℝ) ≤ u by linarith) hlt' hvu')
  have e1 := (div_mul_cancel₀ (negMulLog α - negMulLog u) hαu.ne').symm
  have e2 := (div_mul_cancel₀ (negMulLog v - negMulLog β) hvβ.ne').symm
  have hDn : 0 ≤ k * (α - u) := mul_nonneg hk hαu.le
  have key : k * (negMulLog α - negMulLog u) ≤ m * (negMulLog v - negMulLog β) := by
    rw [e1, e2]
    calc k * ((negMulLog α - negMulLog u) / (α - u) * (α - u))
        = (k * (α - u)) * ((negMulLog α - negMulLog u) / (α - u)) := by ring
      _ ≤ (k * (α - u)) * ((negMulLog v - negMulLog β) / (v - β)) :=
          mul_le_mul_of_nonneg_left hs hDn
      _ = m * ((negMulLog v - negMulLog β) / (v - β) * (v - β)) := by rw [hD]; ring
  linarith

/-- The upper bound in both cases, for a ranked sequence `q` on `range n` with `x = q (i - 1)`: the
first `i - 1` terms by Jensen's inequality, the terms from the `i`-th on by the bound for the
largest abundance, and then `two_blocks_le`. -/
private theorem upper_bounds {q : ℕ → ℝ} {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hq0 : ∀ k < n, 0 ≤ q k) (hanti : ∀ k l, k ≤ l → l < n → q l ≤ q k)
    (hsum : ∑ k ∈ range n, q k = 1) :
    (1 / (n : ℝ) ≤ q (i - 1) → ∑ k ∈ range n, negMulLog (q k) ≤
        i * negMulLog (q (i - 1)) + (n - i) * negMulLog ((1 - i * q (i - 1)) / (n - i))) ∧
    (q (i - 1) < 1 / (n : ℝ) → ∑ k ∈ range n, negMulLog (q k) ≤
        (i - 1) * negMulLog ((1 - (n - i + 1) * q (i - 1)) / (i - 1)) +
          (n - i + 1) * negMulLog (q (i - 1))) := by
  obtain ⟨hx0, hix, hSA, hxST, hSTx, hsplit, hhead, htail, -⟩ :=
    ranked_facts hi hin hq0 hanti hsum
  set x := q (i - 1) with hx
  set SA := ∑ k ∈ range (i - 1), q k with hSAdef
  set ST := ∑ k ∈ Ico (i - 1) n, q k with hSTdef
  have hi1 : (1 : ℝ) ≤ (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hni : (0 : ℝ) ≤ (n : ℝ) - i := by
    have : (i : ℝ) ≤ n := by exact_mod_cast hin
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hi.trans hin
    linarith
  -- the first `i - 1` entries: Jensen's inequality
  have hA : ∑ k ∈ range (i - 1), negMulLog (q k) ≤
      ((i : ℝ) - 1) * negMulLog (SA / ((i : ℝ) - 1)) := by
    have h := sum_negMulLog_le_card_mul (range (i - 1)) (q := q)
      (fun k hk => hq0 k (by rw [Finset.mem_range] at hk; omega))
    rwa [card_range, Nat.cast_sub (by omega), Nat.cast_one] at h
  -- the entries from the `i`-th on: the bound for the largest abundance
  have hT : ∑ k ∈ Ico (i - 1) n, negMulLog (q k) ≤
      negMulLog x + ((n : ℝ) - i) * negMulLog ((ST - x) / ((n : ℝ) - i)) := by
    have e : ∀ g : ℕ → ℝ, ∑ k ∈ Ico (i - 1) n, g k = ∑ j : Fin (n - i + 1), g (i - 1 + j) := by
      intro g
      rw [Finset.sum_Ico_eq_sum_range, show n - (i - 1) = n - i + 1 by omega,
        ← Fin.sum_univ_eq_sum_range (fun k => g (i - 1 + k))]
    have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hin
    rcases hx0.eq_or_lt with h0 | hpos
    · have hz : ∀ k ∈ Ico (i - 1) n, q k = 0 := fun k hk => by
        rw [Finset.mem_Ico] at hk
        have := htail k hk.1 hk.2
        linarith [this.1, this.2]
      have hST0 : ST = 0 := Finset.sum_eq_zero hz
      rw [Finset.sum_congr rfl fun k hk => by rw [hz k hk], hST0, ← h0]
      simp
    · have hSTpos : 0 < ST := lt_of_lt_of_le hpos hxST
      have h := sum_negMulLog_le_of_antitone (m := n - i) (t := fun j => q (i - 1 + j))
        (fun j => hq0 _ (by omega))
        (fun a b hab => hanti _ _ (by have := Fin.le_iff_val_le_val.1 hab; omega) (by omega))
        (by rw [← e q]; exact hSTpos)
      simp only [Fin.val_zero, add_zero] at h
      rw [← e q, ← e (fun k => negMulLog (q k)), hcast] at h
      exact h
  have hsplitH : ∑ k ∈ range n, negMulLog (q k) =
      ∑ k ∈ range (i - 1), negMulLog (q k) + ∑ k ∈ Ico (i - 1) n, negMulLog (q k) :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  have hα : x ≤ SA / ((i : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  refine ⟨fun hnx => ?_, fun hxn => ?_⟩
  · -- the first case: move mass between `SA / (i - 1) ≥ x` and `(ST - x) / (n - i) ≤ c`
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hnx
    have hnx' : 1 ≤ (n : ℝ) * x := by rwa [div_le_iff₀ hn0, mul_comm] at hnx
    rcases hni.eq_or_lt with hni0 | hnipos
    · -- `i = n`: then `x = 1/n` and the entries before the `i`-th are `x` on average
      rw [← hni0] at hT ⊢
      have hiE : (i : ℝ) = n := by linarith
      have hix' : (i : ℝ) * x = 1 := by rw [hiE] at hix ⊢; linarith
      have hSA' : SA = ((i : ℝ) - 1) * x := by linarith
      have hα' : SA / ((i : ℝ) - 1) = x := by
        rw [hSA', mul_div_cancel_left₀ _ (by linarith)]
      rw [hα'] at hA
      simp only [zero_mul, add_zero] at hT ⊢
      rw [hsplitH]
      linarith
    · have hc0 : 0 ≤ (1 - i * x) / ((n : ℝ) - i) := div_nonneg (by linarith) hnipos.le
      have hcx : (1 - i * x) / ((n : ℝ) - i) ≤ x := by rw [div_le_iff₀ hnipos]; linarith
      have hβ0 : 0 ≤ (ST - x) / ((n : ℝ) - i) := div_nonneg (by linarith) hnipos.le
      have hβc : (ST - x) / ((n : ℝ) - i) ≤ (1 - i * x) / ((n : ℝ) - i) :=
        div_le_div_of_nonneg_right (by linarith) hnipos.le
      have h2 := two_blocks_le (k := (i : ℝ) - 1) (m := (n : ℝ) - i) (by linarith) hni hβ0 hβc
        hcx hα (by field_simp; linarith)
      rw [hsplitH]
      linarith
  · -- the second case: move mass between `SA / (i - 1) ≥ a` and `(ST - x) / (n - i) ≤ x`
    have hxn' : (n : ℝ) * x < 1 := by rwa [lt_div_iff₀ hn0, mul_comm] at hxn
    have hxa : x ≤ (1 - (n - i + 1) * x) / ((i : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have haα : (1 - (n - i + 1) * x) / ((i : ℝ) - 1) ≤ SA / ((i : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    rcases hni.eq_or_lt with hni0 | hnipos
    · rw [← hni0] at hT ⊢
      have hSTe : ST = x := by
        have : ST ≤ x := by
          have h := hSTx
          rw [← hni0] at h
          linarith
        linarith
      have hSAe : SA = 1 - (0 + 1) * x := by linarith
      rw [hSAe] at hA
      rw [hSTe, sub_self, zero_div] at hT
      simp only [zero_mul, add_zero] at hT
      rw [hsplitH]
      linarith
    · have hβ0 : 0 ≤ (ST - x) / ((n : ℝ) - i) := div_nonneg (by linarith) hnipos.le
      have hβx : (ST - x) / ((n : ℝ) - i) ≤ x := by rw [div_le_iff₀ hnipos]; linarith
      have h2 := two_blocks_le (k := (i : ℝ) - 1) (m := (n : ℝ) - i) (by linarith) hni hβ0 hβx
        hxa haα (by field_simp; linarith)
      rw [hsplitH]
      linarith

/-- The lower bound, for a ranked sequence `q` on `range n` with `x = q (i - 1)`: on `[0, x]`, where
the terms from the `i`-th on lie, `h` lies above its chord through `0` and `x`, and on
`[x, 1 - (i - 1) * x]`, where the first `i - 1` terms lie, above its chord through the endpoints. -/
private theorem lower_bound {q : ℕ → ℝ} {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hq0 : ∀ k < n, 0 ≤ q k) (hanti : ∀ k l, k ≤ l → l < n → q l ≤ q k)
    (hsum : ∑ k ∈ range n, q k = 1) :
    negMulLog (1 - ((i : ℝ) - 1) * q (i - 1)) + ((i : ℝ) - 1) * negMulLog (q (i - 1)) ≤
      ∑ k ∈ range n, negMulLog (q k) := by
  obtain ⟨hx0, hix, hSA, hxST, -, hsplit, hhead, htail, hle1⟩ :=
    ranked_facts hi hin hq0 hanti hsum
  set x := q (i - 1) with hx
  set SA := ∑ k ∈ range (i - 1), q k with hSAdef
  set ST := ∑ k ∈ Ico (i - 1) n, q k with hSTdef
  have hsplitH : ∑ k ∈ range n, negMulLog (q k) =
      ∑ k ∈ range (i - 1), negMulLog (q k) + ∑ k ∈ Ico (i - 1) n, negMulLog (q k) :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  rcases hx0.eq_or_lt with h0 | hpos
  · -- `x = 0`: the bound is `h 1 = 0`
    rw [← h0, mul_zero, sub_zero, negMulLog_one, negMulLog_zero, mul_zero, add_zero]
    exact Finset.sum_nonneg fun k hk =>
      negMulLog_nonneg (hq0 k (Finset.mem_range.1 hk)) (hle1 k (Finset.mem_range.1 hk))
  set z := 1 - ((i : ℝ) - 1) * x with hz
  have hxz : x ≤ z := by rw [hz]; linarith
  set s := (negMulLog z - negMulLog x) / (z - x) with hs
  have hzs : negMulLog z = negMulLog x + s * (z - x) := by
    rcases hxz.eq_or_lt with heq | hlt
    · rw [← heq, sub_self, mul_zero, add_zero]
    · rw [hs, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']; ring
  -- the entries from the `i`-th on lie in `[0, x]`, where `h` lies above its chord through `0`
  have htailb : ∀ k ∈ Ico (i - 1) n, -log x * q k ≤ negMulLog (q k) := fun k hk => by
    rw [Finset.mem_Ico] at hk
    obtain ⟨h0k, hkx⟩ := htail k hk.1 hk.2
    rw [negMulLog]
    rcases h0k.eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith [log_le_log h hkx]
  -- the first `i - 1` entries lie in `[x, z]`, where `h` lies above its chord through `x`, `z`
  have hheadb : ∀ k ∈ range (i - 1), negMulLog x + s * (q k - x) ≤ negMulLog (q k) :=
    fun k hk => by
    rw [Finset.mem_range] at hk
    obtain ⟨hxk, hkz⟩ := hhead k hk
    rcases hxk.eq_or_lt with h | h
    · rw [← h]; simp
    · have hzx : 0 < z - x := by linarith
      have hconv : ConvexOn ℝ (Set.Ici 0) fun y => -negMulLog y := concaveOn_negMulLog.neg
      have hsec : (-negMulLog (q k) - -negMulLog x) / (q k - x) ≤
          (-negMulLog z - -negMulLog x) / (z - x) :=
        hconv.secant_mono (a := x) (x := q k) (y := z) hx0 (show (0 : ℝ) ≤ q k by linarith)
          (show (0 : ℝ) ≤ z by linarith) h.ne' (sub_pos.1 hzx).ne' hkz
      rw [div_le_div_iff₀ (by linarith) hzx] at hsec
      rw [hs, div_mul_eq_mul_div, ← sub_nonneg]
      have : negMulLog (q k) - (negMulLog x + (negMulLog z - negMulLog x) * (q k - x) / (z - x)) =
          (negMulLog (q k) * (z - x) - negMulLog x * (z - x) -
            (negMulLog z - negMulLog x) * (q k - x)) / (z - x) := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hzx.le
  -- the slope of `h` on `[x, z]` is at most its slope `-log x` on `[0, x]`
  have hslope : (-log x - s) * (ST - x) ≥ 0 := by
    rcases hxz.eq_or_lt with heq | hlt
    · have : ST = x := by linarith
      rw [this, sub_self, mul_zero]
    · have h := concaveOn_negMulLog.slope_anti_adjacent (x := 0) (y := x) (z := z)
        (Set.mem_Ici.2 le_rfl)
        (show (0 : ℝ) ≤ z by linarith) hpos hlt
      have hxl' : negMulLog x / x = -log x := by rw [negMulLog]; field_simp
      rw [negMulLog_zero, sub_zero, sub_zero, hxl', ← hs] at h
      exact mul_nonneg (by linarith) (by linarith)
  have hA := Finset.sum_le_sum hheadb
  have hT := Finset.sum_le_sum htailb
  rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one] at hA
  rw [← Finset.mul_sum, ← hSTdef] at hT
  rw [← hSAdef] at hA
  have hxl : negMulLog x = -log x * x := by rw [negMulLog]; ring
  have key : (-log x - s) * (ST - x) =
      (s * (SA - ((i : ℝ) - 1) * x) + -log x * ST) - (negMulLog x + s * (z - x)) := by
    rw [hxl, hz, show SA = 1 - ST by linarith]; ring
  rw [hsplitH, hzs]
  linarith

/-- A sum over `range n` of a sequence equal to `a` before `i` and to `b` from `i` on. -/
private theorem sum_ite_lt (f : ℝ → ℝ) {n i : ℕ} (hin : i ≤ n) (a b : ℝ) :
    ∑ k ∈ range n, f (if k < i then a else b) = i * f a + ((n : ℝ) - i) * f b := by
  have h1 : ∑ k ∈ range i, f (if k < i then a else b) = ∑ k ∈ range i, f a :=
    Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_range.1 hk)]
  have h2 : ∑ k ∈ Ico i n, f (if k < i then a else b) = ∑ k ∈ Ico i n, f b :=
    Finset.sum_congr rfl fun k hk => by
      rw [ite_eq_right (by rw [Finset.mem_Ico] at hk; omega)]
  rw [← sum_range_add_sum_Ico _ hin, h1, h2]
  simp [Nat.cast_sub hin]

/-- A sum over `range n` of a sequence equal to `z` at `0`, to `a` from `1` to `i - 1` and to `b`
from `i` on. -/
private theorem sum_ite_zero_lt (f : ℝ → ℝ) {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (z a b : ℝ) :
    ∑ k ∈ range n, f (if k = 0 then z else if k < i then a else b) =
      f z + ((i : ℝ) - 1) * f a + ((n : ℝ) - i) * f b := by
  have h1 : ∑ k ∈ Ico 1 i, f (if k = 0 then z else if k < i then a else b) =
      ∑ k ∈ Ico 1 i, f a := Finset.sum_congr rfl fun k hk => by
    rw [Finset.mem_Ico] at hk
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have h2 : ∑ k ∈ Ico i n, f (if k = 0 then z else if k < i then a else b) =
      ∑ k ∈ Ico i n, f b := Finset.sum_congr rfl fun k hk => by
    rw [Finset.mem_Ico] at hk
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ n by omega), ← Finset.sum_Ico_consecutive _ hi hin,
    h1, h2, Finset.sum_range_one, ite_eq_left rfl]
  simp [Nat.cast_sub hin, Nat.cast_sub hi]
  ring

/-- `i * h (1 / i) = log i`. -/
private theorem mul_negMulLog_one_div {i : ℕ} (hi : 0 < i) :
    (i : ℝ) * negMulLog (1 / i) = log i := by
  have : (0 : ℝ) < i := by exact_mod_cast hi
  rw [negMulLog, one_div, log_inv]; field_simp

/-- The upper bound tends to `log i` as `x` tends to `1/i` from below. -/
private theorem upper_tendsto {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    Tendsto (fun x : ℝ => if 1 / (n : ℝ) ≤ x then
        (i : ℝ) * negMulLog x + ((n : ℝ) - i) * negMulLog ((1 - i * x) / (n - i))
      else ((i : ℝ) - 1) * negMulLog ((1 - (n - i + 1) * x) / (i - 1)) +
        ((n : ℝ) - i + 1) * negMulLog x)
      (𝓝[<] (1 / (i : ℝ))) (𝓝 (log i)) := by
  have hi0 : (0 : ℝ) < i := by
    have : (2 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hval := mul_negMulLog_one_div (show 0 < i by omega)
  rcases hin.lt_or_eq with hlt | heq
  · have hni : 1 / (n : ℝ) < 1 / i := one_div_lt_one_div_of_lt hi0 (by exact_mod_cast hlt)
    have hcont : Continuous fun x : ℝ =>
        (i : ℝ) * negMulLog x + ((n : ℝ) - i) * negMulLog ((1 - i * x) / (n - i)) := by
      fun_prop
    have hlim := (hcont.tendsto (1 / (i : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 / (i : ℝ))))
    have h1 : (i : ℝ) * negMulLog (1 / i) +
        ((n : ℝ) - i) * negMulLog ((1 - i * (1 / i)) / (n - i)) = log i := by
      rw [show (1 : ℝ) - i * (1 / i) = 0 by field_simp; ring, zero_div, negMulLog_zero,
        mul_zero, add_zero, hval]
    rw [h1] at hlim
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hni)] with x hx
    rw [ite_eq_left (le_of_lt hx)]
  · have hcont : Continuous fun x : ℝ =>
        ((i : ℝ) - 1) * negMulLog ((1 - (n - i + 1) * x) / (i - 1)) +
        ((n : ℝ) - i + 1) * negMulLog x := by
      fun_prop
    have hlim := (hcont.tendsto (1 / (i : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 / (i : ℝ))))
    have h1 : ((i : ℝ) - 1) * negMulLog ((1 - (n - i + 1) * (1 / i)) / (i - 1)) +
        ((n : ℝ) - i + 1) * negMulLog (1 / i) = log i := by
      have hi1 : (i : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ i := by exact_mod_cast hi
        linarith
      rw [← heq, show (1 - ((i : ℝ) - i + 1) * (1 / i)) / (i - 1) = 1 / i by field_simp; ring,
        ← hval]
      ring
    rw [h1] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [ite_eq_right (by rw [← heq]; exact not_le.2 hx)]

/-- The lower bound tends to `log i` as `x` tends to `1/i` from below. -/
private theorem lower_tendsto {i : ℕ} (hi : 2 ≤ i) :
    Tendsto (fun x : ℝ => negMulLog (1 - ((i : ℝ) - 1) * x) + ((i : ℝ) - 1) * negMulLog x)
      (𝓝[<] (1 / (i : ℝ))) (𝓝 (log i)) := by
  have hi0 : (0 : ℝ) < i := by
    have : (2 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hcont : Continuous fun x : ℝ =>
      negMulLog (1 - ((i : ℝ) - 1) * x) + ((i : ℝ) - 1) * negMulLog x := by
    fun_prop
  have hlim := (hcont.tendsto (1 / (i : ℝ))).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1 / (i : ℝ))))
  have h1 : negMulLog (1 - ((i : ℝ) - 1) * (1 / i)) + ((i : ℝ) - 1) * negMulLog (1 / i) =
      log i := by
    rw [show 1 - ((i : ℝ) - 1) * (1 / i) = 1 / i by field_simp; ring,
      ← mul_negMulLog_one_div (show 0 < i by omega)]
    ring
  rwa [h1] at hlim

/-- The range of the `i`-th largest entry `x` of a ranked vector `p : Fin n → ℝ` and the bounds on
its entropy, read on the sequence that extends `p` by `0`. -/
private theorem ranked_bounds {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    ∀ x : ℝ, ∀ p : Fin n → ℝ, (∀ j, 0 ≤ p j) → Antitone p → ∑ j, p j = 1 →
      p ⟨i - 1, by omega⟩ = x →
      0 ≤ x ∧ x ≤ 1 / i ∧
        negMulLog (1 - (i - 1) * x) + (i - 1) * negMulLog x ≤ ∑ j, negMulLog (p j) ∧
        ∑ j, negMulLog (p j) ≤
          if 1 / (n : ℝ) ≤ x then i * negMulLog x + (n - i) * negMulLog ((1 - i * x) / (n - i))
          else (i - 1) * negMulLog ((1 - (n - i + 1) * x) / (i - 1)) +
            (n - i + 1) * negMulLog x := by
  intro x p hp hanti hsum hpx
  have hi0 : (0 : ℝ) < i := by
    have : (2 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  set q : ℕ → ℝ := fun k => if h : k < n then p ⟨k, h⟩ else 0 with hqdef
  have hqk : ∀ k (hk : k < n), q k = p ⟨k, hk⟩ := fun k hk => by simp [hqdef, hk]
  have hq0 : ∀ k < n, 0 ≤ q k := fun k hk => by rw [hqk k hk]; exact hp _
  have hqanti : ∀ k l, k ≤ l → l < n → q l ≤ q k := fun k l hkl hl => by
    rw [hqk l hl, hqk k (lt_of_le_of_lt hkl hl)]
    exact hanti (Fin.mk_le_mk.2 hkl)
  have hfin : ∀ f : ℝ → ℝ, ∑ j, f (p j) = ∑ k ∈ range n, f (q k) := fun f => sum_fin_eq p f
  have hqsum : ∑ k ∈ range n, q k = 1 := by
    have h := hfin id
    simp only [id] at h
    rw [← h, hsum]
  have hqx : q (i - 1) = x := (hqk _ (by omega)).trans hpx
  obtain ⟨hx0, hix, -⟩ := ranked_facts hi hin hq0 hqanti hqsum
  have hlow := lower_bound hi hin hq0 hqanti hqsum
  obtain ⟨hup1, hup2⟩ := upper_bounds hi hin hq0 hqanti hqsum
  rw [hqx] at hx0 hix hlow hup1 hup2
  rw [hfin negMulLog]
  refine ⟨hx0, by rw [le_div_iff₀ hi0, mul_comm]; exact hix, hlow, ?_⟩
  split_ifs with h
  · exact hup1 h
  · exact hup2 (not_le.1 h)

/-- **Shannon entropy bounds given the i-th largest abundance.** Let $2 \le i \le n$. A ranked
frequency vector of length $n$ is a vector $p = (p_0, \dots, p_{n-1})$ of reals, indexed from $0$,
with $p_0 \ge p_1 \ge \dots \ge p_{n-1} \ge 0$ and $\sum_j p_j = 1$; its $i$-th largest entry is
$p_{i-1}$. Its Shannon entropy is $H(p) = \sum_j h(p_j)$, where $h(x) = -x \cdot \log x$,
$h(0) = 0$ and $\log$ is the natural logarithm. For real $x$ put

$$H_{\max}(x, n) = \begin{cases}
i \cdot h(x) + (n - i) \cdot h\!\left(\dfrac{1 - i \cdot x}{n - i}\right), & x \ge 1/n, \\
(i - 1) \cdot h\!\left(\dfrac{1 - (n - i + 1) \cdot x}{i - 1}\right) + (n - i + 1) \cdot h(x),
& x < 1/n,
\end{cases}$$

$$H_{\min}(x) = h\bigl(1 - (i - 1) \cdot x\bigr) + (i - 1) \cdot h(x),$$

where for $i = n$ the term $(n - i) \cdot h\bigl((1 - i \cdot x)/(n - i)\bigr)$ is $0$, as its
factor $n - i$ is $0$ (Lean also reads $(1 - i \cdot x)/0$ as $0$); for $i = n$ the first case
meets $[0, 1/i]$ only at $x = 1/n$.

1. Every ranked frequency vector $p$ of length $n$ with $p_{i-1} = x$ satisfies $0 \le x \le 1/i$
   and $H_{\min}(x) \le H(p) \le H_{\max}(x, n)$.
2. For $1/n \le x \le 1/i$, the vector $p'$ of length $n$ with $p'_j = x$ for $j < i$ and
   $p'_j = (1 - i \cdot x)/(n - i)$ for $i \le j < n$ (no such $j$ when $i = n$) is a ranked
   frequency vector with $p'_{i-1} = x$ and
   $H(p') = i \cdot h(x) + (n - i) \cdot h\bigl((1 - i \cdot x)/(n - i)\bigr)$.
3. For $0 \le x < 1/n$, the vector $p'$ of length $n$ with
   $p'_j = (1 - (n - i + 1) \cdot x)/(i - 1)$ for $j < i - 1$ and $p'_j = x$ for $i - 1 \le j < n$
   is a ranked frequency vector with $p'_{i-1} = x$ and
   $H(p') = (i - 1) \cdot h\bigl((1 - (n - i + 1) \cdot x)/(i - 1)\bigr) + (n - i + 1) \cdot h(x)$.
4. For $0 \le x \le 1/i$, the vector $p''$ of length $n$ with $p''_0 = 1 - (i - 1) \cdot x$,
   $p''_j = x$ for $1 \le j < i$ and $p''_j = 0$ for $i \le j < n$ is a ranked frequency vector
   with $p''_{i-1} = x$ and $H(p'') = H_{\min}(x)$.
5. $H_{\max}(x, n)$ and $H_{\min}(x)$ both tend to $\log i$ as $x$ tends to $1/i$ from below.
6. For every $\varepsilon > 0$ there is $\delta > 0$ such that every ranked frequency vector $p$ of
   length $n$ with $p_{i-1} > 1/i - \delta$ satisfies $\lvert H(p) - \log i \rvert < \varepsilon$:
   as the $i$-th largest entry tends to $1/i$, the entropy is forced to $\log i$, and for $i = 2$,
   as $p_1$ tends to $1/2$, to $\log 2$.

So, for every $x \in [0, 1/i]$, $H_{\max}(x, n)$ and $H_{\min}(x)$ are the largest and the
smallest entropy of a ranked frequency vector of length $n$ whose $i$-th largest entry is $x$.

M. L. Morrison and N. A. Rosenberg, *Mathematical bounds on Shannon entropy given the abundance
of the ith most abundant taxon*, J. Math. Biol. 87 (2023), article 76, index entries from $1$, so
that their $p_i$ is $p_{i-1}$ here. They state the upper bound in 1 with the vectors of 2 and 3
as Theorem 3 (Equation (4)) and the lower bound in 1 with the vector of 4 as Theorem 4
(Equation (5)), both proved in Appendix A; Proposition B.4 gives the common value $\log i$ of
the two bounds at $x = 1/i$, and the discussion of Figure 2 says that as $p_2$ increases toward
$1/2$ the entropy becomes tightly constrained, both bounds approaching $\log 2$. -/
theorem entropy_bounds_of_ith_largest_entry (n i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) :
    (∀ x : ℝ, ∀ p : Fin n → ℝ, (∀ j, 0 ≤ p j) → Antitone p → ∑ j, p j = 1 →
      p ⟨i - 1, by omega⟩ = x →
      0 ≤ x ∧ x ≤ 1 / i ∧
        negMulLog (1 - (i - 1) * x) + (i - 1) * negMulLog x ≤ ∑ j, negMulLog (p j) ∧
        ∑ j, negMulLog (p j) ≤
          if 1 / (n : ℝ) ≤ x then i * negMulLog x + (n - i) * negMulLog ((1 - i * x) / (n - i))
          else (i - 1) * negMulLog ((1 - (n - i + 1) * x) / (i - 1)) +
            (n - i + 1) * negMulLog x) ∧
    (∀ x : ℝ, 1 / (n : ℝ) ≤ x → x ≤ 1 / i → ∀ u : Fin n → ℝ,
      (∀ j, u j = if (j : ℕ) < i then x else (1 - i * x) / (n - i)) →
      (∀ j, 0 ≤ u j) ∧ Antitone u ∧ ∑ j, u j = 1 ∧ u ⟨i - 1, by omega⟩ = x ∧
        ∑ j, negMulLog (u j) = i * negMulLog x + (n - i) * negMulLog ((1 - i * x) / (n - i))) ∧
    (∀ x : ℝ, 0 ≤ x → x < 1 / (n : ℝ) → ∀ u : Fin n → ℝ,
      (∀ j, u j = if (j : ℕ) < i - 1 then (1 - (n - i + 1) * x) / (i - 1) else x) →
      (∀ j, 0 ≤ u j) ∧ Antitone u ∧ ∑ j, u j = 1 ∧ u ⟨i - 1, by omega⟩ = x ∧
        ∑ j, negMulLog (u j) =
          (i - 1) * negMulLog ((1 - (n - i + 1) * x) / (i - 1)) + (n - i + 1) * negMulLog x) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 / i → ∀ v : Fin n → ℝ,
      (∀ j, v j = if (j : ℕ) = 0 then 1 - (i - 1) * x else if (j : ℕ) < i then x else 0) →
      (∀ j, 0 ≤ v j) ∧ Antitone v ∧ ∑ j, v j = 1 ∧ v ⟨i - 1, by omega⟩ = x ∧
        ∑ j, negMulLog (v j) = negMulLog (1 - (i - 1) * x) + (i - 1) * negMulLog x) ∧
    Tendsto (fun x : ℝ => if 1 / (n : ℝ) ≤ x then
        i * negMulLog x + (n - i) * negMulLog ((1 - i * x) / (n - i))
      else (i - 1) * negMulLog ((1 - (n - i + 1) * x) / (i - 1)) + (n - i + 1) * negMulLog x)
      (𝓝[<] (1 / (i : ℝ))) (𝓝 (log i)) ∧
    Tendsto (fun x : ℝ => negMulLog (1 - (i - 1) * x) + (i - 1) * negMulLog x)
      (𝓝[<] (1 / (i : ℝ))) (𝓝 (log i)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ p : Fin n → ℝ, (∀ j, 0 ≤ p j) → Antitone p → ∑ j, p j = 1 →
      1 / (i : ℝ) - δ < p ⟨i - 1, by omega⟩ → |∑ j, negMulLog (p j) - log i| < ε) := by
  have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hi0 : (0 : ℝ) < i := by linarith
  have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hn0 : (0 : ℝ) < n := by linarith
  have hni : (0 : ℝ) ≤ (n : ℝ) - i := by linarith
  -- the sums of the extremal vectors, read on `range n`
  have hsum2 : ∀ f : ℝ → ℝ, ∀ a b : ℝ, ∀ c : ℕ, c ≤ n → ∀ u : Fin n → ℝ,
      (∀ j, u j = if (j : ℕ) < c then a else b) →
      ∑ j, f (u j) = c * f a + ((n : ℝ) - c) * f b := fun f a b c hc u hu => by
    rw [← sum_ite_lt f hc a b, ← Fin.sum_univ_eq_sum_range (fun k => f (if k < c then a else b))]
    exact Finset.sum_congr rfl fun j _ => by rw [hu j]
  have hup := upper_tendsto hi hin
  have hlo := lower_tendsto hi
  refine ⟨ranked_bounds hi hin, ?_, ?_, ?_, hup, hlo, ?_⟩
  · -- the maximizing vector when `1/n ≤ x`
    intro x hnx hxi u hu
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hnx
    have hix : (i : ℝ) * x ≤ 1 := by rwa [le_div_iff₀ hi0, mul_comm] at hxi
    have hnx' : 1 ≤ (n : ℝ) * x := by rwa [div_le_iff₀ hn0, mul_comm] at hnx
    have hc0 : 0 ≤ (1 - i * x) / ((n : ℝ) - i) := div_nonneg (by linarith) hni
    have hcx : (1 - i * x) / ((n : ℝ) - i) ≤ x := by
      rcases hni.eq_or_lt with h | h
      · rw [← h, div_zero]; exact hxpos.le
      · rw [div_le_iff₀ h]; nlinarith
    refine ⟨fun j => ?_, fun j k hjk => ?_, ?_, ?_, ?_⟩
    · rw [hu]; split_ifs
      · exact hxpos.le
      · exact hc0
    · have hjk' := Fin.le_iff_val_le_val.1 hjk
      rw [hu, hu]
      split_ifs <;> first | exact le_rfl | exact hcx | omega
    · have h := hsum2 id x ((1 - i * x) / ((n : ℝ) - i)) i hin u hu
      simp only [id] at h
      rw [h]
      rcases hni.eq_or_lt with h' | h'
      · rw [← h', zero_mul, add_zero]
        have hiE : (i : ℝ) = n := by linarith
        rw [hiE] at hix ⊢
        linarith
      · field_simp; ring
    · rw [hu]; exact ite_eq_left (show i - 1 < i by omega)
    · exact hsum2 negMulLog x _ i hin u hu
  · -- the maximizing vector when `x < 1/n`
    intro x hx0 hxn u hu
    have hxn' : (n : ℝ) * x < 1 := by rwa [lt_div_iff₀ hn0, mul_comm] at hxn
    have hi1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
    have hxa : x ≤ (1 - (n - i + 1) * x) / ((i : ℝ) - 1) := by
      rw [le_div_iff₀ hi1]; nlinarith
    have hcast : (((i - 1 : ℕ) : ℝ)) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    refine ⟨fun j => ?_, fun j k hjk => ?_, ?_, ?_, ?_⟩
    · rw [hu]; split_ifs
      · exact hx0.trans hxa
      · exact hx0
    · have hjk' := Fin.le_iff_val_le_val.1 hjk
      rw [hu, hu]
      split_ifs <;> first | exact le_rfl | exact hxa | omega
    · have h := hsum2 id ((1 - (n - i + 1) * x) / ((i : ℝ) - 1)) x (i - 1) (by omega) u hu
      simp only [id] at h
      rw [h, hcast]
      field_simp; ring
    · rw [hu]; exact ite_eq_right (show ¬ i - 1 < i - 1 by omega)
    · rw [hsum2 negMulLog _ x (i - 1) (by omega) u hu, hcast]; ring
  · -- the minimizing vector
    intro x hx0 hxi v hv
    have hix : (i : ℝ) * x ≤ 1 := by rwa [le_div_iff₀ hi0, mul_comm] at hxi
    have hsum3 : ∀ f : ℝ → ℝ, ∑ j, f (v j) =
        f (1 - (i - 1) * x) + ((i : ℝ) - 1) * f x + ((n : ℝ) - i) * f 0 := fun f => by
      rw [← sum_ite_zero_lt f (by omega) hin, ← Fin.sum_univ_eq_sum_range
        (fun k => f (if k = 0 then 1 - ((i : ℝ) - 1) * x else if k < i then x else 0))]
      exact Finset.sum_congr rfl fun j _ => by rw [hv j]
    refine ⟨fun j => ?_, fun j k hjk => ?_, ?_, ?_, ?_⟩
    · rw [hv]; split_ifs
      · linarith
      · exact hx0
      · exact le_rfl
    · have hjk' := Fin.le_iff_val_le_val.1 hjk
      rw [hv, hv]
      split_ifs <;> first | exact le_rfl | linarith | omega
    · have h := hsum3 id
      simp only [id] at h
      rw [h]; ring
    · rw [hv]
      exact (ite_eq_right (show ¬ i - 1 = 0 by omega)).trans (ite_eq_left (show i - 1 < i by omega))
    · rw [hsum3 negMulLog, negMulLog_zero, mul_zero, add_zero]
  · -- the entropy is forced to `log i`
    intro ε hε
    have hev := (hup.eventually (Metric.ball_mem_nhds _ hε)).and
      (hlo.eventually (Metric.ball_mem_nhds _ hε))
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    refine ⟨1 / i - l, by simp only [Set.mem_Iio] at hl; linarith, fun p hp hanti hsum hpx => ?_⟩
    obtain ⟨hx0, hxi, hlow, hupp⟩ := ranked_bounds hi hin _ p hp hanti hsum rfl
    rcases hxi.lt_or_eq with hlt | heq
    · obtain ⟨h1, h2⟩ := hsub ⟨by linarith, hlt⟩
      simp only [Real.dist_eq] at h1 h2
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [heq] at hlow hupp
      rw [ite_eq_left (one_div_le_one_div_of_le hi0 hin')] at hupp
      have hval := mul_negMulLog_one_div (show 0 < i by omega)
      have e1 : (1 : ℝ) - i * (1 / i) = 0 := by field_simp; ring
      have e2 : (1 : ℝ) - (i - 1) * (1 / i) = 1 / i := by field_simp; ring
      rw [e1, zero_div, negMulLog_zero, mul_zero, add_zero, hval] at hupp
      rw [e2, show negMulLog (1 / (i : ℝ)) + ((i : ℝ) - 1) * negMulLog (1 / i) =
        (i : ℝ) * negMulLog (1 / i) by ring, hval] at hlow
      rw [show ∑ j, negMulLog (p j) = log i by linarith, sub_self, abs_zero]
      exact hε

end MathlibExt.InformationTheory.RankedEntropyBounds
