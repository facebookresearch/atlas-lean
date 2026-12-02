/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.ZMod.Basic

/-!
# Farey staircases and harmonic blocks

The Farey staircase averages the lower rational approximations of a real number.
Harmonic blocks in its zoomed form can be compared with the integral of the reciprocal.
This comparison gives logarithmic limits for the zoom and the rescaled staircase increment.
The dilation derivative of a differentiable function at `x` is `x * f' - f x`.

## References

* David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
  (2024), Article A37, pp. 1–18. Equations (2) and (4) define the staircases; the zoom limit is
  Theorem 1 (Section 3.1, Equation (13) in the proof), using the harmonic comparison in Lemma 9.
  Proposition 7 and Theorem 4 give the increment formulas, and Proposition 12 gives the
  dilation derivative. The rational zoom limit is Theorem 3 (p. 5), proved in Section 3.2
  (pp. 12–14, Equations (14)–(23)).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Farey staircase.** For a natural number $n$ and a real number $x$, the Farey staircase of
order $n$ is $A_n(x) = \frac{1}{n} \sum_{k=1}^{n} \lfloor kx \rfloor / k$, the average of the
first $n$ lower rational approximations $\lfloor kx \rfloor / k$ of $x$. For $n = 0$ the sum is
empty and $A_0(x) = 0$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Section 1, equation (2). -/
public noncomputable def fareyStaircase (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (⌊(k : ℝ) * x⌋ : ℝ) / k

/-- **The Farey staircase of order zero vanishes.** For every real number $x$, the Farey staircase
$A_0$ of order $0$ satisfies $A_0(x) = 0$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Section 1, equation (2). -/
public theorem fareyStaircase_zero (x : ℝ) : fareyStaircase 0 x = 0 := by
  simp [fareyStaircase]

/-- **The Farey staircase of order one is the floor function.** For every real number $x$, the
Farey staircase $A_1$ of order $1$ satisfies $A_1(x) = \lfloor x \rfloor$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Section 1, equation (2). -/
public theorem fareyStaircase_one (x : ℝ) : fareyStaircase 1 x = ⌊x⌋ := by
  simp [fareyStaircase]

/-- **Recursion between consecutive Farey staircases.** Let $n \ge 2$ be a natural number and $x$
a real number, write $A_m$ for the Farey staircase of order $m$, and let
$D_n(x) = A_n(x) - A_{n-1}(x)$. Then
$D_n(x) = \frac{1}{n} \left( \lfloor nx \rfloor / n - A_{n-1}(x) \right)$ and
$D_n(x) = \frac{1}{n-1} \left( \lfloor nx \rfloor / n - A_n(x) \right)$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Proposition 7 (`integers-2024-A37-prop-7`). -/
public theorem fareyStaircase_sub_eq {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    fareyStaircase n x - fareyStaircase (n - 1) x =
        (n : ℝ)⁻¹ * (⌊(n : ℝ) * x⌋ / n - fareyStaircase (n - 1) x) ∧
      fareyStaircase n x - fareyStaircase (n - 1) x =
        ((n : ℝ) - 1)⁻¹ * (⌊(n : ℝ) * x⌋ / n - fareyStaircase n x) := by
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpred : (n : ℝ) - 1 ≠ 0 := by linarith
  have hsum : n * fareyStaircase n x =
      ((n : ℝ) - 1) * fareyStaircase (n - 1) x + ⌊(n : ℝ) * x⌋ / n := by
    simp only [fareyStaircase, Nat.cast_sub hn₁, Nat.cast_one, ← mul_assoc,
      mul_inv_cancel₀ hn₀, mul_inv_cancel₀ hpred, one_mul]
    simpa only [Nat.sub_add_cancel hn₁] using
      Finset.sum_Icc_succ_top (a := 1) (b := n - 1) (by omega)
        (fun k => (⌊(k : ℝ) * x⌋ : ℝ) / k)
  rw [eq_inv_mul_iff_mul_eq₀ hn₀, eq_inv_mul_iff_mul_eq₀ hpred]
  constructor <;> linear_combination hsum

/-- **Zoomed Farey staircase.** For a natural number $n$ and a real number $x$, the zoomed Farey
staircase of order $n$ is $B_0(x) = 0$ for $n = 0$ and $B_n(x) = n A_n(x/n)$ for $n \ge 1$, where
$A_n$ is the Farey staircase of order $n$. For $n \ge 1$ this equals
$\sum_{k=1}^{n} \lfloor (k/n) x \rfloor / k$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Section 1.1, equation (4). -/
public noncomputable def fareyZoom (n : ℕ) (x : ℝ) : ℝ :=
  n * fareyStaircase n (x / n)

/-- **The zoomed Farey staircase of order zero vanishes.** For every real number $x$,
$B_0(x) = 0$. -/
public theorem fareyZoom_zero (x : ℝ) : fareyZoom 0 x = 0 := by
  simp [fareyZoom]

/-- **The zoomed Farey staircase as a sum.** For every natural number $n \ge 1$ and every real
number $x$, the zoomed Farey staircase $B_n$ of order $n$ satisfies
$B_n(x) = \sum_{k=1}^{n} \lfloor (k/n) x \rfloor / k$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Section 1.1, equation (4). -/
public theorem fareyZoom_eq_sum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    fareyZoom n x = ∑ k ∈ Finset.Icc 1 n, (⌊(k : ℝ) / n * x⌋ : ℝ) / k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [fareyZoom, fareyStaircase, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]

/-- **The zoomed Farey staircase of order one is the floor function.** For every real number $x$,
the zoomed Farey staircase $B_1$ of order $1$ satisfies $B_1(x) = \lfloor x \rfloor$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Section 1.1, equation (4). -/
public theorem fareyZoom_one (x : ℝ) : fareyZoom 1 x = ⌊x⌋ := by
  simp [fareyZoom, fareyStaircase_one]

/-- **Harmonic blocks versus the logarithmic integral.** Let $(a_n)$ and $(b_n)$ be sequences of
natural numbers with $a_n \le b_n$ for every $n$ and $a_n \to \infty$. Then
$\sum_{k=a_n}^{b_n} 1/k - \int_{a_n}^{b_n} dt/t \to 0$ as $n \to \infty$.

In particular, if either $\sum_{k=a_n}^{b_n} 1/k$ or $\int_{a_n}^{b_n} dt/t$ converges, then so does
the other, with the same limit. Positivity of $a_n$ and $b_n$ and $b_n \to \infty$ need not be
assumed: they follow from the hypotheses (positivity for all large $n$).

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Lemma 9 (`integers-2024-A37-lem-9`). -/
public theorem tendsto_harmonic_block_sub_integral {a b : ℕ → ℕ} (hab : ∀ n, a n ≤ b n)
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n => ∑ k ∈ Finset.Icc (a n) (b n), (1 / k : ℝ) - ∫ t in (a n : ℝ)..(b n), t⁻¹)
      Filter.atTop (nhds 0) := by
  simp only [one_div]
  have hmono : ∀ᶠ n in Filter.atTop,
      AntitoneOn (fun x : ℝ => x⁻¹) (Set.Icc (a n : ℝ) (b n)) := by
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    exact antitoneOn_inv_pos.mono fun x hx => lt_of_lt_of_le (by exact_mod_cast hn) hx.1
  have hb := Filter.tendsto_atTop_mono hab ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hb).inv_tendsto_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ha).inv_tendsto_atTop
  · filter_upwards [hmono] with n hn
    change (b n : ℝ)⁻¹ ≤ _
    rw [le_sub_iff_add_le, ← Finset.add_sum_Ico_eq_sum_Icc (hab n)]
    exact add_le_add_right (hn.integral_le_sum_Ico (hab n)) _
  · filter_upwards [hmono] with n hn
    change _ ≤ (a n : ℝ)⁻¹
    rw [sub_le_iff_le_add, ← Finset.add_sum_Ioc_eq_sum_Icc (hab n)]
    apply add_le_add_right
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add']
    exact hn.sum_le_integral_Ico (hab n)

namespace tendsto_sq_mul_fareyStaircase_sub

open Finset Filter

-- Count the levels crossed by each floor, then sum first over the levels.
private theorem zoom_eq_sum_blocks {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    fareyZoom n x = ∑ j ∈ Icc 1 ⌊x⌋₊, ∑ k ∈ Icc ⌈(j : ℝ) / x * n⌉₊ n, (1 / k : ℝ) := by
  classical
  have hn' : (0 : ℝ) < n := by positivity
  rw [fareyZoom_eq_sum hn]
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 ⌊x⌋₊,
          if (j : ℝ) ≤ k / (n : ℝ) * x then 1 / (k : ℝ) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      let y := (k : ℝ) / n * x
      have hy : 0 ≤ y := mul_nonneg (by positivity) hx
      have hyx : y ≤ x := mul_le_of_le_one_left hx <|
        (div_le_one hn').mpr (by exact_mod_cast (mem_Icc.mp hk).2)
      have levels : (Icc 1 ⌊x⌋₊).filter (fun j : ℕ => (j : ℝ) ≤ y) = Icc 1 ⌊y⌋₊ := by
        ext j
        simp only [mem_filter, mem_Icc, ← Nat.le_floor_iff hy]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Nat.floor_mono hyx)⟩, h.2⟩⟩
      change (⌊y⌋ : ℝ) / k = ∑ j ∈ Icc 1 ⌊x⌋₊, if (j : ℝ) ≤ y then 1 / (k : ℝ) else 0
      rw [← sum_filter, levels]
      simp [← natCast_floor_eq_intCast_floor hy, nsmul_eq_mul, div_eq_mul_inv]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hj' : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
      have hx' := hj'.trans_le ((Nat.le_floor_iff hx).mp (mem_Icc.mp hj).2)
      have ha : 0 < ⌈(j : ℝ) / x * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_Icc, Nat.ceil_le]
      rw [← div_le_iff₀ hx', le_div_iff₀ hn']
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h => ⟨⟨ha.trans_le (Nat.ceil_le.mpr h.1), h.2⟩, h.1⟩

-- A harmonic block with asymptotic endpoint ratio r has logarithmic limit.
private theorem tendsto_block_of_ratio {a b : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hab : ∀ᶠ n in atTop, a n ≤ b n) (ha : Tendsto a atTop atTop)
    (hratio : Tendsto (fun n => (a n : ℝ) / b n) atTop (nhds r)) :
    Tendsto (fun n => ∑ k ∈ Icc (a n) (b n), (1 / k : ℝ)) atTop (nhds (Real.log r⁻¹)) := by
  let b' n := max (a n) (b n)
  have hratio' : Tendsto (fun n => (a n : ℝ) / b' n) atTop (nhds r) := by
    apply hratio.congr'
    filter_upwards [hab] with n hn
    simp [b', hn]
  have hint : Tendsto (fun n => ∫ t in (a n : ℝ)..(b' n : ℝ), t⁻¹) atTop
      (nhds (Real.log r⁻¹)) := by
    apply ((hratio'.inv₀ hr.ne').log (inv_ne_zero hr.ne')).congr'
    filter_upwards [ha.eventually_gt_atTop 0] with n hpos
    have hb : 0 < b' n := hpos.trans_le (le_max_left _ _)
    simp [integral_inv_of_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hb), inv_div]
  have h := (tendsto_harmonic_block_sub_integral (b := b') (fun _ => le_max_left _ _) ha).add hint
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hab] with n hn
  simp [b', hn]

-- A block starting at a fixed positive fraction of its upper endpoint has a logarithmic limit.
private theorem tendsto_block {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ Icc ⌈r * n⌉₊ n, (1 / k : ℝ)) atTop (nhds (Real.log r⁻¹)) := by
  have ha : Tendsto (fun n : ℕ => ⌈r * n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop)
  apply tendsto_block_of_ratio hr _ ha
    ((tendsto_nat_ceil_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop)
  exact Eventually.of_forall fun n => Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hr₁)

-- Rounding an affine function and shifting the rounded value do not change its linear rate.
private theorem tendsto_normalized_rounding (f : ℝ → ℕ)
    (hf : Tendsto (fun t : ℝ => (f t : ℝ) / t) atTop (nhds 1))
    {c : ℝ} (hc : 0 < c) (d : ℝ) (e : ℕ) :
    Tendsto (fun n : ℕ => ((f (c * n + d) + e : ℕ) : ℝ) / n) atTop (nhds c) := by
  let t (n : ℕ) := c * n + d
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right _ d (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
  have hlin : Tendsto (fun n : ℕ => t n / n) atTop (nhds c) := by
    have h := tendsto_const_nhds (x := c) |>.add (tendsto_const_div_atTop_nhds_zero_nat (C := d))
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [t, add_div, hn']
  have h := ((hf.comp ht).mul hlin).add (tendsto_const_div_atTop_nhds_zero_nat (C := (e : ℝ)))
  rw [one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hn.ne', Nat.cast_add, add_div]

-- The same limit applies to a block whose two endpoints grow at positive linear rates.
private theorem tendsto_block_of_rates {a b : ℕ → ℕ} {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (ha : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds A))
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / n) atTop (nhds B)) :
    Tendsto (fun n => ∑ k ∈ Icc (a n) (b n), (1 / k : ℝ)) atTop (nhds (Real.log (B / A))) := by
  have hB := hA.trans hAB
  have hab : ∀ᶠ n in atTop, a n ≤ b n := by
    filter_upwards [ha.eventually_lt hb hAB, eventually_gt_atTop (0 : ℕ)] with n hn hpos
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)).1 hn).le
  have ha' : Tendsto a atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).1
    apply (ha.pos_mul_atTop hA tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hratio : Tendsto (fun n : ℕ => (a n : ℝ) / b n) atTop (nhds (A / B)) := by
    apply (ha.div hb hB.ne').congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_div_div_cancel_right₀ (by positivity) _ _
  simpa only [inv_div] using tendsto_block_of_ratio (div_pos hA hB) hab ha' hratio

-- Reindex the crossed levels j by their offsets q*j-r from the baseline numerator.
private theorem card_crossed_levels {q r : ℕ} (hq : 0 < q) (hr : r < q) {y B : ℝ}
    (hy : 0 ≤ y) (hyB : (q : ℝ) * y ≤ B) :
    ((Icc 1 ⌊B⌋₊).filter fun l : ℕ => (l : ℝ) ≤ q * y ∧ q ∣ l + r).card =
      ⌊y + (r : ℝ) / q⌋₊ := by
  have hq' : (0 : ℝ) < q := by positivity
  have hB : 0 ≤ B := (by positivity : 0 ≤ (q : ℝ) * y).trans hyB
  have hY : 0 ≤ y + (r : ℝ) / q := by positivity
  have hlt (j : ℕ) (hj : 1 ≤ j) : r < q * j := hr.trans_le (Nat.le_mul_of_pos_right _ hj)
  have hcross (j : ℕ) (hj : 1 ≤ j) :
      ((q * j - r : ℕ) : ℝ) ≤ q * y ↔ j ≤ ⌊y + (r : ℝ) / q⌋₊ := by
    rw [Nat.cast_sub (hlt j hj).le, Nat.cast_mul, Nat.le_floor_iff hY,
      add_comm y, ← sub_le_iff_le_add, le_div_iff₀ hq']
    constructor <;> intro h <;> nlinarith
  have hcard : (Icc 1 ⌊y + (r : ℝ) / q⌋₊).card = ⌊y + (r : ℝ) / q⌋₊ := by simp
  rw [← hcard]
  symm
  refine card_bij (fun j _ => q * j - r) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have h := (hcross j hj₁).2 hj₂
    have hjr := hlt j hj₁
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hB).2 (h.trans hyB)⟩,
      h, ?_⟩
    rw [Nat.sub_add_cancel (hlt j hj₁).le]
    exact dvd_mul_right q j
  · intro i hi j hj he
    apply Nat.mul_left_cancel hq
    calc
      q * i = (q * i - r) + r := (Nat.sub_add_cancel (hlt i (mem_Icc.mp hi).1).le).symm
      _ = (q * j - r) + r := congrArg (· + r) he
      _ = q * j := Nat.sub_add_cancel (hlt j (mem_Icc.mp hj).1).le
  · intro l hl
    obtain ⟨hl₀, hl₁, j, hj⟩ := mem_filter.mp hl
    have h : 1 ≤ j := by
      by_contra! h
      have hj₀ : j = 0 := by omega
      have := (mem_Icc.mp hl₀).1
      simp [hj₀] at hj
      omega
    have he : q * j - r = l := by omega
    exact ⟨j, mem_Icc.mpr ⟨h, (hcross j h).1 (he ▸ hl₁)⟩, he⟩

-- Expand the increment, remove the integral part of kp/q and interchange the two sums.
private theorem zoom_sub_eq_crossed_levels {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (p n : ℕ) :
    fareyZoom n (x + (p : ℝ) / q * n) - fareyZoom n ((p : ℝ) / q * n) =
      ∑ l ∈ Icc 1 ⌊(q : ℝ) * x⌋₊, ∑ k ∈ (Icc 1 n).filter
        (fun k : ℕ => (l : ℝ) ≤ q * ((k : ℝ) / n * x) ∧ ((k * p + l : ℕ) : ZMod q) = 0),
        (1 / k : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [fareyZoom_zero]
  have hn₀ : (0 : ℝ) < n := by positivity
  have hq₀ : (0 : ℝ) < q := by positivity
  rw [fareyZoom_eq_sum (by omega : 1 ≤ n), fareyZoom_eq_sum (by omega : 1 ≤ n), ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 ⌊(q : ℝ) * x⌋₊,
        if (l : ℝ) ≤ q * ((k : ℝ) / n * x) ∧ ((k * p + l : ℕ) : ZMod q) = 0
        then (1 / k : ℝ) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      let y := (k : ℝ) / n * x
      let r := k * p % q
      let d := k * p / q
      have hr : r < q := Nat.mod_lt _ hq
      have hy : 0 ≤ y := by positivity
      have hyx : y ≤ x := mul_le_of_le_one_left hx
        ((div_le_one hn₀).2 (by exact_mod_cast (mem_Icc.mp hk).2))
      have hqr : k * p = q * d + r := (Nat.mod_add_div (k * p) q).symm.trans (add_comm _ _)
      have hdiv : (k : ℝ) * ((p : ℝ) / q) = (d : ℝ) + (r : ℝ) / q := by
        have hqr' : (k : ℝ) * p = (q : ℝ) * d + r := by exact_mod_cast hqr
        field_simp
        linarith
      have hbase : (k : ℝ) / n * ((p : ℝ) / q * n) = (d : ℝ) + (r : ℝ) / q := by
        rw [← hdiv]
        field_simp
      have hshift : (k : ℝ) / n * (x + (p : ℝ) / q * n) = y + (r : ℝ) / q + (d : ℝ) := by
        rw [mul_add, hbase]
        dsimp only [y]
        ring
      have hsmall : ⌊(r : ℝ) / q⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨by positivity, (div_lt_one hq₀).2 (by exact_mod_cast hr)⟩
      have hzero (l : ℕ) : ((k * p + l : ℕ) : ZMod q) = 0 ↔ q ∣ l + r := by
        have hz : ((k * p + l : ℕ) : ZMod q) = ((l + r : ℕ) : ZMod q) := by
          rw [hqr]
          simp [Nat.cast_add, Nat.cast_mul, add_comm]
        rw [hz, ZMod.natCast_eq_zero_iff]
      rw [hshift, hbase, add_comm (d : ℝ), Int.floor_add_natCast, Int.floor_add_natCast, hsmall,
        zero_add, ← sub_div, Int.cast_add, add_sub_cancel_right,
        ← natCast_floor_eq_intCast_floor (by positivity : 0 ≤ y + (r : ℝ) / q)]
      simp_rw [hzero]
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_crossed_levels hq hr hy
        (mul_le_mul_of_nonneg_left hyx hq₀.le)]
      simp [div_eq_mul_inv]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun l _ => (sum_filter ..).symm

-- On the class a mod q, substitute k = q*i+a and bound its reciprocal by the two
-- neighbouring harmonic weights q⁻¹/(i+1) and q⁻¹/i.
private theorem tendsto_residue_block {q a : ℕ} (hq : 0 < q) (ha : a < q)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ (Icc 1 n).filter
      (fun k : ℕ => r * n ≤ (k : ℝ) ∧ k % q = a), (1 / k : ℝ))
      atTop (nhds ((q : ℝ)⁻¹ * Real.log r⁻¹)) := by
  classical
  let block (n : ℕ) := (Icc 1 n).filter (fun k : ℕ => r * n ≤ (k : ℝ) ∧ k % q = a)
  change Tendsto (fun n => ∑ k ∈ block n, (1 / k : ℝ)) atTop
    (nhds ((q : ℝ)⁻¹ * Real.log r⁻¹))
  rcases hr₁.eq_or_lt with he | hr₁
  · have hsub (n : ℕ) : block n ⊆ {n} := by
      intro k hk
      have hkn := (mem_Icc.mp (mem_filter.mp hk).1).2
      have hrk := (mem_filter.mp hk).2.1
      simp only [he, one_mul] at hrk
      exact mem_singleton.mpr (le_antisymm hkn (by exact_mod_cast hrk))
    rw [he, inv_one, Real.log_one, mul_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (C := (1 : ℝ)))
    · exact Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity
    · exact Eventually.of_forall fun n => by
        simpa using sum_le_sum_of_subset_of_nonneg (hsub n) (fun k _ _ =>
          show (0 : ℝ) ≤ 1 / k from by positivity)
  have hq' : (0 : ℝ) < q := by positivity
  let l (n : ℕ) := ⌈r / (q : ℝ) * n + (-(a : ℝ) / q)⌉₊
  let u (n : ℕ) := ⌊1 / (q : ℝ) * n + (-(a : ℝ) / q)⌋₊
  have hsum (s : ℕ) : Tendsto (fun n : ℕ => ∑ i ∈ Icc (l n + s) (u n + s), (1 / i : ℝ))
      atTop (nhds (Real.log r⁻¹)) := by
    have hl := tendsto_normalized_rounding Nat.ceil tendsto_nat_ceil_div_atTop
      (div_pos hr hq') (-(a : ℝ) / q) s
    have hu := tendsto_normalized_rounding Nat.floor tendsto_nat_floor_div_atTop
      (div_pos one_pos hq') (-(a : ℝ) / q) s
    simpa only [l, u, div_div_div_cancel_right₀ hq'.ne', one_div r] using
      tendsto_block_of_rates (div_pos hr hq') ((div_lt_div_iff_of_pos_right hq').2 hr₁) hl hu
  have hlarge : ∀ᶠ n : ℕ in atTop, (a : ℝ) < r * n :=
    (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  let e : ℕ ↪ ℕ :=
    ⟨fun i => q * i + a, fun _ _ h => Nat.mul_left_cancel hq (Nat.add_right_cancel h)⟩
  have hmap : ∀ᶠ n in atTop, (Icc (l n) (u n)).map e = block n ∧ 0 < l n := by
    filter_upwards [hlarge, eventually_ge_atTop a] with n hn han
    have hl : r / (q : ℝ) * n + (-(a : ℝ) / q) = (r * n - a) / q := by ring
    have hu : 1 / (q : ℝ) * n + (-(a : ℝ) / q) = ((n : ℝ) - a) / q := by ring
    have hu₀ : 0 ≤ ((n : ℝ) - a) / q :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast han)) hq'.le
    have hmem (i : ℕ) : i ∈ Icc (l n) (u n) ↔ r * n ≤ (e i : ℝ) ∧ e i ≤ n := by
      simp only [mem_Icc, l, u, hl, hu, Nat.ceil_le, Nat.le_floor_iff hu₀,
        div_le_iff₀ hq', le_div_iff₀ hq']
      change r * n - a ≤ (i : ℝ) * q ∧ (i : ℝ) * q ≤ (n : ℝ) - a ↔
        r * n ≤ ((q * i + a : ℕ) : ℝ) ∧ q * i + a ≤ n
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
    refine ⟨?_, Nat.ceil_pos.mpr (hl.symm ▸ div_pos (sub_pos.mpr hn) hq')⟩
    ext k
    constructor
    · intro hk
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hk
      obtain ⟨hi₁, hi₂⟩ := (hmem i).1 hi
      have hk₀ : (0 : ℝ) < (e i : ℝ) := ((Nat.cast_nonneg a).trans_lt hn).trans_le hi₁
      have hmod : e i % q = a := by
        change (q * i + a) % q = a
        simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hk₀, hi₂⟩, hi₁, hmod⟩
    · intro hk
      obtain ⟨hk₁, hk₂, hk₃⟩ := mem_filter.mp hk
      have he : e (k / q) = k := by
        change q * (k / q) + a = k
        simpa [hk₃, add_comm] using Nat.mod_add_div k q
      exact mem_map.mpr ⟨k / q, (hmem _).2 (by rw [he]; exact ⟨hk₂, (mem_Icc.mp hk₁).2⟩), he⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hsum 1).const_mul (q : ℝ)⁻¹)
    (by simpa only [add_zero] using (hsum 0).const_mul (q : ℝ)⁻¹)
  · filter_upwards [hmap] with n ⟨hmap, hl⟩
    rw [← map_add_right_Icc (l n) (u n) 1, sum_map, mul_sum, ← hmap, sum_map]
    refine sum_le_sum fun i hi => ?_
    have hi' : 0 < i := hl.trans_le (mem_Icc.mp hi).1
    change (q : ℝ)⁻¹ * (1 / ((i + 1 : ℕ) : ℝ)) ≤ 1 / ((q * i + a : ℕ) : ℝ)
    rw [one_div, ← mul_inv, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha.le
    push_cast
    nlinarith
  · filter_upwards [hmap] with n ⟨hmap, hl⟩
    rw [mul_sum, ← hmap, sum_map]
    refine sum_le_sum fun i hi => ?_
    have hi' : 0 < i := hl.trans_le (mem_Icc.mp hi).1
    change 1 / ((q * i + a : ℕ) : ℝ) ≤ (q : ℝ)⁻¹ * (1 / (i : ℝ))
    rw [one_div (i : ℝ), ← mul_inv, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    exact le_add_of_nonneg_right (by positivity)

-- Multiplication by the numerator permutes the residues because p is a unit mod q.
private theorem exists_residue_of_coprime {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (l : ℕ) : ∃ a < q, ∀ k : ℕ, ((k * p + l : ℕ) : ZMod q) = 0 ↔ k % q = a := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime p hpq
  let z : ZMod q := -(l : ZMod q) * ↑u⁻¹
  refine ⟨z.val, ZMod.val_lt z, fun k => ?_⟩
  have hz (b : ZMod q) : b * (p : ZMod q) + (l : ZMod q) = 0 ↔ b = z := by
    change b * (u : ZMod q) + (l : ZMod q) = 0 ↔ b = -(l : ZMod q) * ↑u⁻¹
    constructor
    · intro hb
      have hb' := eq_neg_of_add_eq_zero_left hb
      simpa [mul_assoc] using congrArg (fun t : ZMod q => t * ↑u⁻¹) hb'
    · rintro rfl
      simp [mul_assoc]
  simpa only [Nat.cast_add, Nat.cast_mul, ← ZMod.val_natCast, (ZMod.val_injective q).eq_iff]
    using hz (k : ZMod q)

end tendsto_sq_mul_fareyStaircase_sub

open Filter tendsto_sq_mul_fareyStaircase_sub in
/-- **Limit of the Farey staircase zoomed at the origin.** Let $B_n$ be the zoomed Farey staircase
of order $n$. For every real $x \ge 0$, $B_n(x) \to \sum_{k=1}^{\lfloor x \rfloor} \log(x/k)$ as
$n \to \infty$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Theorem 1 (`integers-2024-A37-thm-1`). -/
public theorem tendsto_fareyZoom {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => fareyZoom n x) Filter.atTop
      (nhds (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (x / k))) := by
  have hblocks : Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, ∑ k ∈ Finset.Icc ⌈(j : ℝ) / x * n⌉₊ n, (1 / k : ℝ))
      atTop (nhds (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (x / j))) := by
    apply tendsto_finsetSum
    intro j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hjx := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hj).2
    have hx' := hj'.trans_le hjx
    simpa only [inv_div] using tendsto_block (div_pos hj' hx') ((div_le_one hx').mpr hjx)
  apply hblocks.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (zoom_eq_sum_blocks hx hn).symm

open Finset Filter tendsto_sq_mul_fareyStaircase_sub in
/-- **Limit of the Farey staircase zoomed at a rational point.** Let $B_n$ be the zoomed Farey
staircase of order $n$, let $x \ge 0$ be real, and let $p$ and $q$ be coprime positive integers.
Then $B_n(x + pn/q) - B_n(pn/q) \to \frac{1}{q} \sum_{k=1}^{\lfloor qx \rfloor} \log(qx/k)$ as
$n \to \infty$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Theorem 3 (`integers-2024-A37-thm-3`). -/
public theorem tendsto_fareyZoom_sub_at_rational {x : ℝ} (hx : 0 ≤ x) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hpq : Nat.Coprime p q) :
    Filter.Tendsto
      (fun n : ℕ => fareyZoom n (x + (p : ℝ) / q * n) - fareyZoom n ((p : ℝ) / q * n))
      Filter.atTop
      (nhds ((q : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊(q : ℝ) * x⌋₊, Real.log (q * x / k))) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  classical
  rw [Finset.mul_sum]
  apply Tendsto.congr (fun n => (zoom_sub_eq_crossed_levels hx hq (p + 1) n).symm)
  apply tendsto_finsetSum
  intro l hl
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast (mem_Icc.mp hl).1
  have hqx : 0 ≤ (q : ℝ) * x := by positivity
  have hlx := (Nat.le_floor_iff hqx).1 (mem_Icc.mp hl).2
  have hx' := hl₀.trans_le hlx
  obtain ⟨a, ha, hmod⟩ := exists_residue_of_coprime hq hpq l
  have h := tendsto_residue_block hq ha (div_pos hl₀ hx') ((div_le_one hx').2 hlx)
  rw [inv_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, hmod]
  have hn' : (0 : ℝ) < n := by positivity
  have he : (q : ℝ) * ((k : ℝ) / n * x) = (k : ℝ) * (q * x) / n := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hx', he, le_div_iff₀ hn']

open Filter in
/-- **Limit of the rescaled Farey staircase increment.** Let $A_n$ be the Farey staircase of order
$n$ and $D_n = A_n - A_{n-1}$. For every real $x \ge 0$,
$n^2 D_n(x/n) \to \sum_{k=1}^{\lfloor x \rfloor} (1 - \log(x/k))$ as $n \to \infty$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Theorem 4 (`integers-2024-A37-thm-4`). -/
public theorem tendsto_sq_mul_fareyStaircase_sub {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ) ^ 2 * (fareyStaircase n (x / n) - fareyStaircase (n - 1) (x / n)))
      Filter.atTop (nhds (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 - Real.log (x / k)))) := by
  have hlim := (tendsto_natCast_div_add_atTop (-1 : ℝ)).mul
    ((tendsto_const_nhds (x := (⌊x⌋₊ : ℝ))).sub (tendsto_fareyZoom hx))
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]
  simp only [one_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [(fareyStaircase_sub_eq hn _).2, mul_div_cancel₀ x hn',
    ← natCast_floor_eq_intCast_floor hx, fareyZoom, ← sub_eq_add_neg]
  field_simp [hn']

/-- **Dilation derivative of a differentiable function.** Let $f : \mathbb{R} \to \mathbb{R}$ have
derivative $f'$ at the point $x \in \mathbb{R}$. Then the quotient
$(\lambda^{-1} f(\lambda x) - f(x))/(\lambda - 1)$ tends to $x f' - f(x)$ as $\lambda \to 1$ with
$\lambda \ne 1$; that is, the dilation derivative of $f$ at $x$ exists and equals $x f' - f(x)$.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Proposition 12 (`integers-2024-A37-prop-12`); dilation derivative as defined
before it. -/
public theorem tendsto_dilation_quotient {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Filter.Tendsto (fun l : ℝ => (l⁻¹ * f (l * x) - f x) / (l - 1)) (nhdsWithin 1 {1}ᶜ)
      (nhds (x * f' - f x)) := by
  have hcomp : HasDerivAt (fun l : ℝ => f (l * x)) (f' * x) 1 :=
    hf.comp_of_eq 1 (hasDerivAt_mul_const x) (one_mul x).symm
  simpa [slope_fun_def_field, div_eq_inv_mul, mul_comm f' x] using
    (hcomp.fun_div (hasDerivAt_id' 1) one_ne_zero).tendsto_slope

end

end MetaMathlibExt
