/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FareyStaircase
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finiteness of small floor gaps of the Farey staircase

The floor gaps below `1 - log 2 - ε`, for `ε > 0`, have only finitely many distinct values.
The proof uses fractional-part sums and the zoom limits at two and three to exclude nonzero
small gaps at sufficiently large orders, and finite floor tuples to handle bounded orders.

Statements from David Harry Richman, *Lower Rational Approximations and Farey Staircases*,
INTEGERS 24 (2024), Article A37 (primary text: arXiv:2303.02935).
-/

namespace MetaMathlibExt

@[expose] public section

private noncomputable def fractionalSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Int.fract ((k : ℝ) * x) / k

private theorem gap_eq_fractionalSum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (⌊(n : ℝ) * x⌋ : ℝ) - n * fareyStaircase n x =
      fractionalSum n x - Int.fract ((n : ℝ) * x) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      Int.fract ((k : ℝ) * x) / k = x - (⌊(k : ℝ) * x⌋ : ℝ) / k := by
    have hk0 : (k : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      positivity
    rw [Int.fract]
    field_simp
  rw [fractionalSum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    fareyStaircase, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, Int.fract]
  ring

private theorem fractionalSum_mono {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    fractionalSum m x ≤ fractionalSum n x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right hmn
  · intro k _ _
    exact div_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)

private theorem fractionalSum_sub_zoom {n : ℕ} (hn : 1 ≤ n) {x t : ℝ}
    (hxt : (n : ℝ) * x ≤ t) :
    (n : ℝ) * x - fareyZoom n t ≤ fractionalSum n x := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have heq : (n : ℝ) * fareyStaircase n x =
      ∑ k ∈ Finset.Icc 1 n, (⌊(k : ℝ) * x⌋ : ℝ) / k := by
    simp [fareyStaircase, hn0]
  have hle : (n : ℝ) * fareyStaircase n x ≤ fareyZoom n t := by
    rw [heq, fareyZoom_eq_sum hn]
    refine Finset.sum_le_sum fun k hk => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    apply Int.cast_le.mpr
    apply Int.floor_le_floor
    have hk : 0 ≤ (k : ℝ) / n := by positivity
    have h := mul_le_mul_of_nonneg_left hxt hk
    convert h using 1
    field_simp
  have h := gap_eq_fractionalSum hn x
  rw [Int.fract] at h
  linarith

private theorem gap_le_imp_fractionalSum {n : ℕ} (hn : 1 ≤ n) {x c : ℝ}
    (hgap : (⌊(n : ℝ) * x⌋ : ℝ) - n * fareyStaircase n x ≤ c) :
    fractionalSum n x < c + 1 := by
  rw [gap_eq_fractionalSum hn x] at hgap
  linarith [Int.fract_lt_one ((n : ℝ) * x)]

private theorem fract_nat_mul_fract (n : ℕ) (x : ℝ) :
    Int.fract ((n : ℝ) * Int.fract x) = Int.fract ((n : ℝ) * x) := by
  obtain ⟨z, hz⟩ := Int.fract_mul_natCast x n
  have heq : Int.fract x * n = Int.fract (x * n) + z := by linarith
  rw [mul_comm (n : ℝ), heq, Int.fract_add_intCast, Int.fract_fract, mul_comm x]

private theorem fractionalSum_fract (n : ℕ) (x : ℝ) :
    fractionalSum n (Int.fract x) = fractionalSum n x := by
  unfold fractionalSum
  simp only [fract_nat_mul_fract]

private theorem fractionalSum_eq_range (n : ℕ) (x : ℝ) :
    fractionalSum n x =
      ∑ k ∈ Finset.range n, Int.fract (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp [fractionalSum]
  | succ n ih =>
    rw [fractionalSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
      ← fractionalSum, ih, Finset.sum_range_succ]
    simp

private theorem fractional_pair_lower {δ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hδx : δ ≤ x) (hδx' : δ ≤ 1 - x) (k : ℕ) :
    δ ≤ Int.fract ((k : ℝ) * x) + Int.fract (((k : ℝ) + 1) * x) := by
  have hx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
  have h := Int.fract_add_eq_or ((k : ℝ) * x) x
  rw [hx] at h
  have heq : (k : ℝ) * x + x = ((k : ℝ) + 1) * x := by ring
  rw [heq] at h
  rcases h with h | h
  · linarith [Int.fract_nonneg ((k : ℝ) * x)]
  · linarith [Int.fract_nonneg (((k : ℝ) + 1) * x)]

private theorem fractionalSum_pair_bound {δ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hδx : δ ≤ x) (hδx' : δ ≤ 1 - x) (n : ℕ) :
    δ * (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) ≤ 2 * fractionalSum n x := by
  have hfirst : (∑ k ∈ Finset.range n, Int.fract ((k : ℝ) * x) / ((k : ℝ) + 1))
      ≤ fractionalSum n x := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, Int.fract ((k : ℝ) * x) / k := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k = 0
        · simp [hk]
        · exact div_le_div_of_nonneg_left (Int.fract_nonneg _) (by positivity) (by linarith)
      _ ≤ ∑ k ∈ Finset.range (n + 1), Int.fract ((k : ℝ) * x) / k := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => div_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg k))
      _ = fractionalSum n x := by
        rw [Finset.sum_range_succ', fractionalSum_eq_range]
        simp
  have hsum : δ * (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1))
      ≤ (∑ k ∈ Finset.range n, Int.fract ((k : ℝ) * x) / ((k : ℝ) + 1)) +
        fractionalSum n x := by
    rw [Finset.mul_sum, fractionalSum_eq_range, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_one_div, ← add_div]
    exact div_le_div_of_nonneg_right (fractional_pair_lower hx0 hx1 hδx hδx' k)
      (by positivity)
  linarith

private theorem fractionalSum_near_one {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx1 : x < 1) (hx : 1 - (1 : ℝ) / (2 * M) < x) :
    (1 / 2 : ℝ) * (∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1)) ≤
      fractionalSum M x := by
  have hM0 : (0 : ℝ) < M := by positivity
  rw [fractionalSum_eq_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkM : (k : ℝ) + 1 ≤ M := by
    exact_mod_cast (Finset.mem_range.mp hk)
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlow : (k : ℝ) + 1 - 1 / 2 < ((k : ℝ) + 1) * x := by
    have hratio : ((k : ℝ) + 1) / (2 * M) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).2
      linarith
    have hmul := mul_lt_mul_of_pos_left hx hk0
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one] at hmul
    linarith
  have hhigh : ((k : ℝ) + 1) * x < (k : ℝ) + 1 := by nlinarith
  have hfloor : ⌊((k : ℝ) + 1) * x⌋ = (k : ℤ) := by
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hfrac : (1 / 2 : ℝ) ≤ Int.fract (((k : ℝ) + 1) * x) := by
    rw [Int.fract, hfloor, Int.cast_natCast]
    linarith
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right hfrac (by positivity)

private theorem eventually_fractionalSum_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ x : ℝ, 0 ≤ x → x < 1 →
      fractionalSum n x < 2 → x < δ := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (4 : ℝ))
  let M' := max M 1
  have hM' : 1 ≤ M' := le_max_right _ _
  have hH : (4 : ℝ) < ∑ k ∈ Finset.range M', (1 : ℝ) / ((k : ℝ) + 1) :=
    hM M' (le_max_left _ _)
  let η := min δ ((1 : ℝ) / (2 * M'))
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hη).eventually_gt_atTop 4)
  refine ⟨max K M', le_trans hM' (le_max_right _ _), ?_⟩
  intro n hn x hx0 hx1 hS
  have hMn : M' ≤ n := le_trans (le_max_right _ _) hn
  by_contra hxδ
  have hηx : η ≤ x := (min_le_left _ _).trans (le_of_not_gt hxδ)
  by_cases hxη : x ≤ 1 - η
  · have hp := fractionalSum_pair_bound hx0 hx1 hηx (by linarith : η ≤ 1 - x) n
    have hlarge := hK n (le_trans (le_max_left _ _) hn)
    linarith
  · have hxnear : 1 - (1 : ℝ) / (2 * M') < x := by
      have := min_le_right δ ((1 : ℝ) / (2 * M'))
      dsimp only [η] at hxη
      linarith
    have hnear := fractionalSum_near_one hM' hx1 hxnear
    have hmono := fractionalSum_mono hMn x
    linarith

private theorem eventually_normalized_gap_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ x : ℝ, 0 ≤ x → x < 1 →
      (⌊(n : ℝ) * x⌋ : ℝ) - n * fareyStaircase n x ≤ 1 - Real.log 2 - ε →
      (⌊(n : ℝ) * x⌋ : ℝ) - n * fareyStaircase n x = 0 := by
  let L := Real.log 3 + Real.log (3 / 2 : ℝ)
  let d := 1 + Real.log 2 - L
  have hlog : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    norm_num
  have hd : 0 < d := by
    dsimp only [d, L]
    rw [hlog]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) ≠ 1)]
  have htwo := tendsto_fareyZoom (by norm_num : (0 : ℝ) ≤ 2)
  have hthree := tendsto_fareyZoom (by norm_num : (0 : ℝ) ≤ 3)
  norm_num [Finset.sum_Icc_succ_top] at htwo hthree
  change Filter.Tendsto (fun n : ℕ => fareyZoom n 3) Filter.atTop (nhds L) at hthree
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hthree.eventually_lt_const (by linarith : L < L + d / 4))
  let K' := max K 1
  have hK' : 1 ≤ K' := le_max_right _ _
  let δ := min (d / 4) ((1 : ℝ) / (K' + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨J, _, hsmall⟩ := eventually_fractionalSum_small hδ
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp
    (htwo.eventually_lt_const (by linarith : Real.log 2 < Real.log 2 + ε))
  refine ⟨max (max I J) K', le_trans hK' (le_max_right _ _), ?_⟩
  intro n hn x hx0 hx1 hgap
  have hn1 : 1 ≤ n := hK'.trans ((le_max_right _ _).trans hn)
  have hnK : K ≤ n := (le_max_left K 1).trans ((le_max_right _ _).trans hn)
  have hnJ : J ≤ n := (le_max_right I J).trans ((le_max_left _ _).trans hn)
  have hnI : I ≤ n := (le_max_left I J).trans ((le_max_left _ _).trans hn)
  have hS : fractionalSum n x < 2 := by
    have h := gap_le_imp_fractionalSum hn1 hgap
    have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hxδ := hsmall n hnJ x hx0 hx1 hS
  by_cases ht1 : (n : ℝ) * x < 1
  · have hfloor (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : ⌊(k : ℝ) * x⌋ = 0 := by
      apply Int.floor_eq_zero_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      exact (mul_le_mul_of_nonneg_right hkn hx0).trans_lt ht1
    have hnmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩
    have hsum : ∑ k ∈ Finset.Icc 1 n, (⌊(k : ℝ) * x⌋ : ℝ) / k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [hfloor k hk]
    simp [hfloor n hnmem, fareyStaircase, hsum]
  have ht1 : 1 ≤ (n : ℝ) * x := le_of_not_gt ht1
  by_cases ht2 : (n : ℝ) * x < 2
  · have hfloor : ⌊(n : ℝ) * x⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨ht1, ht2⟩)
    have hbound := fractionalSum_sub_zoom hn1 ht2.le
    have heq := gap_eq_fractionalSum hn1 x
    rw [Int.fract, hfloor, Int.cast_one] at heq
    rw [hfloor, Int.cast_one] at hgap
    have hzoom := hI n hnI
    linarith
  have ht2 : 2 ≤ (n : ℝ) * x := le_of_not_gt ht2
  by_cases ht3 : (n : ℝ) * x < 3
  · have hfloor : ⌊(n : ℝ) * x⌋ = 2 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨ht2, ht3⟩)
    have hbound := fractionalSum_sub_zoom hn1 ht3.le
    have heq := gap_eq_fractionalSum hn1 x
    rw [Int.fract, hfloor] at heq
    norm_num only [Int.cast_ofNat] at heq
    rw [hfloor] at hgap
    norm_num only [Int.cast_ofNat] at hgap
    have hzoom := hK n hnK
    dsimp only [d] at hd
    dsimp only [d] at hzoom
    linarith
  have ht3 : 3 ≤ (n : ℝ) * x := le_of_not_gt ht3
  have hxpos : 0 < x := by
    have hn0 : (0 : ℝ) < n := by positivity
    nlinarith
  let m := ⌊3 / x⌋₊
  have hmx : (m : ℝ) * x ≤ 3 := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 / x)
    exact (le_div_iff₀ hxpos).mp h
  have hmlow : 3 - x < (m : ℝ) * x := by
    have h := (div_lt_iff₀ hxpos).mp (Nat.lt_floor_add_one (3 / x))
    dsimp only [m]
    nlinarith
  have hmK : K' ≤ m := by
    apply (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 3 / x)).mpr
    apply (le_div_iff₀ hxpos).mpr
    have hxK : x < (1 : ℝ) / (K' + 1) := hxδ.trans_le (min_le_right _ _)
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < K' + 1)).mp hxK
    nlinarith
  have hm1 : 1 ≤ m := hK'.trans hmK
  have hmn : m ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith
  have hbound := fractionalSum_sub_zoom hm1 hmx
  have hmono := fractionalSum_mono hmn x
  have hzoom := hK m ((le_max_left K 1).trans hmK)
  have heq := gap_eq_fractionalSum hn1 x
  have hfrac := Int.fract_lt_one ((n : ℝ) * x)
  have hxd : x < d / 4 := hxδ.trans_le (min_le_left _ _)
  dsimp only [d] at hd hzoom hxd
  linarith

private theorem fixed_order_gaps_finite {n : ℕ} (hn : 1 ≤ n) :
    {y : ℝ | ∃ x : ℝ, y = ⌊(n : ℝ) * x⌋ - n * fareyStaircase n x}.Finite := by
  let boxes (i : Fin (n + 1)) : Set ℤ := Set.Icc 0 i.val
  let index (k : ℕ) : Fin (n + 1) := ⟨k % (n + 1), Nat.mod_lt _ (by omega)⟩
  let value (v : Fin (n + 1) → ℤ) : ℝ :=
    (v ⟨n, by omega⟩ : ℝ) - ∑ k ∈ Finset.Icc 1 n, (v (index k) : ℝ) / k
  have hfinite : (Set.univ.pi boxes).Finite :=
    Set.Finite.pi fun i => Set.finite_Icc (0 : ℤ) (i.val : ℤ)
  apply (hfinite.image value).subset
  rintro y ⟨x, rfl⟩
  let v (i : Fin (n + 1)) : ℤ := ⌊(i.val : ℝ) * Int.fract x⌋
  have hv : v ∈ Set.univ.pi boxes := by
    intro i _
    change 0 ≤ ⌊(i.val : ℝ) * Int.fract x⌋ ∧ ⌊(i.val : ℝ) * Int.fract x⌋ ≤ i.val
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
    · have hle : (i.val : ℝ) * Int.fract x ≤ i.val :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) (Int.fract_lt_one x).le
      have h := (Int.floor_le ((i.val : ℝ) * Int.fract x)).trans hle
      exact_mod_cast h
  refine ⟨v, hv, ?_⟩
  have hnorm : (⌊(n : ℝ) * Int.fract x⌋ : ℝ) - n * fareyStaircase n (Int.fract x) =
      (⌊(n : ℝ) * x⌋ : ℝ) - n * fareyStaircase n x := by
    rw [gap_eq_fractionalSum hn, gap_eq_fractionalSum hn, fractionalSum_fract,
      fract_nat_mul_fract]
  rw [← hnorm]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  dsimp only [value, v]
  simp only [fareyStaircase, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k < n + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
  simp [index, Nat.mod_eq_of_lt hkn]

/-- **Finiteness of small floor gaps of the Farey staircase.** For a natural number $n \ge 1$ and a
real number $x$, let $f_n(x) = \lfloor nx \rfloor - n A_n(x)$, where $A_n$ is the Farey staircase
of order $n$. Then for every real number $\varepsilon > 0$, only finitely many distinct real
numbers that are at most $1 - \log 2 - \varepsilon$ occur as a value $f_n(x)$ with $n \ge 1$ and
$x$ real; here $\log$ is the natural logarithm.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Theorem 5 (ii) (`integers-2024-A37-thm-5`). -/
public theorem floor_gaps_inter_Iic_finite {ε : ℝ} (hε : 0 < ε) :
    ({y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ, y = ⌊(n : ℝ) * x⌋ - n * fareyStaircase n x} ∩
      Set.Iic (1 - Real.log 2 - ε)).Finite := by
  obtain ⟨N, _, hlarge⟩ := eventually_normalized_gap_zero hε
  let bounded : Set ℝ := ⋃ n ∈ Set.Ico 1 N,
    {y : ℝ | ∃ x : ℝ, y = ⌊(n : ℝ) * x⌋ - n * fareyStaircase n x}
  have hfinite : bounded.Finite :=
    (Set.finite_Ico 1 N).biUnion fun n hn => fixed_order_gaps_finite hn.1
  apply (hfinite.insert 0).subset
  rintro y ⟨⟨n, hn, x, rfl⟩, hgap⟩
  by_cases hnN : n < N
  · apply Set.mem_insert_of_mem
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
      ⟨⟨hn, hnN⟩, ⟨x, rfl⟩⟩⟩
  · have hnorm : (⌊(n : ℝ) * Int.fract x⌋ : ℝ) - n * fareyStaircase n (Int.fract x) =
        (⌊(n : ℝ) * x⌋ : ℝ) - n * fareyStaircase n x := by
      rw [gap_eq_fractionalSum hn, gap_eq_fractionalSum hn, fractionalSum_fract,
        fract_nat_mul_fract]
    have hzero := hlarge n (le_of_not_gt hnN) (Int.fract x) (Int.fract_nonneg x)
      (Int.fract_lt_one x) (by simpa only [hnorm, Set.mem_Iic] using hgap)
    rw [hnorm] at hzero
    exact Set.mem_insert_iff.mpr (Or.inl hzero)

end

end MetaMathlibExt
