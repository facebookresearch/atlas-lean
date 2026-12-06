/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ConsecutiveSquares
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-!
# Solutions with odd span `c - a`

This module proves `MetaMathlibExt.soCS_odd_span`: for every odd integer `N ≥ 3` there is a
solution `(a, b, c)` of the sum of consecutive squares problem with `c - a = N`, together with
infinitely many distinct solutions with odd span lying in the plane through `(a, b, c)` and the
line `x = y = z`.

The proof follows the paper. From the parameterized solution
`(2k^2 + k - 1, 2k^2 + 2k, 2k^2 + 3k)` with `N = 2k + 1`, powers of an explicit fundamental
unit of a Pell equation generate further solutions in the same plane; the Pell coordinate stays
odd, so every generated span is odd.

Source: Anderson, Woodall and Zaharescu, *Arithmetic Polygons and Sums of
Consecutive Squares*, INTEGERS 26 (2026), Article A1, Theorem 2
(`integers-2026-A1-thm-2`), verified against arXiv:2411.08398.
-/

namespace MetaMathlibExt

@[expose] public section

/-- The Pell-type parameter `A = k^2 * (36k^4 + 72k^3 + 36k^2 - 3)`. -/
private def pellA (k : ℤ) : ℤ := k ^ 2 * (36 * k ^ 4 + 72 * k ^ 3 + 36 * k ^ 2 - 3)

/-- The fundamental unit's first coordinate `P = 24k^4 + 48k^3 + 24k^2 - 1`. -/
private def pellP (k : ℤ) : ℤ := 24 * k ^ 4 + 48 * k ^ 3 + 24 * k ^ 2 - 1

/-- The fundamental unit's second coordinate `Q = 4k + 4`. -/
private def pellQ (k : ℤ) : ℤ := 4 * k + 4

/-- The `p`-coefficient `Ub = 4k^2 + 4k + 1` in the formula for the middle value. -/
private def coefUb (k : ℤ) : ℤ := 4 * k ^ 2 + 4 * k + 1

/-- The `q`-coefficient `Vb = k * (24k^4 + 48k^3 + 30k^2 + 6k - 1)`. -/
private def coefVb (k : ℤ) : ℤ := k * (24 * k ^ 4 + 48 * k ^ 3 + 30 * k ^ 2 + 6 * k - 1)

/-- The span factor `W = 6k^2 * (k + 1)`. -/
private def coefW (k : ℤ) : ℤ := 6 * k ^ 2 * (k + 1)

/-- The fundamental unit satisfies the Pell equation. -/
private theorem pell_fund (k : ℤ) :
    pellP k ^ 2 - pellA k * pellQ k ^ 2 = 1 := by
  unfold pellP pellA pellQ
  ring

/-- The fundamental unit `P + Q√A` as a solution of the Pell equation. -/
private def pellUnit (k : ℤ) : Pell.Solution₁ (pellA k) :=
  Pell.Solution₁.mk (pellP k) (pellQ k) (pell_fund k)

/-- The first coordinate of the fundamental unit is `P`. -/
private theorem pellUnit_x (k : ℤ) : (pellUnit k).x = pellP k := rfl

/-- The second coordinate of the fundamental unit is `Q`. -/
private theorem pellUnit_y (k : ℤ) : (pellUnit k).y = pellQ k := rfl

/-- The fundamental unit's first coordinate is odd. -/
private theorem pellP_odd (k : ℤ) : Odd (pellP k) :=
  ⟨12 * k ^ 4 + 24 * k ^ 3 + 12 * k ^ 2 - 1, by unfold pellP; ring⟩

/-- The fundamental unit's second coordinate is even. -/
private theorem pellQ_even (k : ℤ) : Even (pellQ k) :=
  ⟨2 * k + 2, by unfold pellQ; ring⟩

/-- The middle-value `p`-coefficient is odd. -/
private theorem coefUb_odd (k : ℤ) : Odd (coefUb k) :=
  ⟨2 * k ^ 2 + 2 * k, by unfold coefUb; ring⟩

/-- The orbit's first coordinate stays odd and its second stays even. -/
private theorem pell_seq_parity (k : ℤ) (n : ℕ) :
    Odd (pellUnit k ^ n).x ∧ Even (pellUnit k ^ n).y := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero, Pell.Solution₁.x_one]
      exact ⟨0, rfl⟩
    · rw [pow_zero, Pell.Solution₁.y_one]
      exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨hodd, heven⟩ := ih
    simp only [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, pellUnit_x,
      pellUnit_y]
    refine ⟨?_, ?_⟩
    · exact (hodd.mul (pellP_odd k)).add_even
        ((heven.mul_right (pellQ k)).mul_left (pellA k))
    · exact ((pellQ_even k).mul_left _).add (heven.mul_right _)

/-- For `k ≥ 1` the Pell data and the middle-value coefficients are nonnegative, and `P ≥ 1`. -/
private theorem coef_nonneg (k : ℤ) (hk : 1 ≤ k) :
    1 ≤ pellP k ∧ 0 ≤ pellA k ∧ 0 ≤ pellQ k ∧ 0 ≤ coefUb k ∧ 0 ≤ coefVb k ∧
      0 ≤ coefW k := by
  have h2 : (1 : ℤ) ≤ k ^ 2 := one_le_pow₀ hk
  have h3 : (1 : ℤ) ≤ k ^ 3 := one_le_pow₀ hk
  have h4 : (1 : ℤ) ≤ k ^ 4 := one_le_pow₀ hk
  have hM : (0 : ℤ) ≤ 36 * k ^ 4 + 72 * k ^ 3 + 36 * k ^ 2 - 3 := by linarith
  have hJ : (0 : ℤ) ≤ 24 * k ^ 4 + 48 * k ^ 3 + 30 * k ^ 2 + 6 * k - 1 := by linarith
  have hk0 : (0 : ℤ) ≤ k := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pellP; linarith
  · unfold pellA; exact mul_nonneg (sq_nonneg k) hM
  · unfold pellQ; linarith
  · unfold coefUb; linarith
  · unfold coefVb; exact mul_nonneg hk0 hJ
  · unfold coefW
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg k)) (by linarith)

/-- For `k ≥ 1`, the orbit's first coordinate is at least `1` and its second is
nonnegative. -/
private theorem pell_seq_bounds (k : ℤ) (hk : 1 ≤ k) (n : ℕ) :
    1 ≤ (pellUnit k ^ n).x ∧ 0 ≤ (pellUnit k ^ n).y := by
  have hPx : 0 < (pellUnit k).x := by
    rw [pellUnit_x]
    obtain ⟨hP1, -, -, -, -, -⟩ := coef_nonneg k hk
    omega
  have hQy : 0 < (pellUnit k).y := by
    rw [pellUnit_y]
    unfold pellQ
    linarith [hk]
  refine ⟨?_, ?_⟩
  · have h := Pell.Solution₁.x_pow_pos hPx n
    omega
  · cases n with
    | zero => simp
    | succ n =>
      have h := Pell.Solution₁.y_pow_succ_pos hPx hQy n
      exact h.le

/-- For `k ≥ 1`, the orbit's second coordinate is strictly increasing. -/
private theorem pell_seq_q_strictMono (k : ℤ) (hk : 1 ≤ k) :
    StrictMono fun n => (pellUnit k ^ n).y := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hp, hq⟩ := pell_seq_bounds k hk n
  obtain ⟨hP1, -, -, -, -, -⟩ := coef_nonneg k hk
  have hQpos : 0 < pellQ k := by unfold pellQ; linarith
  have e1 : 1 * pellQ k ≤ (pellUnit k ^ n).x * pellQ k :=
    mul_le_mul_of_nonneg_right hp hQpos.le
  have e2 : (0 : ℤ) ≤ (pellP k - 1) * (pellUnit k ^ n).y :=
    mul_nonneg (by linarith) hq
  simp only [pow_succ, Pell.Solution₁.y_mul, pellUnit_x, pellUnit_y]
  linarith [e1, e2, hQpos]

/-- For `k ≥ 1`, the orbit's first coordinate is nondecreasing. -/
private theorem pell_seq_p_le_succ (k : ℤ) (hk : 1 ≤ k) (n : ℕ) :
    (pellUnit k ^ n).x ≤ (pellUnit k ^ (n + 1)).x := by
  obtain ⟨hp, hq⟩ := pell_seq_bounds k hk n
  obtain ⟨hP1, hA0, hQ0, -, -, -⟩ := coef_nonneg k hk
  have e1 : (0 : ℤ) ≤ (pellP k - 1) * (pellUnit k ^ n).x :=
    mul_nonneg (by linarith) (zero_le_one.trans hp)
  have e2 : (0 : ℤ) ≤ pellA k * pellQ k * (pellUnit k ^ n).y :=
    mul_nonneg (mul_nonneg hA0 hQ0) hq
  simp only [pow_succ, Pell.Solution₁.x_mul, pellUnit_x, pellUnit_y]
  linarith [e1, e2]

/-- The middle value `y = (-1 + Ub * p + Vb * q) / 2`. -/
private def ySeq (k : ℤ) (n : ℕ) : ℤ :=
  (-1 + coefUb k * (pellUnit k ^ n).x + coefVb k * (pellUnit k ^ n).y) / 2

/-- The plane parameter `t = p + W * q`. -/
private def tSeq (k : ℤ) (n : ℕ) : ℤ :=
  (pellUnit k ^ n).x + coefW k * (pellUnit k ^ n).y

/-- The numerator of the middle value is even, so doubling undoes the division. -/
private theorem ySeq_spec (k : ℤ) (n : ℕ) :
    2 * ySeq k n
      = -1 + coefUb k * (pellUnit k ^ n).x + coefVb k * (pellUnit k ^ n).y := by
  obtain ⟨hodd, heven⟩ := pell_seq_parity k n
  have hoddUb : Odd (coefUb k * (pellUnit k ^ n).x) := (coefUb_odd k).mul hodd
  have hevenVb : Even (coefVb k * (pellUnit k ^ n).y) := heven.mul_left _
  have hneg : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
  have heven : Even (-1 + coefUb k * (pellUnit k ^ n).x + coefVb k * (pellUnit k ^ n).y) :=
    (hneg.add_odd hoddUb).add hevenVb
  unfold ySeq
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp heven)

/-- The span factor is at least `1` for `k ≥ 1`. -/
private theorem coefW_lb (k : ℤ) (hk : 1 ≤ k) : 1 ≤ coefW k := by
  have h2 : (1 : ℤ) ≤ k ^ 2 := one_le_pow₀ hk
  unfold coefW
  have h := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ k + 1 by linarith)
  linarith [h, hk]

/-- For `k ≥ 1`, the plane parameter is at least `1`. -/
private theorem tSeq_lb (k : ℤ) (hk : 1 ≤ k) (n : ℕ) : 1 ≤ tSeq k n := by
  obtain ⟨hp, hq⟩ := pell_seq_bounds k hk n
  obtain ⟨-, -, -, -, -, hW0⟩ := coef_nonneg k hk
  have e : (0 : ℤ) ≤ coefW k * (pellUnit k ^ n).y := mul_nonneg hW0 hq
  unfold tSeq
  linarith [hp, e]

/-- For `k ≥ 1`, the plane parameter is strictly increasing. -/
private theorem tSeq_strictMono (k : ℤ) (hk : 1 ≤ k) :
    StrictMono fun n => tSeq k n := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hp_le := pell_seq_p_le_succ k hk n
  have hq_lt : (pellUnit k ^ n).y < (pellUnit k ^ (n + 1)).y :=
    pell_seq_q_strictMono k hk (Nat.lt_succ_self n)
  have hW1 := coefW_lb k hk
  have hq1 : (pellUnit k ^ n).y + 1 ≤ (pellUnit k ^ (n + 1)).y := by omega
  have e : coefW k * ((pellUnit k ^ n).y + 1) ≤ coefW k * (pellUnit k ^ (n + 1)).y :=
    mul_le_mul_of_nonneg_left hq1 (zero_le_one.trans hW1)
  unfold tSeq
  linarith [hp_le, e, hW1]

/-- The first coordinate `x = y - (k + 1) * t`. -/
private def aSeq (k : ℤ) (n : ℕ) : ℤ := ySeq k n - (k + 1) * tSeq k n

/-- The middle coordinate `y`. -/
private def bSeq (k : ℤ) (n : ℕ) : ℤ := ySeq k n

/-- The last coordinate `z = y + k * t`. -/
private def cSeq (k : ℤ) (n : ℕ) : ℤ := ySeq k n + k * tSeq k n

/-- The generated triple. -/
private def fam (k : ℤ) (n : ℕ) : ℤ × ℤ × ℤ := (aSeq k n, bSeq k n, cSeq k n)

/-- The base solution's first coordinate `2k^2 + k - 1`. -/
private def baseA (k : ℤ) : ℤ := 2 * k ^ 2 + k - 1

/-- The base solution's middle coordinate `2k^2 + 2k`. -/
private def baseB (k : ℤ) : ℤ := 2 * k ^ 2 + 2 * k

/-- The base solution's last coordinate `2k^2 + 3k`. -/
private def baseC (k : ℤ) : ℤ := 2 * k ^ 2 + 3 * k

/-- For `k ≥ 1`, the parameterized triple is a solution of the sum of consecutive
squares problem. -/
private theorem base_isSolution (k : ℤ) (hk : 1 ≤ k) :
    IsSoCSSolution (baseA k) (baseB k) (baseC k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold baseA; linarith [hk, sq_nonneg (k : ℤ)]
  · unfold baseA baseB; linarith [hk]
  · unfold baseB baseC; linarith [hk]
  · unfold SoCSEq baseA baseB baseC; ring

/-- The base solution has span `2k + 1`. -/
private theorem base_span (k : ℤ) : baseC k - baseA k = 2 * k + 1 := by
  unfold baseC baseA; ring

/-- The Pell identity at `p = k + 1`, `q = k`: the plane parameter `t` times the Pell defect
equals `6 * ((k + 1) - k)` times the SoCS defect `2 * (y * (y + 1) * (2 * y + 1)) -
(x * (x + 1) * (2 * x + 1) + z * (z + 1) * (2 * z + 1))` at `x = y - (k + 1) * t` and
`z = y + k * t`. -/
private theorem pell_identity_inst (k y t : ℤ) :
    t * ((3 * ((k + 1) - k) * (2 * y + 1) - 3 * ((k + 1) ^ 2 + k ^ 2) * t) ^ 2
      - (3 * (12 * (k + 1) ^ 2 * k ^ 2 - ((k + 1) - k) ^ 4)) * t ^ 2
      - 3 * ((k + 1) - k) ^ 2)
    = 6 * ((k + 1) - k) * (2 * (y * (y + 1) * (2 * y + 1))
      - ((y - (k + 1) * t) * (y - (k + 1) * t + 1) * (2 * (y - (k + 1) * t) + 1)
        + (y + k * t) * (y + k * t + 1) * (2 * (y + k * t) + 1))) := by
  ring

/-- The value of the Pell real part on the orbit. -/
private def pellU (k p q : ℤ) : ℤ :=
  6 * k * (k + 1) * p + 3 * k * (12 * k ^ 2 * (k + 1) ^ 2 - 1) * q

/-- The Pell real part takes the value `pellU` on the orbit. -/
private theorem pellReal_val (k : ℤ) (n : ℕ) :
    3 * ((k + 1) - k) * (2 * ySeq k n + 1) - 3 * ((k + 1) ^ 2 + k ^ 2) * tSeq k n
      = pellU k (pellUnit k ^ n).x (pellUnit k ^ n).y := by
  have h2y := ySeq_spec k n
  have h2y' : 2 * ySeq k n
      = -1 + (4 * k ^ 2 + 4 * k + 1) * (pellUnit k ^ n).x
        + k * (24 * k ^ 4 + 48 * k ^ 3 + 30 * k ^ 2 + 6 * k - 1)
          * (pellUnit k ^ n).y := h2y
  have ht : tSeq k n
      = (pellUnit k ^ n).x + 6 * k ^ 2 * (k + 1) * (pellUnit k ^ n).y := by
    unfold tSeq coefW; ring
  rw [ht]
  unfold pellU
  linear_combination 3 * h2y'

/-- The Pell defect vanishes on the orbit. -/
private theorem pellU_sq (k : ℤ) (n : ℕ) :
    (pellU k (pellUnit k ^ n).x (pellUnit k ^ n).y) ^ 2
      - (3 * (12 * (k + 1) ^ 2 * k ^ 2 - ((k + 1) - k) ^ 4)) * (tSeq k n) ^ 2
      - 3 * ((k + 1) - k) ^ 2 = 0 := by
  have hpell := (pellUnit k ^ n).prop
  have hpell' : (pellUnit k ^ n).x ^ 2
      - (k ^ 2 * (36 * k ^ 4 + 72 * k ^ 3 + 36 * k ^ 2 - 3))
        * (pellUnit k ^ n).y ^ 2 = 1 := hpell
  unfold pellU tSeq coefW
  linear_combination 3 * hpell'

/-- Every generated triple satisfies the sum of consecutive squares equation. -/
private theorem seq_isSoCEq (k : ℤ) (n : ℕ) :
    SoCSEq (aSeq k n) (bSeq k n) (cSeq k n) := by
  have hid := pell_identity_inst k (ySeq k n) (tSeq k n)
  have hU := pellReal_val k n
  have hUsq := pellU_sq k n
  rw [hU, hUsq, mul_zero] at hid
  have h6 : (6 : ℤ) * ((k + 1) - k) ≠ 0 := by
    have h61 : (6 : ℤ) * ((k + 1) - k) = 6 := by ring
    omega
  have hRHS := (mul_eq_zero.mp hid.symm).resolve_left h6
  unfold SoCSEq
  dsimp only [aSeq, bSeq, cSeq]
  linear_combination hRHS

/-- For `k ≥ 1`, every generated triple satisfies the order conditions. -/
private theorem seq_order (k : ℤ) (hk : 1 ≤ k) (n : ℕ) :
    0 < aSeq k n + 1 ∧ aSeq k n + 1 < bSeq k n ∧ bSeq k n < cSeq k n := by
  have h2y := ySeq_spec k n
  have h2y' : 2 * ySeq k n
      = -1 + (4 * k ^ 2 + 4 * k + 1) * (pellUnit k ^ n).x
        + k * (24 * k ^ 4 + 48 * k ^ 3 + 30 * k ^ 2 + 6 * k - 1)
          * (pellUnit k ^ n).y := h2y
  have h2a : 2 * (aSeq k n + 1)
      = (4 * k ^ 2 + 2 * k - 1) * (pellUnit k ^ n).x
        + k * (24 * k ^ 4 + 36 * k ^ 3 + 6 * k ^ 2 - 6 * k - 1)
          * (pellUnit k ^ n).y + 1 := by
    unfold aSeq tSeq coefW
    linear_combination h2y'
  obtain ⟨hp, hq⟩ := pell_seq_bounds k hk n
  have h2 : (1 : ℤ) ≤ k ^ 2 := one_le_pow₀ hk
  have h3 : (1 : ℤ) ≤ k ^ 3 := one_le_pow₀ hk
  have h4 : (1 : ℤ) ≤ k ^ 4 := one_le_pow₀ hk
  have hUa : (0 : ℤ) ≤ 4 * k ^ 2 + 2 * k - 1 - 5 := by linarith
  have hJ : (0 : ℤ) ≤ 24 * k ^ 4 + 36 * k ^ 3 + 6 * k ^ 2 - 6 * k - 1 := by
    nlinarith [hk, h2, h3, h4,
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h4)]
  have hVa : (0 : ℤ) ≤ k * (24 * k ^ 4 + 36 * k ^ 3 + 6 * k ^ 2 - 6 * k - 1) :=
    mul_nonneg (by linarith) hJ
  have hpos : (0 : ℤ) < 2 * (aSeq k n + 1) := by
    have e1 : (0 : ℤ) ≤ ((4 * k ^ 2 + 2 * k - 1) - 5) * ((pellUnit k ^ n).x - 1) :=
      mul_nonneg hUa (by linarith)
    have e2 : (0 : ℤ)
        ≤ k * (24 * k ^ 4 + 36 * k ^ 3 + 6 * k ^ 2 - 6 * k - 1)
          * (pellUnit k ^ n).y := mul_nonneg hVa hq
    linarith [h2a, e1, e2, hp, hUa]
  have ht1 := tSeq_lb k hk n
  have hba : bSeq k n - aSeq k n - 1 = (k + 1) * tSeq k n - 1 := by
    unfold bSeq aSeq; ring
  have hkt : (k : ℤ) + 1 ≤ (k + 1) * tSeq k n := by
    have h := mul_le_mul_of_nonneg_left ht1 (show (0 : ℤ) ≤ k + 1 by linarith)
    linarith [h]
  have hcb : cSeq k n - bSeq k n = k * tSeq k n := by unfold cSeq bSeq; ring
  have hkt2 : (k : ℤ) ≤ k * tSeq k n := by
    have h := mul_le_mul_of_nonneg_left ht1 (show (0 : ℤ) ≤ k by linarith)
    linarith [h]
  refine ⟨?_, ?_, ?_⟩
  · linarith [hpos]
  · linarith [hba, hkt, hk]
  · linarith [hcb, hkt2, hk]

/-- For `k ≥ 1`, every generated triple is a solution of the sum of consecutive
squares problem. -/
private theorem seq_isSolution (k : ℤ) (hk : 1 ≤ k) (n : ℕ) :
    IsSoCSSolution (aSeq k n) (bSeq k n) (cSeq k n) := by
  obtain ⟨h1, h2, h3⟩ := seq_order k hk n
  exact ⟨h1, h2, h3, seq_isSoCEq k n⟩

/-- Every generated triple has odd span. -/
private theorem seq_span_odd (k : ℤ) (n : ℕ) :
    Odd (cSeq k n - aSeq k n) := by
  obtain ⟨hodd, heven⟩ := pell_seq_parity k n
  have ht_odd : Odd (tSeq k n) := by
    unfold tSeq
    exact hodd.add_even (heven.mul_left _)
  have hspan : cSeq k n - aSeq k n = (2 * k + 1) * tSeq k n := by
    unfold cSeq aSeq; ring
  rw [hspan]
  exact Odd.mul ⟨k, rfl⟩ ht_odd

/-- Every generated triple lies in the plane through the base solution and the diagonal. -/
private theorem seq_plane (k : ℤ) (n : ℕ) :
    (baseB k - baseC k) * aSeq k n + (baseC k - baseA k) * bSeq k n
      + (baseA k - baseB k) * cSeq k n = 0 := by
  have hB : baseB k - baseC k = -k := by unfold baseB baseC; ring
  have hC : baseC k - baseA k = 2 * k + 1 := base_span k
  have hA : baseA k - baseB k = -(k + 1) := by unfold baseA baseB; ring
  rw [hB, hC, hA]
  unfold aSeq bSeq cSeq
  ring

/-- For `k ≥ 1`, the generated triples are pairwise distinct. -/
private theorem fam_injective (k : ℤ) (hk : 1 ≤ k) : Function.Injective (fam k) := by
  have hmono : StrictMono fun n => k * tSeq k n := by
    intro m n hmn
    exact mul_lt_mul_of_pos_left ((tSeq_strictMono k hk) hmn) (by linarith [hk])
  intro m n hmn
  have hcb := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2 - t.2.1) hmn
  have hkt : k * tSeq k m = k * tSeq k n := by
    dsimp only [fam, cSeq, bSeq] at hcb
    linear_combination hcb
  exact hmono.injective hkt

/-- **Solutions with odd span $c - a$.** For every odd integer $N \ge 3$ there is a solution
$(a, b, c)$ of the sum of consecutive squares problem with $c - a = N$, together with infinitely
many distinct solutions $(x, y, z)$ of that problem with $z - x$ odd, all lying in the plane
$(b - c)x + (c - a)y + (a - b)z = 0$, which passes through $(a, b, c)$ and contains the line
$x = y = z$.

The paper also states that this plane is unique for each $N$; that uniqueness clause is not part
of this statement.

Source: Anderson, Woodall and Zaharescu, *Arithmetic Polygons and Sums of
Consecutive Squares*, INTEGERS 26 (2026), Article A1, Theorem 2
(`integers-2026-A1-thm-2`), verified against arXiv:2411.08398. -/
public theorem soCS_odd_span (N : ℤ) (hN : Odd N) (h3 : 3 ≤ N) :
    ∃ a b c : ℤ, IsSoCSSolution a b c ∧ c - a = N ∧
    ∃ f : ℕ → ℤ × ℤ × ℤ, Function.Injective f ∧
      ∀ n, IsSoCSSolution (f n).1 (f n).2.1 (f n).2.2 ∧
        Odd ((f n).2.2 - (f n).1) ∧
        (b - c) * (f n).1 + (c - a) * (f n).2.1 + (a - b) * (f n).2.2 = 0 := by
  obtain ⟨k, hk⟩ := hN
  have hk1 : (1 : ℤ) ≤ k := by omega
  refine ⟨baseA k, baseB k, baseC k, base_isSolution k hk1, ?_, fam k,
    fam_injective k hk1, fun n => ?_⟩
  · have hspan := base_span k
    omega
  · exact ⟨seq_isSolution k hk1 n, seq_span_odd k n, seq_plane k n⟩

end

end MetaMathlibExt
