/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.DivisibilityRuns
import MathlibExt.NumberTheory.DivisibilityRunsGibonacciGeneralizedTribonacciGrowthBounds

/-!
# Logarithmic length of divisibility runs

This module bounds the length of every divisibility run between nonzero integer Gibonacci and
Tribonacci initial tuples in `[-B, B]`, for natural `B ≥ 2`, by a single constant times `log B`.
The public growth bounds give uniform quotient estimates. Above a logarithmic threshold, integer
divisibility forces consecutive quotient defects to vanish, giving three zero Tribonacci terms
and hence zero initial values.

Source: Smirnov, *Finite Divisibility Runs Between Generalized Fibonacci and
Tribonacci Sequences*, INTEGERS 26 (2026), Article A122, Theorem 2
(`integers-2026-A122-thm-2`).
-/

/-
The finite quotient estimates and defect argument adapt
facebookresearch/atlas-lean, revision aa27190d999f97b54625ee488c257c56ca277041,
MathlibExt/NumberTheory/DivisibilityRunsNoInfiniteRun.lean.
Copyright (c) Meta Platforms, Inc. and affiliates; Apache License 2.0.
The source header specifies no individual authors.
-/

namespace MetaMathlibExt

private theorem polynomial_decay_log (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) : ∃ D : ℝ, 0 < D ∧ ∀ B : ℕ, 2 ≤ B → ∀ n : ℕ,
      D * Real.log B ≤ (n : ℝ) → M * (B : ℝ) ^ 4 * ρ ^ n < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  let u := (|Real.log M| + 1) / Real.log 2
  have hu : 0 < u := div_pos (by positivity) h2
  let D := (u + 4) / (-Real.log ρ)
  have hD : 0 < D := div_pos (by linarith) hneg
  refine ⟨D, hD, fun B hB n hn => ?_⟩
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := by linarith
  have hlog : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hBR
  have hu2 : u * Real.log 2 = |Real.log M| + 1 := by
    dsimp [u]
    exact div_mul_cancel₀ _ h2.ne'
  have huB := mul_le_mul_of_nonneg_left hlog hu.le
  have hDn : D * (-Real.log ρ) = u + 4 := by
    dsimp [D]
    exact div_mul_cancel₀ _ hneg.ne'
  have hn' := mul_le_mul_of_nonneg_right hn hneg.le
  rw [mul_right_comm D _ _, hDn] at hn'
  have hnlog : (n : ℝ) * Real.log ρ ≤ -(u + 4) * Real.log B := by
    linarith only [hn']
  apply (Real.log_lt_log_iff (by positivity : 0 < M * (B : ℝ) ^ 4 * ρ ^ n)
    zero_lt_one).mp
  rw [Real.log_one, Real.log_mul (mul_pos hM (pow_pos hBp 4)).ne' (pow_pos hρ n).ne',
    Real.log_mul hM.ne' (pow_pos hBp 4).ne', Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hnlog, huB, hu2, le_abs_self (Real.log M)]

private theorem log_threshold (c : ℝ) (hc : 0 < c) :
    ∃ T : ℝ, 0 < T ∧ ∀ B : ℕ, 2 ≤ B →
      c * (Real.log (2 * (B : ℝ)) + 1) ≤ T * Real.log B := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := c * (2 + 1 / Real.log 2)
  have hT : 0 < T := mul_pos hc (by positivity)
  refine ⟨T, hT, fun B hB => ?_⟩
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := by linarith
  have hlog : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hBR
  have hinv : (1 / Real.log 2) * Real.log 2 = 1 := by field_simp
  have hlog' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / Real.log 2)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hBp.ne']
  dsimp [T]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  nlinarith only [hlog, hinv, hlog']


private theorem initial_zero_of_three_zero (a b c : ℤ) (n : ℕ)
    (h0 : generalizedTribonacci a b c n = 0)
    (h1 : generalizedTribonacci a b c (n + 1) = 0)
    (h2 : generalizedTribonacci a b c (n + 2) = 0) : (a, b, c) = (0, 0, 0) := by
  induction n with
  | zero => simpa using And.intro h0 (And.intro h1 h2)
  | succ n ih =>
    have h3 : generalizedTribonacci a b c (n + 3) = 0 := by
      simpa only [Nat.add_assoc] using h2
    have hn : generalizedTribonacci a b c n = 0 := by
      have h := generalizedTribonacci_add_three a b c n
      rw [h3, h0, show generalizedTribonacci a b c (n + 2) = 0 by
        simpa only [Nat.add_assoc] using h1] at h
      omega
    exact ih hn h0 (by simpa only [Nat.add_assoc] using h1)

private theorem zero_of_long_run (B A : ℝ) (hB : 0 < B) (hA : 0 < A)
    (x y a b c : ℤ) (hxB : |(x : ℝ)| ≤ B) (N L : ℕ) (hL : N + 7 < L)
    (hrun : IsDivRunUpTo x y a b c L)
    (hlower : ∀ n : ℕ, N ≤ n → A / B * Real.goldenRatio ^ n ≤
      |(gibonacciNumber x y n : ℝ)|)
    (hupper : ∀ n : ℕ, |(generalizedTribonacci a b c n : ℝ)| ≤ 3 * B * (2 : ℝ) ^ n)
    (hsmall : ∀ n : ℕ, N ≤ n →
      B * (4 * ((3 / A) * B ^ 2 * (2 / Real.goldenRatio) ^ (n + 2))) <
        A / B * Real.goldenRatio ^ n) : (a, b, c) = (0, 0, 0) := by
  let P := gibonacciNumber x y
  let Q := generalizedTribonacci a b c
  let R (n : ℕ) := Q n / P n
  let E (n : ℕ) := R (n + 1) - R (n + 2) - 2 * R n
  let g : ℤ := Int.gcd x y
  let φ := Real.goldenRatio
  let r : ℝ := 2 / φ
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hr : 1 ≤ r := (le_div_iff₀ hφ).mpr (by simpa using Real.goldenRatio_lt_two.le)
  have hx : x ≠ 0 := (hrun 0 (by omega)).1
  have hg : g ≠ 0 := by
    dsimp [g]
    exact_mod_cast Int.gcd_ne_zero_left (b := y) hx
  have hgB : |(g : ℝ)| ≤ B := by
    have hgcZ : (Int.gcd x y : ℤ) ≤ |x| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Int.gcd_le_natAbs_left y hx
    have hgcR : (g : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hgcZ
    rw [abs_of_nonneg (by dsimp [g]; positivity : (0 : ℝ) ≤ g)]
    exact hgcR.trans hxB
  have hR (n : ℕ) (hn : n < L) : Q n = P n * R n :=
    (Int.mul_ediv_cancel' (hrun n hn).2).symm
  have hquot (n : ℕ) (hn : N ≤ n) (hnL : n < L) :
      |(R n : ℝ)| ≤ (3 / A) * B ^ 2 * r ^ n := by
    apply (mul_le_mul_iff_left₀ (mul_pos (div_pos hA hB) (pow_pos hφ n))).mp
    calc
      |(R n : ℝ)| * (A / B * φ ^ n) ≤ |(R n : ℝ)| * |(P n : ℝ)| :=
        mul_le_mul_of_nonneg_left (hlower n hn) (abs_nonneg _)
      _ = |(Q n : ℝ)| := by rw [← abs_mul, ← Int.cast_mul, mul_comm, ← hR n hnL]
      _ ≤ 3 * B * (2 : ℝ) ^ n := hupper n
      _ = (3 / A) * B ^ 2 * r ^ n * (A / B * φ ^ n) := by
        dsimp [r]
        rw [div_pow]
        field_simp [hA.ne', hB.ne', (pow_pos hφ n).ne']
  have hrelation (n : ℕ) (hn : n + 3 < L) :
      P (n + 3) * (R (n + 3) - R (n + 2) - R n) = P (n + 1) * E n := by
    have ⟨h₂, h₀⟩ : P (n + 2) = P (n + 3) - P (n + 1) ∧
        P n = P (n + 3) - 2 * P (n + 1) := by
      simpa only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
        Nat.add_sub_cancel] using gibonacciNumber_backward x y (n + 3) (by omega)
    have h : Q (n + 3) = Q (n + 2) + Q (n + 1) + Q n :=
      generalizedTribonacci_add_three a b c n
    rw [hR (n + 3) hn, hR (n + 2) (by omega), hR (n + 1) (by omega),
      hR n (by omega), h₂, h₀] at h
    dsimp only [E]
    linear_combination h
  have hdvd (n : ℕ) (hn : n + 3 < L) : P (n + 3) ∣ g * E n := by
    have hgcd : Int.gcd (P (n + 3)) (P (n + 1)) = Int.gcd x y := by
      simpa only [show n + 3 - 2 = n + 1 by omega] using
        int_gcd_gibonacciNumber_sub_two x y (n + 3) (by omega)
    have hE : P (n + 3) ∣ P (n + 1) * E n := ⟨_, (hrelation n hn).symm⟩
    change P (n + 3) ∣ (Int.gcd x y : ℤ) * E n
    rw [← hgcd, Int.gcd_eq_gcd_ab, add_mul, mul_right_comm _ _ (E n), mul_right_comm _ _ (E n)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hE _)
  have htail (n : ℕ) (hn : N ≤ n) (hnL : n + 3 < L) : E n = 0 := by
    have hbound (i : ℕ) (hi : N ≤ i) (hin : i ≤ n + 2) :
        |(R i : ℝ)| ≤ (3 / A) * B ^ 2 * r ^ (n + 2) :=
      (hquot i hi (by omega)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr hin) (by positivity))
    obtain ⟨h₀l, h₀u⟩ := abs_le.mp (hbound n hn (by omega))
    obtain ⟨h₁l, h₁u⟩ := abs_le.mp (hbound (n + 1) (by omega) (by omega))
    obtain ⟨h₂l, h₂u⟩ := abs_le.mp (hbound (n + 2) (by omega) le_rfl)
    have hE : |(E n : ℝ)| ≤ 4 * ((3 / A) * B ^ 2 * r ^ (n + 2)) := by
      dsimp only [E]
      push_cast
      exact abs_le.mpr ⟨by linarith only [h₀u, h₁l, h₂u], by linarith only [h₀l, h₁u, h₂l]⟩
    have hlt : |((g * E n : ℤ) : ℝ)| < |(P (n + 3) : ℝ)| := calc
      _ = |(g : ℝ)| * |(E n : ℝ)| := by rw [Int.cast_mul, abs_mul]
      _ ≤ B * (4 * ((3 / A) * B ^ 2 * r ^ (n + 2))) :=
        mul_le_mul hgB hE (abs_nonneg _) hB.le
      _ < A / B * φ ^ n := hsmall n hn
      _ ≤ A / B * φ ^ (n + 3) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)) (div_pos hA hB).le
      _ ≤ _ := hlower (n + 3) (by omega)
    have hz := Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr (hdvd n hnL))
      (by exact_mod_cast hlt)
    exact (mul_eq_zero.mp hz).resolve_left hg
  have hstep (n : ℕ) (hn : N ≤ n) (hnL : n + 3 < L) :
      R (n + 3) = R (n + 2) + R n := by
    have h := hrelation n hnL
    rw [htail n hn hnL, mul_zero] at h
    have := (mul_eq_zero.mp h).resolve_left (hrun (n + 3) hnL).1
    omega
  have hzero (n : ℕ) (hn : N ≤ n) (hnL : n + 5 < L) : Q n = 0 := by
    have e₀ := htail n hn (by omega)
    have e₁ := htail (n + 1) (by omega) (by omega)
    have e₂ := htail (n + 2) (by omega) (by omega)
    have s₀ := hstep n hn (by omega)
    have s₁ := hstep (n + 1) (by omega) (by omega)
    norm_num only [E, Nat.add_assoc] at e₀ e₁ e₂ s₁
    have hz : R n = 0 := by omega
    rw [hR n (by omega), hz, mul_zero]
  exact initial_zero_of_three_zero a b c N (hzero N le_rfl (by omega))
    (hzero (N + 1) (by omega) (by omega)) (hzero (N + 2) (by omega) (by omega))

@[expose] public section

/-- **Divisibility runs have logarithmic length.** There is a real constant $C > 0$ such that for
every natural number $B \ge 2$, all integers $x, y, a, b, c \in [-B, B]$ with $(x, y) \ne (0, 0)$
and $(a, b, c) \ne (0, 0, 0)$, and every natural number $L$ such that $(x, y, a, b, c)$ has a
divisibility run of length at least $L$, we have $L \le C \log B$. Here a divisibility run of
length at least $L$ means that for every $i < L$ the Gibonacci number $P_i$ with $P_0 = x$,
$P_1 = y$ is nonzero and divides the generalized Tribonacci number $Q_i$ with $Q_0 = a$,
$Q_1 = b$, $Q_2 = c$.

In the paper's notation this is $E(B) \le C \log B$, where $E(B)$ is the maximal run length
over these configurations.

Source: Smirnov, *Finite Divisibility Runs Between Generalized Fibonacci and
Tribonacci Sequences*, INTEGERS 26 (2026), Article A122, Theorem 2
(`integers-2026-A122-thm-2`). -/
public theorem divRun_length_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B → ∀ x y a b c : ℤ,
      x ∈ Set.Icc (-(B : ℤ)) B → y ∈ Set.Icc (-(B : ℤ)) B → a ∈ Set.Icc (-(B : ℤ)) B →
      b ∈ Set.Icc (-(B : ℤ)) B → c ∈ Set.Icc (-(B : ℤ)) B →
      (x, y) ≠ (0, 0) → (a, b, c) ≠ (0, 0, 0) →
      ∀ L : ℕ, IsDivRunUpTo x y a b c L → (L : ℝ) ≤ C * Real.log B := by
  obtain ⟨_, ⟨c₀, c₁, hc₀, hc₁, hP⟩, hQ⟩ := gibonacci_generalizedTribonacci_growth_bounds
  let φ := Real.goldenRatio
  have hφ : 0 < φ := Real.goldenRatio_pos
  let r : ℝ := 2 / φ
  let ρ : ℝ := r / φ
  have hρ : 0 < ρ := div_pos (div_pos (by norm_num) hφ) hφ
  have hρ1 : ρ < 1 := by
    apply (div_lt_one hφ).mpr
    apply (div_lt_iff₀ hφ).mpr
    rw [← pow_two, Real.goldenRatio_sq]
    linarith only [Real.one_lt_goldenRatio]
  let A := c₀ / 2
  have hA : 0 < A := div_pos hc₀ (by norm_num)
  let M := 12 / A ^ 2 * r ^ 2
  have hM : 0 < M := by dsimp [M, r]; positivity
  obtain ⟨T, hT, hthreshold⟩ := log_threshold c₁ hc₁
  obtain ⟨D, hD, hdecay⟩ := polynomial_decay_log M ρ hM hρ hρ1
  let K := T + D
  have hK : 0 < K := add_pos hT hD
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := K + 8 / Real.log 2
  have hC : 0 < C := add_pos hK (div_pos (by norm_num) h2)
  let f (t : ℝ) := t ^ 3 - t ^ 2 - t - 1
  have hf : Continuous f := ((continuous_id.pow 3).sub (continuous_id.pow 2) |>.sub
    continuous_id).sub continuous_const
  obtain ⟨τ, hτ, hτ₀⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f])
  have hτeq : τ ^ 3 = τ ^ 2 + τ + 1 := by dsimp [f] at hτ₀; linarith only [hτ₀]
  refine ⟨C, hC, fun B hB x y a b c hx hy ha hb hc hxy habc L hrun => ?_⟩
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := by linarith
  have hlog : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hBR
  have hlogp : 0 < Real.log B := h2.trans_le hlog
  have hbounded (z : ℤ) (hz : z ∈ Set.Icc (-(B : ℤ)) B) : |(z : ℝ)| ≤ B := by
    have h : |z| ≤ (B : ℤ) := abs_le.mpr hz
    exact_mod_cast h
  have hxB := hbounded x hx
  have hyB := hbounded y hy
  let S : ℝ := |(x : ℝ)| + |(y : ℝ)|
  have hS : 0 < S := by
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun h => hxy (by simp [hx0, h])
      exact add_pos_of_nonneg_of_pos (abs_nonneg _)
        (abs_pos.mpr (by exact_mod_cast hy0))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (by exact_mod_cast hx0)) (abs_nonneg _)
  have hSB : S ≤ 2 * (B : ℝ) := by dsimp [S]; linarith only [hxB, hyB]
  let N := ⌈K * Real.log B⌉₊
  have hN : K * Real.log B ≤ (N : ℝ) := Nat.le_ceil _
  have hNlt : (N : ℝ) < K * Real.log B + 1 := Nat.ceil_lt_add_one (by positivity)
  have hTn (n : ℕ) (hn : N ≤ n) : T * Real.log B ≤ (n : ℝ) := by
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hTK : T * Real.log B ≤ K * Real.log B := by dsimp [K]; nlinarith only [hD, hlogp]
    exact hTK.trans (hN.trans hnR)
  have hDn (n : ℕ) (hn : N ≤ n) : D * Real.log B ≤ (n : ℝ) := by
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hDK : D * Real.log B ≤ K * Real.log B := by dsimp [K]; nlinarith only [hT, hlogp]
    exact hDK.trans (hN.trans hnR)
  have hlower (n : ℕ) (hn : N ≤ n) : A / (B : ℝ) * φ ^ n ≤
      |(gibonacciNumber x y n : ℝ)| := by
    have hlogS : Real.log S + 1 ≤ Real.log (2 * (B : ℝ)) + 1 := by
      linarith only [Real.log_le_log hS hSB]
    have hth : c₁ * (Real.log S + 1) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlogS hc₁.le).trans
        ((hthreshold B hB).trans (hTn n hn))
    calc
      A / (B : ℝ) * φ ^ n = c₀ * φ ^ n / (2 * (B : ℝ)) := by dsimp [A]; ring
      _ ≤ c₀ * φ ^ (n + 1) / (2 * (B : ℝ)) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Real.one_lt_goldenRatio.le
          (by omega)) hc₀.le) (by positivity)
      _ ≤ c₀ * φ ^ (n + 1) / S := div_le_div_of_nonneg_left (by positivity) hS hSB
      _ ≤ _ := hP x y hxy n hth
  have hupper (n : ℕ) : |(generalizedTribonacci a b c n : ℝ)| ≤ 3 * (B : ℝ) * (2 : ℝ) ^ n :=
    (hQ τ hτeq a b c n).trans (mul_le_mul
      (by linarith only [hbounded a ha, hbounded b hb, hbounded c hc])
      (pow_le_pow_left₀ (zero_le_one.trans hτ.1) hτ.2 n)
      (pow_nonneg (zero_le_one.trans hτ.1) n) (by positivity))
  have hsmall (n : ℕ) (hn : N ≤ n) :
      (B : ℝ) * (4 * ((3 / A) * (B : ℝ) ^ 2 * r ^ (n + 2))) < A / (B : ℝ) * φ ^ n := by
    have hd := hdecay B hB n (hDn n hn)
    have heq : (B : ℝ) * (4 * ((3 / A) * (B : ℝ) ^ 2 * r ^ (n + 2))) =
        (M * (B : ℝ) ^ 4 * ρ ^ n) * (A / (B : ℝ) * φ ^ n) := by
      dsimp [M, ρ, r]
      simp only [div_pow, pow_add]
      field_simp [hA.ne', hBp.ne', hφ.ne', (pow_pos hφ n).ne']
      ring
    rw [heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hd (mul_pos (div_pos hA hBp)
      (pow_pos hφ n))
  have hL : L ≤ N + 7 := by
    by_contra h
    exact habc (zero_of_long_run (B : ℝ) A hBp hA x y a b c hxB N L
      (by omega) hrun hlower hupper hsmall)
  have h8 : (8 : ℝ) ≤ 8 / Real.log 2 * Real.log B := by
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 8 / Real.log 2)
    rwa [div_mul_cancel₀ _ h2.ne'] at h
  calc
    (L : ℝ) ≤ (N : ℝ) + 7 := by exact_mod_cast hL
    _ ≤ K * Real.log B + 8 := by linarith only [hNlt]
    _ ≤ C * Real.log B := by dsimp [C]; nlinarith only [h8]

end

end MetaMathlibExt
