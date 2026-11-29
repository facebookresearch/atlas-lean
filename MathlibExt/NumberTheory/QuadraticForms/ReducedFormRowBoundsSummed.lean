/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SumIntegralComparisons
import MathlibExt.Analysis.Calculus.TrapezoidIncreasingPart
import MathlibExt.Analysis.Fourier.ParabolaCapPoisson

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SumIntegralComparisons
import MathlibExt.Analysis.Fourier.ParabolaCapPoisson
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormCapVolumesSummed

/-!
# Summing the row bounds of a reduced form

For real `ε`, `D > 0` and `y ≥ 0`,
`∑_{n ≥ 1} ∑_m (y - (m + εn/2)² - Dn²/4)_+` is at most
`πy²/(2√D) - (2/3) y^{3/2} + √D y/8 + πy/(6√D) + (2ζ(3)/π³) √(y/D)`.

## Proof

Put `R_n = y - Dn²/4` and `V = 2√(y/D)`. Row `n` vanishes unless `R_n ≥ 0`, and is then at most
`(4/3) R_n^{3/2} + √R_n/3 + ζ(3)/π³` by the lattice sums of a parabolic cap
(`MetaMathlibExt.tsum_max_sub_sq_le`); there are at most `V` such rows. The first terms add up
to at most `πy²/(2√D) - (2/3) y^{3/2} + √D y/8`
(`MetaMathlibExt.tsum_four_thirds_sqrt_max_pow_three_le`). As `v ↦ √(y - Dv²/4)_+` decreases,
`∑ √R_n ≤ ∫_0^V √(y - Dv²/4) dv = V √y ∫_0^1 √(1 - u²) du = πy/(2√D)`.
-/

@[expose] public section

namespace MetaMathlibExt

open Real Set intervalIntegral MeasureTheory

namespace ReducedFormRowBounds

variable {D y : ℝ}

-- `√(y/D) √y = y/√D` and `√(y/D) √y³ = y²/√D`.
private theorem sqrt_div_mul_sqrt (hD : 0 < D) (hy : 0 ≤ y) :
    √(y / D) * √y = y / √D := by
  rw [Real.sqrt_div' _ hD.le, div_mul_eq_mul_div, Real.mul_self_sqrt hy]

-- `∫_0^N √(y - Dv²/4)_+ = πy/(2√D)` for `N ≥ V`.
private theorem integral_sqrt_max (hD : 0 < D) (hy : 0 < y) {N : ℝ} (hN : 2 * √(y / D) ≤ N) :
    ∫ v in (0 : ℝ)..N, √(max (y - D * v ^ 2 / 4) 0) = π * y / (2 * √D) := by
  set V := 2 * √(y / D) with hVdef
  have hV : 0 < V := by positivity
  have hDV : D * V ^ 2 = 4 * y := by
    rw [hVdef, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  have hc : Continuous fun v : ℝ => √(max (y - D * v ^ 2 / 4) 0) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 V) (hc.intervalIntegrable V N)]
  have hzero : ∫ v in V..N, √(max (y - D * v ^ 2 / 4) 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v hv => ?_]
    · simp
    rw [uIcc_of_le hN] at hv
    have hv2 : V ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hV.le hv.1 2
    simp only
    rw [max_eq_right (by nlinarith), Real.sqrt_zero]
  have hresc : ∀ u : ℝ, y - D * (V * u) ^ 2 / 4 = y * (1 - u ^ 2) := fun u => by
    have : D * (V * u) ^ 2 = 4 * y * u ^ 2 := by rw [mul_pow, ← mul_assoc, hDV]
    rw [this]; ring
  have hzV : ∫ v in (0 : ℝ)..V, √(max (y - D * v ^ 2 / 4) 0) =
      V * ∫ u in (0 : ℝ)..1, √(max (y - D * (V * u) ^ 2 / 4) 0) := by
    rw [intervalIntegral.integral_comp_mul_left (fun v => √(max (y - D * v ^ 2 / 4) 0)) hV.ne',
      smul_eq_mul, mul_zero, mul_one, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  rw [hzero, add_zero, hzV,
    intervalIntegral.integral_congr (g := fun u => √y * √(1 - u ^ 2)) fun u hu => ?_]
  · rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq_zero_one, hVdef]
    have := sqrt_div_mul_sqrt hD hy.le
    rw [show 2 * √(y / D) * (√y * (π / 4)) = π / 2 * (√(y / D) * √y) by ring, this]
    field_simp
  rw [uIcc_of_le zero_le_one] at hu
  simp only
  rw [hresc, max_eq_left (mul_nonneg hy.le (by nlinarith [hu.1, hu.2])),
    Real.sqrt_mul hy.le]

-- One row: `∑_m (R - (m + β)²)_+ ≤ h(n) + √(R_+)/3 + [R ≥ 0] ζ(3)/π³`, `R = y - Dn²/4`.
private theorem row_le (ε : ℝ) (k : ℕ) :
    ∑' m : ℤ, max (y - ((m : ℝ) + ε * ((k : ℝ) + 1) / 2) ^ 2 - D * ((k : ℝ) + 1) ^ 2 / 4) 0 ≤
      4 / 3 * √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 +
        √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) / 3 +
        if 0 ≤ y - D * ((k : ℝ) + 1) ^ 2 / 4
        then (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 else 0 := by
  set R := y - D * ((k : ℝ) + 1) ^ 2 / 4 with hR
  set β := ε * ((k : ℝ) + 1) / 2
  have hrow : ∀ m : ℤ, max (y - ((m : ℝ) + β) ^ 2 - D * ((k : ℝ) + 1) ^ 2 / 4) 0 =
      max (R - ((m : ℝ) + β) ^ 2) 0 := fun m => by rw [hR]; ring_nf
  simp only [hrow]
  by_cases h0 : 0 ≤ R
  · simp only [h0, ↓reduceIte]
    rw [max_eq_left h0]
    have := tsum_max_sub_sq_le h0 β
    linarith
  · push Not at h0
    simp only [not_le.2 h0, ↓reduceIte]
    rw [tsum_congr fun m => max_eq_right (by nlinarith [sq_nonneg ((m : ℝ) + β)])]
    simp only [tsum_zero, add_zero]
    positivity

end ReducedFormRowBounds

open ReducedFormRowBounds

/-- **Summing the row bounds of a reduced form.** For real `ε`, `D > 0` and `y ≥ 0`,
$$\sum_{n \ge 1} \sum_{m \in \mathbb{Z}} \Bigl(y - \bigl(m + \tfrac{\varepsilon n}{2}\bigr)^2
  - \tfrac{D n^2}{4}\Bigr)_+ \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8}
  + \frac{\pi y}{6\sqrt D} + \frac{2\zeta(3)}{\pi^3} \sqrt{\frac yD},$$
where `x_+ = max x 0`. Here `n ≥ 1` is written `k + 1` for `k : ℕ`, `y^{3/2}` is `√y ^ 3`, and
`ζ(3)` is `∑' n : ℕ, 1 / (n + 1)^3`.

Source: recomputed; it is the sum over the rows in the proof of Oesterlé's first example,
*Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631,
Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to
the announced article [Oe]. -/
theorem tsum_tsum_max_sub_sq_sub_le (ε : ℝ) {D y : ℝ} (hD : 0 < D) (hy : 0 ≤ y) :
    ∑' k : ℕ, ∑' m : ℤ,
        max (y - ((m : ℝ) + ε * ((k : ℝ) + 1) / 2) ^ 2 - D * ((k : ℝ) + 1) ^ 2 / 4) 0 ≤
      π * y ^ 2 / (2 * √D) - 2 / 3 * √y ^ 3 + √D * y / 8 + π * y / (6 * √D) +
        2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 * √(y / D) := by
  set Z := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
  have hZ : 0 ≤ Z := tsum_nonneg fun n => by positivity
  rcases hy.eq_or_lt with rfl | hy
  · -- `y = 0`: every term vanishes
    have : ∀ k : ℕ, ∑' m : ℤ,
        max (0 - ((m : ℝ) + ε * ((k : ℝ) + 1) / 2) ^ 2 - D * ((k : ℝ) + 1) ^ 2 / 4) 0 = 0 :=
      fun k => by
        rw [tsum_congr fun m => max_eq_right (by
          nlinarith [sq_nonneg ((m : ℝ) + ε * ((k : ℝ) + 1) / 2),
            mul_pos hD (pow_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) 2)])]
        exact tsum_zero
    rw [tsum_congr this, tsum_zero]
    simp
  set V := 2 * √(y / D) with hVdef
  have hV : 0 ≤ V := by positivity
  set M := ⌈V⌉₊
  have hM : V ≤ (M : ℝ) + 1 := (Nat.le_ceil V).trans (by linarith)
  -- the rows `k ≥ M + 1` vanish
  have hvanish : ∀ k ∉ Finset.range (M + 1), ∑' m : ℤ,
      max (y - ((m : ℝ) + ε * ((k : ℝ) + 1) / 2) ^ 2 - D * ((k : ℝ) + 1) ^ 2 / 4) 0 = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hk' : (M : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h1 : V ^ 2 < ((k : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ (by linarith) hV two_ne_zero
    rw [hVdef, mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h2 : 4 * y < D * ((k : ℝ) + 1) ^ 2 := by
      have := mul_lt_mul_of_pos_left h1 hD
      rwa [show D * (2 ^ 2 * (y / D)) = 4 * y by field_simp; ring] at this
    rw [tsum_congr fun m => max_eq_right (by
      nlinarith [sq_nonneg ((m : ℝ) + ε * ((k : ℝ) + 1) / 2)])]
    exact tsum_zero
  rw [tsum_eq_sum hvanish]
  refine (Finset.sum_le_sum fun k _ => row_le (D := D) (y := y) ε k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  -- the three sums
  have hv : ∀ k ∉ Finset.range (M + 1),
      4 / 3 * √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hk' : (M : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h1 : V ^ 2 < ((k : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ (by linarith) hV two_ne_zero
    rw [hVdef, mul_pow, Real.sq_sqrt (by positivity)] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hD
    rw [show D * (2 ^ 2 * (y / D)) = 4 * y by field_simp; ring] at h2
    rw [max_eq_right (by linarith), Real.sqrt_zero]; ring
  have hS1 : ∑ k ∈ Finset.range (M + 1),
      4 / 3 * √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 ≤
        π * y ^ 2 / (2 * √D) - 2 / 3 * √y ^ 3 + √D * y / 8 := by
    have h := tsum_four_thirds_sqrt_max_pow_three_le hD hy.le
    rwa [tsum_eq_sum hv] at h
  have hS2 : ∑ k ∈ Finset.range (M + 1), √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ≤
      π * y / (2 * √D) := by
    have hanti : AntitoneOn (fun v : ℝ => √(max (y - D * v ^ 2 / 4) 0))
        (Icc 0 (0 + ((M + 1 : ℕ) : ℝ))) := fun a ha b _ hab => by
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.1 hab 2
      exact Real.sqrt_le_sqrt (max_le_max (by nlinarith) le_rfl)
    have := hanti.sum_le_integral
    rw [zero_add, integral_sqrt_max hD hy (by push_cast; exact hM)] at this
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) this
    push_cast; ring_nf
  have hS3 : ∑ k ∈ Finset.range (M + 1),
      (if 0 ≤ y - D * ((k : ℝ) + 1) ^ 2 / 4 then Z / π ^ 3 else 0) ≤ Z / π ^ 3 * V := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : (Finset.range (M + 1)).filter (fun k : ℕ => 0 ≤ y - D * ((k : ℝ) + 1) ^ 2 / 4) ⊆
        Finset.range ⌊V⌋₊ := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range]
      have h1 : ((k : ℝ) + 1) ^ 2 ≤ V ^ 2 := by
        rw [hVdef, mul_pow, Real.sq_sqrt (by positivity)]
        have : D * ((k : ℝ) + 1) ^ 2 ≤ 4 * y := by linarith [hk.2]
        rw [show (2 : ℝ) ^ 2 * (y / D) = 4 * y / D by ring, le_div_iff₀ hD]
        linarith
      have h2 : (k : ℝ) + 1 ≤ V := (pow_le_pow_iff_left₀ (by positivity) hV two_ne_zero).1 h1
      have h3 : k + 1 ≤ ⌊V⌋₊ := Nat.le_floor (by push_cast; exact h2)
      omega
    calc ((Finset.range (M + 1)).filter _).card
        ≤ ((Finset.range ⌊V⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊V⌋₊ := by rw [Finset.card_range]
      _ ≤ V := Nat.floor_le hV
  have hπ : 0 < π := Real.pi_pos
  have hsD : 0 < √D := Real.sqrt_pos.2 hD
  calc ∑ k ∈ Finset.range (M + 1), 4 / 3 * √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0) ^ 3 +
        (∑ k ∈ Finset.range (M + 1), √(max (y - D * ((k : ℝ) + 1) ^ 2 / 4) 0)) / 3 +
        ∑ k ∈ Finset.range (M + 1),
          (if 0 ≤ y - D * ((k : ℝ) + 1) ^ 2 / 4 then Z / π ^ 3 else 0)
      ≤ (π * y ^ 2 / (2 * √D) - 2 / 3 * √y ^ 3 + √D * y / 8) + π * y / (2 * √D) / 3 +
          Z / π ^ 3 * V := by gcongr
    _ = _ := by rw [hVdef]; field_simp; ring

end MetaMathlibExt
