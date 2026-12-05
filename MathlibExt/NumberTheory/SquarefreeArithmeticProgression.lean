/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squarefree integers in an arithmetic progression

Möbius inversion replaces the squarefree condition by a sum over square divisors. The intersection
of a fixed residue class with the multiples of a square is either empty or one residue class
modulo the least common multiple.

For each square divisor, counting a residue class gives a limit with denominator the least
common multiple. The reciprocal-square bound permits passage to the infinite sum, whose Euler
product reduces to the zeta factor and the local factors at the primes dividing the modulus.

## References

* Satyabrat Sahoo and Shanta Laishram,
  [*Generalized Fruit Diophantine Equation over Number Fields*][sahoo-laishram],
  INTEGERS 26 (2026), Article A21, Theorem 3 (statement).
* The square-divisor inversion adapts the proof in
  `MathlibExt.NumberTheory.SquarefreeOneModEight`.

[sahoo-laishram]: https://math.colgate.edu/~integers/aa21/aa21.pdf
-/

open Finset Filter Topology

namespace MetaMathlibExt
namespace SquarefreeAP

private def squareMultipleCount (r : ℤ) (N d X : ℕ) : ℕ :=
  ((Icc 1 X).filter fun t : ℕ => (t : ℤ) ≡ r [ZMOD N] ∧ d ^ 2 ∣ t).card

private lemma icc_eq_ioc (X : ℕ) : Icc 1 X = Ioc 0 X := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

-- The congruences share one residue modulo the lcm, if their residues agree modulo the gcd.
private lemma exists_mul_residue {r : ℤ} {q N : ℕ} (hq : 0 < q) (hN : 0 < N)
    (hr : (↑(q.gcd N) : ℤ) ∣ r) :
    ∃ a : ℕ, ∀ t : ℕ, ((t : ℤ) ≡ r [ZMOD N] ∧ q ∣ t) ↔ t ≡ a [MOD q.lcm N] := by
  obtain ⟨j, hj⟩ := hr
  let x : ℤ := (q : ℤ) * Nat.gcdA q N * j
  have hxN : x ≡ r [ZMOD N] := by
    rw [hj]
    exact (Int.gcd_a_modEq q N).mul_right j
  have hxq : x ≡ 0 [ZMOD q] :=
    Int.modEq_zero_iff_dvd.mpr ⟨Nat.gcdA q N * j, by simp [x, mul_assoc]⟩
  let L := q.lcm N
  have hL : 0 < L := Nat.lcm_pos hq hN
  let a := (x % (L : ℤ)).toNat
  have ha : (a : ℤ) ≡ x [ZMOD L] := by
    change ((x % (L : ℤ)).toNat : ℤ) ≡ x [ZMOD L]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL.ne'))]
    exact Int.mod_modEq _ _
  have modEq_congr {s b c n : ℤ} (h : b ≡ c [ZMOD n]) :
      s ≡ b [ZMOD n] ↔ s ≡ c [ZMOD n] :=
    ⟨fun hs => hs.trans h, fun hs => hs.trans h.symm⟩
  refine ⟨a, fun t => ?_⟩
  rw [← Int.natCast_modEq_iff, modEq_congr ha]
  have hq' : q ∣ t ↔ (t : ℤ) ≡ 0 [ZMOD q] := by
    rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
  rw [hq', ← modEq_congr hxN, ← modEq_congr hxq, and_comm]
  simpa [L, Int.lcm] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := (t : ℤ)) (b := x) (m := q) (n := N))

private lemma squareMultipleCount_eq_zero {r : ℤ} {N d : ℕ}
    (h : ¬ (↑((d ^ 2).gcd N) : ℤ) ∣ r) (X : ℕ) : squareMultipleCount r N d X = 0 := by
  unfold squareMultipleCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨_, htr, hdt⟩ := mem_filter.mp ht
  have hq : (t : ℤ) ≡ 0 [ZMOD ((d ^ 2).gcd N : ℕ)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact_mod_cast (Nat.gcd_dvd_left (d ^ 2) N).trans hdt
  have hN : (t : ℤ) ≡ r [ZMOD ((d ^ 2).gcd N : ℕ)] :=
    htr.of_dvd (by exact_mod_cast Nat.gcd_dvd_right (d ^ 2) N)
  exact h (Int.modEq_zero_iff_dvd.mp (hN.symm.trans hq))

private lemma squareMultipleCount_le (r : ℤ) (N d X : ℕ) :
    squareMultipleCount r N d X ≤ X / d ^ 2 := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  unfold squareMultipleCount
  rw [icc_eq_ioc]
  exact card_le_card fun n hn => mem_filter.mpr
    ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩

-- At most one endpoint correction occurs when a fixed progression is counted to X.
private lemma residue_count_error (a L X : ℕ) (hL : 0 < L) :
    |(((Ioc 0 X).filter fun t : ℕ => t ≡ a [MOD L]).card : ℝ) - (X : ℝ) / L| ≤ 1 := by
  let u : ℚ := (0 - a) / L
  let v : ℚ := ((X : ℚ) - a) / L
  have huv : u ≤ v := by
    dsimp [u, v]
    gcongr
    exact Nat.cast_nonneg X
  have hfloor := Nat.Ioc_filter_modEq_card 0 X hL a
  change (((Ioc 0 X).filter fun t : ℕ => t ≡ a [MOD L]).card : ℤ) =
    max (⌊v⌋ - ⌊u⌋) 0 at hfloor
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono huv))] at hfloor
  have hc : (((Ioc 0 X).filter fun t : ℕ => t ≡ a [MOD L]).card : ℝ) =
      (⌊v⌋ : ℝ) - (⌊u⌋ : ℝ) := by exact_mod_cast hfloor
  have hu₁ : (⌊u⌋ : ℝ) ≤ (u : ℝ) := by exact_mod_cast Int.floor_le u
  have hu₂ : (u : ℝ) < (⌊u⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one u
  have hv₁ : (⌊v⌋ : ℝ) ≤ (v : ℝ) := by exact_mod_cast Int.floor_le v
  have hv₂ : (v : ℝ) < (⌊v⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one v
  have he : (v : ℝ) - (u : ℝ) = (X : ℝ) / L := by
    push_cast [u, v]
    rw [← sub_div]
    ring
  rw [hc, ← he, abs_le]
  constructor <;> linarith

private lemma tendsto_residue_count (a L : ℕ) (hL : 0 < L) :
    Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun t : ℕ => t ≡ a [MOD L]).card : ℝ) / X)
      atTop (𝓝 (1 / (L : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
  refine ⟨B, fun X hX => ?_⟩
  have hx : 1 / ε < (X : ℝ) := hB.trans_le (by exact_mod_cast hX)
  have hx₀ : 0 < (X : ℝ) := (by positivity : 0 < 1 / ε).trans hx
  have hl₀ : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hεx : 1 < ε * (X : ℝ) := by
    simpa only [mul_comm ε (X : ℝ)] using (div_lt_iff₀ hε).mp hx
  rw [Real.dist_eq, show 1 / (L : ℝ) = ((X : ℝ) / L) / X by field_simp [hx₀.ne', hl₀],
    ← sub_div, abs_div, abs_of_pos hx₀, div_lt_iff₀ hx₀]
  exact (residue_count_error a L X hL).trans_lt hεx

private lemma tendsto_squareMultipleCount (r : ℤ) {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    Tendsto (fun X : ℕ => (squareMultipleCount r N d X : ℝ) / X) atTop
      (𝓝 (if (↑((d ^ 2).gcd N) : ℤ) ∣ r then 1 / (((d ^ 2).lcm N : ℕ) : ℝ) else 0)) := by
  by_cases hr : (↑((d ^ 2).gcd N) : ℤ) ∣ r
  · obtain ⟨a, ha⟩ := exists_mul_residue (pow_pos hd 2) hN hr
    simpa only [ite_eq_left hr, squareMultipleCount, ha, icc_eq_ioc] using
      tendsto_residue_count a ((d ^ 2).lcm N) (Nat.lcm_pos (pow_pos hd 2) hN)
  · simpa only [ite_eq_right hr, squareMultipleCount_eq_zero hr, Nat.cast_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

-- Square divisors are indexed by the divisors of the flooring square root.
private lemma squarefree_indicator {t X : ℕ} (ht : t ∈ Icc 1 X) :
    (if Squarefree t then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 X, if d ^ 2 ∣ t then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  obtain ⟨ht₀, htX⟩ := mem_Icc.mp ht
  let s := Nat.floorRoot 2 t
  have hs : s ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, by omega⟩
  have hiff : Squarefree t ↔ s = 1 := by
    constructor
    · intro h
      exact Nat.isUnit_iff.mp (h s (by simpa [s, sq] using
        (Nat.floorRoot_pow_dvd (n := 2) (a := t))))
    · intro h d hd
      apply Nat.isUnit_iff.mpr
      have hpow : d ^ 2 ∣ t := by simpa [sq] using hd
      have hds : d ∣ s := Nat.pow_dvd_iff_dvd_floorRoot.mp hpow
      exact Nat.dvd_one.mp (h ▸ hds)
  have hfilter : (Icc 1 X).filter (fun d => d ^ 2 ∣ t) = s.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp h.2, hs⟩
    · rintro ⟨h, -⟩
      have hpow : d ^ 2 ∣ t := Nat.pow_dvd_iff_dvd_floorRoot.mpr h
      have hd : d ∣ t := (dvd_pow_self d two_ne_zero).trans hpow
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd ht₀, (Nat.le_of_dvd ht₀ hd).trans htX⟩, hpow⟩
  rw [← sum_filter, hfilter]
  simp only [hiff]
  rw [← ArithmeticFunction.one_apply]
  change (1 : ArithmeticFunction ℝ) s = ∑ i ∈ s.divisors, (ArithmeticFunction.moebius i : ℝ)
  rw [← ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.coe_zeta_mul_apply]
  rfl

private lemma squarefree_count_eq_sum (r : ℤ) (N X : ℕ) :
    (((Icc 1 X).filter fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ r [ZMOD N]).card : ℝ) =
      ∑ d ∈ Icc 1 X, (ArithmeticFunction.moebius d : ℝ) * squareMultipleCount r N d X := by
  have hf : (Icc 1 X).filter (fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ r [ZMOD N]) =
      ((Icc 1 X).filter (fun t : ℕ => (t : ℤ) ≡ r [ZMOD N])).filter Squarefree := by
    ext t
    simp [and_assoc, and_left_comm, and_comm]
  rw [hf, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_congr rfl (fun t ht => squarefree_indicator (mem_filter.mp ht).1), sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, mul_comm]
  rfl

private noncomputable def squareDivisorWeight (r : ℤ) (N d : ℕ) : ℝ :=
  if (↑(Nat.gcd (d ^ 2) N) : ℤ) ∣ r then
    (ArithmeticFunction.moebius d : ℝ) * (Nat.gcd (d ^ 2) N : ℝ) / (d : ℝ) ^ 2 else 0

private lemma squareDivisorWeight_div_eq (r : ℤ) {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    squareDivisorWeight r N d / (N : ℝ) =
      (ArithmeticFunction.moebius d : ℝ) *
        (if (↑((d ^ 2).gcd N) : ℤ) ∣ r then 1 / (((d ^ 2).lcm N : ℕ) : ℝ) else 0) := by
  by_cases hr : (↑((d ^ 2).gcd N) : ℤ) ∣ r
  · have hdl : 0 < (d ^ 2).lcm N := Nat.lcm_pos (pow_pos hd 2) hN
    have hp : ((d ^ 2).gcd N : ℕ) * (d ^ 2).lcm N = d ^ 2 * N := Nat.gcd_mul_lcm _ _
    have hp' : (((d ^ 2).gcd N : ℕ) : ℝ) * (((d ^ 2).lcm N : ℕ) : ℝ) =
        (d : ℝ) ^ 2 * (N : ℝ) := by exact_mod_cast hp
    simp only [squareDivisorWeight, ite_eq_left hr]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hL' : (((d ^ 2).lcm N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdl.ne'
    field_simp [hd', hN', hL']
    linear_combination (ArithmeticFunction.moebius d : ℝ) * hp'
  · simp [squareDivisorWeight, hr]

-- Domination by reciprocal squares justifies taking the limit through the sum.
private lemma tendsto_squarefree_count (r : ℤ) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun X : ℕ =>
      (((Icc 1 X).filter fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ r [ZMOD N]).card : ℝ) / X)
      atTop (𝓝 ((∑' d : ℕ, squareDivisorWeight r N d) / (N : ℝ))) := by
  let f (X d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d : ℝ) * ((squareMultipleCount r N d X : ℝ) / X)
  have hlim (d : ℕ) : Tendsto (fun X : ℕ => f X d) atTop
      (𝓝 (squareDivisorWeight r N d / (N : ℝ))) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [f, squareDivisorWeight]
    rw [squareDivisorWeight_div_eq r hN (Nat.pos_of_ne_zero hd)]
    exact (tendsto_squareMultipleCount r hN (Nat.pos_of_ne_zero hd)).const_mul _
  have hbound (X d : ℕ) : ‖f X d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    rcases eq_or_ne X 0 with rfl | hX
    · simp [f]
    have hX' : 0 < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
    have hc : (squareMultipleCount r N d X : ℝ) ≤ (X : ℝ) / (d : ℝ) ^ 2 := calc
      _ ≤ (↑(X / d ^ 2) : ℝ) := by exact_mod_cast squareMultipleCount_le r N d X
      _ ≤ (X : ℝ) / ((d ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = _ := by rw [Nat.cast_pow]
    have hm : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (by positivity :
      0 ≤ (squareMultipleCount r N d X : ℝ) / X)]
    calc
      _ ≤ 1 * ((squareMultipleCount r N d X : ℝ) / X) := by gcongr
      _ ≤ _ := by rwa [one_mul, div_le_iff₀ hX', div_mul_eq_mul_div, one_mul]
  have ht := tendsto_tsum_of_dominated_convergence
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) hlim (.of_forall hbound)
  rw [tsum_div_const] at ht
  apply ht.congr
  intro X
  rw [tsum_eq_sum (s := Icc 1 X), squarefree_count_eq_sum]
  · simp only [f, sum_div, mul_div_assoc]
  · intro d hd
    rcases eq_or_ne d 0 with rfl | hd₀
    · simp [f]
    have hlarge : X < d := by simpa [mem_Icc, Nat.one_le_iff_ne_zero, hd₀] using hd
    have hs : X < d ^ 2 := hlarge.trans_le (Nat.le_self_pow (by decide) _)
    have hc : squareMultipleCount r N d X = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa only [Nat.div_eq_of_lt hs] using squareMultipleCount_le r N d X
    simp [f, hc]

/-! ### Multiplicativity and summability of `squareDivisorWeight` -/

/-- The weight vanishes at `0`, since `μ 0 = 0`. -/
private theorem squareDivisorWeight_zero (r : ℤ) (N : ℕ) : squareDivisorWeight r N 0 = 0 := by
  simp [squareDivisorWeight]

/-- The weight is `1` at `1`. -/
private theorem squareDivisorWeight_one (r : ℤ) (N : ℕ) : squareDivisorWeight r N 1 = 1 := by
  simp [squareDivisorWeight]

/-- The weight is multiplicative on coprime arguments: `gcd((mn)², N)` splits into the coprime
factors `gcd(m², N)` and `gcd(n², N)`, so the divisibility condition splits as well. -/
private theorem squareDivisorWeight_mul (r : ℤ) (N : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    squareDivisorWeight r N (m * n) = squareDivisorWeight r N m * squareDivisorWeight r N n := by
  have hcop2 : (m ^ 2).Coprime (n ^ 2) := hmn.pow 2 2
  have hgcd : Nat.gcd ((m * n) ^ 2) N = Nat.gcd (m ^ 2) N * Nat.gcd (n ^ 2) N := by
    rw [mul_pow, Nat.gcd_comm, Nat.Coprime.gcd_mul N hcop2, Nat.gcd_comm N, Nat.gcd_comm N]
  have hcop : (Nat.gcd (m ^ 2) N).Coprime (Nat.gcd (n ^ 2) N) :=
    (hcop2.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
  have hdvd : ((Nat.gcd (m ^ 2) N * Nat.gcd (n ^ 2) N : ℕ) : ℤ) ∣ r ↔
      ((Nat.gcd (m ^ 2) N : ℕ) : ℤ) ∣ r ∧ ((Nat.gcd (n ^ 2) N : ℕ) : ℤ) ∣ r := by
    simp only [Int.ofNat_dvd_left]
    exact ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h ↦ hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have hmu : (ArithmeticFunction.moebius (m * n) : ℝ) =
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius n : ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
  unfold squareDivisorWeight
  rw [hgcd, hmu]
  by_cases h1 : ((Nat.gcd (m ^ 2) N : ℕ) : ℤ) ∣ r
  · by_cases h2 : ((Nat.gcd (n ^ 2) N : ℕ) : ℤ) ∣ r
    · rw [ite_eq_left (hdvd.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      push_cast
      ring
    · rw [ite_eq_right fun h ↦ h2 (hdvd.1 h).2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h ↦ h1 (hdvd.1 h).1, ite_eq_right h1, zero_mul]

/-- The weight is bounded by `N / d²`, since `|μ d| ≤ 1` and `gcd(d², N) ≤ N`. -/
private theorem abs_squareDivisorWeight_le (r : ℤ) {N : ℕ} (hN : 0 < N) (d : ℕ) :
    |squareDivisorWeight r N d| ≤ (N : ℝ) * (1 / (d : ℝ) ^ 2) := by
  unfold squareDivisorWeight
  split_ifs
  · have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hgcd : (Nat.gcd (d ^ 2) N : ℝ) ≤ N := by
      exact_mod_cast Nat.le_of_dvd hN (Nat.gcd_dvd_right _ _)
    have key : |(ArithmeticFunction.moebius d : ℝ)| * (Nat.gcd (d ^ 2) N : ℝ) ≤ N :=
      calc _ ≤ 1 * (N : ℝ) := by gcongr
        _ = N := one_mul _
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2),
      mul_one_div]
    gcongr
  · rw [abs_zero]
    positivity

/-- The weight is absolutely summable. -/
private theorem summable_norm_squareDivisorWeight (r : ℤ) {N : ℕ} (hN : 0 < N) :
    Summable (fun d ↦ ‖squareDivisorWeight r N d‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun d ↦ (Real.norm_eq_abs _).trans_le (abs_squareDivisorWeight_le r hN d))
    (hasSum_zeta_two.summable.mul_left (N : ℝ))

/-- `n ↦ 1 / n²` is absolutely summable. -/
private theorem summable_norm_one_div_sq : Summable (fun n : ℕ ↦ ‖(1 : ℝ) / (n : ℝ) ^ 2‖) :=
  hasSum_zeta_two.summable.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm

/-! ### Local Euler factors -/

/-- For a prime `p`, `1 / p² < 1`; in particular the factor `1 - 1 / p²` is positive. -/
private theorem one_div_sq_lt_one {p : ℕ} (hp : p.Prime) : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [div_lt_one (by positivity)]
  nlinarith

/-- The local factor of the weight at a prime `p` is `1 + w(p)`: the weight vanishes at `p ^ e`
for `e ≥ 2`, where `μ` vanishes. -/
private theorem tsum_squareDivisorWeight_prime_pow (r : ℤ) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, squareDivisorWeight r N (p ^ e) = 1 + squareDivisorWeight r N p := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      squareDivisorWeight_one]
  · intro e he
    have he2 : 2 ≤ e := by
      simp only [Finset.mem_range, not_lt] at he
      exact he
    have hmu : ArithmeticFunction.moebius (p ^ e) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    simp [squareDivisorWeight, hmu]

/-- The local factor of `n ↦ 1 / n²` at a prime `p` is the geometric series `(1 - 1 / p²)⁻¹`. -/
private theorem tsum_one_div_sq_prime_pow {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ^ 2 = (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  have hterm : ∀ e : ℕ, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ^ 2 = (1 / (p : ℝ) ^ 2) ^ e := by
    intro e
    rw [Nat.cast_pow, one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [hterm]
  exact tsum_geometric_of_lt_one (by positivity) (one_div_sq_lt_one hp)

/-- At a prime `p ∤ N` the weight is `-1 / p²`. -/
private theorem squareDivisorWeight_prime_of_not_dvd (r : ℤ) {N p : ℕ} (hp : p.Prime)
    (hpN : ¬p ∣ N) : squareDivisorWeight r N p = -1 / (p : ℝ) ^ 2 := by
  have hg : Nat.gcd (p ^ 2) N = 1 :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have hc : ((Nat.gcd (p ^ 2) N : ℕ) : ℤ) ∣ r := by
    rw [hg, Nat.cast_one]
    exact one_dvd r
  rw [squareDivisorWeight, ite_eq_left hc, hg, ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

/-- At a prime `p ∣ N` the factor `1 + w(p)` is `1 - 1 / p` when `p ∤ N / gcd(r, N)` (that is,
`p ∥ N` and `p ∣ r`) and `1` otherwise; the squarefree hypothesis on `gcd(r, N)` excludes the
case `p² ∣ N` with `p² ∣ r`. -/
private theorem one_add_squareDivisorWeight_prime_of_dvd (r : ℤ) {N p : ℕ}
    (hs : Squarefree (Int.gcd r N)) (hp : p.Prime) (hpN : p ∣ N) :
    1 + squareDivisorWeight r N p = if p ∣ N / Int.gcd r N then 1 else 1 - (p : ℝ)⁻¹ := by
  have hgdef : Int.gcd r N = Nat.gcd r.natAbs N := rfl
  have hgN : Int.gcd r N ∣ N := by
    rw [hgdef]
    exact Nat.gcd_dvd_right _ _
  have hNgM : Int.gcd r N * (N / Int.gcd r N) = N := Nat.mul_div_cancel' hgN
  have hgr : ((Int.gcd r N : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r N
  have hsq : ¬p * p ∣ Int.gcd r N := fun h ↦ hp.one_lt.ne' (Nat.isUnit_iff.mp (hs p h))
  split_ifs with hpM
  · have hnot : ¬((Nat.gcd (p ^ 2) N : ℕ) : ℤ) ∣ r := by
      intro hdiv
      have h1 : Nat.gcd (p ^ 2) N ∣ Int.gcd r N := by
        rw [hgdef]
        exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdiv) (Nat.gcd_dvd_right _ _)
      have hpg : p ∣ Int.gcd r N := (Nat.dvd_gcd (dvd_pow_self p two_ne_zero) hpN).trans h1
      have hppN : p * p ∣ N := by
        rw [← hNgM]
        exact Nat.mul_dvd_mul hpg hpM
      exact hsq ((Nat.dvd_gcd (by rw [sq]) hppN).trans h1)
    rw [squareDivisorWeight, ite_eq_right hnot, add_zero]
  · have hcop : p.Coprime (N / Int.gcd r N) := (Nat.Prime.coprime_iff_not_dvd hp).2 hpM
    have hpg : p ∣ Int.gcd r N := by
      have h : p ∣ Int.gcd r N * (N / Int.gcd r N) := by
        rw [hNgM]
        exact hpN
      exact ((Nat.Prime.dvd_mul hp).mp h).resolve_right hpM
    have hpp : ¬p * p ∣ N := by
      intro h
      have h' : p * p ∣ Int.gcd r N * (N / Int.gcd r N) := by
        rw [hNgM]
        exact h
      exact hsq ((Nat.Coprime.mul_left hcop hcop).dvd_of_dvd_mul_right h')
    have hgcd : Nat.gcd (p ^ 2) N = p := by
      obtain ⟨k, hk⟩ := hpN
      have hpk : p.Coprime k := by
        refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h ↦ hpp ?_
        rw [hk]
        exact Nat.mul_dvd_mul_left p h
      rw [hk, sq, Nat.gcd_mul_left, hpk.gcd_eq_one, mul_one]
    have hdiv : ((Nat.gcd (p ^ 2) N : ℕ) : ℤ) ∣ r := by
      rw [hgcd]
      exact (Int.natCast_dvd_natCast.mpr hpg).trans hgr
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [squareDivisorWeight, ite_eq_left hdiv, hgcd, ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    field_simp
    ring

/-! ### The totient factor -/

/-- Euler's product formula for the totient function, cast to `ℝ`. -/
private theorem totient_real (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

/-- `φ(N) = g · φ(N / g) · ∏ (1 - 1 / p)` for `g = gcd(r, N)`, the product running over the
primes `p ∣ N` with `p ∤ N / g`. -/
private theorem totient_eq_gcd_mul_totient_mul_prod (r : ℤ) {N : ℕ} (hN : 0 < N) :
    (N.totient : ℝ) = (Int.gcd r N : ℝ) * ((N / Int.gcd r N).totient : ℝ) *
      ∏ p ∈ N.primeFactors with ¬p ∣ N / Int.gcd r N, (1 - (p : ℝ)⁻¹) := by
  have hgN : Int.gcd r N ∣ N := by
    rw [show Int.gcd r N = Nat.gcd r.natAbs N from rfl]
    exact Nat.gcd_dvd_right _ _
  have hNgM : Int.gcd r N * (N / Int.gcd r N) = N := Nat.mul_div_cancel' hgN
  have hM0 : N / Int.gcd r N ≠ 0 := by
    intro h
    rw [h, mul_zero] at hNgM
    exact hN.ne hNgM
  have hfilter : {p ∈ N.primeFactors | p ∣ N / Int.gcd r N} =
      (N / Int.gcd r N).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, -, -⟩, hpM⟩
      exact ⟨hp, hpM, hM0⟩
    · rintro ⟨hp, hpM, -⟩
      exact ⟨⟨hp, hpM.trans (Nat.div_dvd_of_dvd hgN), hN.ne'⟩, hpM⟩
  have hNR : (N : ℝ) = (Int.gcd r N : ℝ) * ((N / Int.gcd r N : ℕ) : ℝ) := by
    exact_mod_cast hNgM.symm
  rw [totient_real N, totient_real (N / Int.gcd r N),
    ← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p ↦ p ∣ N / Int.gcd r N),
    hfilter, hNR]
  ring

/-! ### The Euler product -/

/-- **Euler product of the square-divisor Möbius weight.** For `N > 0` with `gcd(r, N)`
squarefree, `(1 / N) ∑_d w(d)` equals
`φ(N) / (gcd(r, N) · φ(N / gcd(r, N)) · N) · ∏_{q ∣ N} (1 - 1 / q²)⁻¹ · 6 / π²`.

The Euler product of `w` is multiplied by that of `n ↦ 1 / n²`, whose value is `ζ(2) = π² / 6`;
the product of the two local factors is `1` at every prime `p ∤ N`, so the combined product is the
finite product over the prime factors of `N`, which the totient factor then evaluates. -/
private theorem squareDivisorWeight_tsum_div (r : ℤ) (N : ℕ) (hN : 0 < N)
    (hs : Squarefree (Int.gcd r N)) :
    (∑' d : ℕ, squareDivisorWeight r N d) / (N : ℝ) =
      (N.totient : ℝ) / (Int.gcd r N * (N / Int.gcd r N).totient * N) *
        (∏ q ∈ N.primeFactors, (1 - 1 / (q : ℝ) ^ 2)⁻¹) * (6 / Real.pi ^ 2) := by
  set A : ℕ → ℝ := Set.mulIndicator {p | Nat.Prime p}
    (fun p ↦ ∑' e : ℕ, squareDivisorWeight r N (p ^ e)) with hA
  set B : ℕ → ℝ := Set.mulIndicator {p | Nat.Prime p}
    (fun p ↦ ∑' e : ℕ, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ^ 2) with hB
  have Hf : HasProd A (∑' d : ℕ, squareDivisorWeight r N d) :=
    EulerProduct.eulerProduct_hasProd_mulIndicator (f := squareDivisorWeight r N)
      (squareDivisorWeight_one r N) (squareDivisorWeight_mul r N)
      (summable_norm_squareDivisorWeight r hN) (squareDivisorWeight_zero r N)
  have Hz : HasProd B (Real.pi ^ 2 / 6) := by
    have h := EulerProduct.eulerProduct_hasProd_mulIndicator
      (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (by simp) (fun {m n} _ ↦ by push_cast; ring)
      summable_norm_one_div_sq (by simp)
    rwa [hasSum_zeta_two.tsum_eq] at h
  -- Away from the prime factors of `N`, the two local factors cancel.
  have hsupp : ∀ p ∉ N.primeFactors, A p * B p = 1 := by
    intro p hp
    by_cases hpp : p.Prime
    · have hpN : ¬p ∣ N := fun h ↦ hp (Nat.mem_primeFactors.2 ⟨hpp, h, hN.ne'⟩)
      have hne : (1 : ℝ) - 1 / (p : ℝ) ^ 2 ≠ 0 := sub_ne_zero.2 (one_div_sq_lt_one hpp).ne'
      rw [hA, hB, Set.mulIndicator_of_mem (show p ∈ {p | Nat.Prime p} from hpp),
        Set.mulIndicator_of_mem (show p ∈ {p | Nat.Prime p} from hpp),
        tsum_squareDivisorWeight_prime_pow r N hpp, tsum_one_div_sq_prime_pow hpp,
        squareDivisorWeight_prime_of_not_dvd r hpp hpN, neg_div, ← sub_eq_add_neg]
      exact mul_inv_cancel₀ hne
    · rw [hA, hB, Set.mulIndicator_of_notMem (show p ∉ {p | Nat.Prime p} from hpp),
        Set.mulIndicator_of_notMem (show p ∉ {p | Nat.Prime p} from hpp), mul_one]
  -- At the prime factors of `N`, the local factors are explicit.
  have hfac : ∀ p ∈ N.primeFactors, A p * B p =
      (if p ∣ N / Int.gcd r N then 1 else 1 - (p : ℝ)⁻¹) * (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [hA, hB, Set.mulIndicator_of_mem (show p ∈ {p | Nat.Prime p} from hpp),
      Set.mulIndicator_of_mem (show p ∈ {p | Nat.Prime p} from hpp),
      tsum_squareDivisorWeight_prime_pow r N hpp, tsum_one_div_sq_prime_pow hpp,
      one_add_squareDivisorWeight_prime_of_dvd r hs hpp (Nat.dvd_of_mem_primeFactors hp)]
  have hite : (∏ p ∈ N.primeFactors, if p ∣ N / Int.gcd r N then (1 : ℝ) else 1 - (p : ℝ)⁻¹) =
      ∏ p ∈ N.primeFactors with ¬p ∣ N / Int.gcd r N, (1 - (p : ℝ)⁻¹) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases h : p ∣ N / Int.gcd r N <;> simp [h]
  have heq := (Hf.mul Hz).unique (hasProd_prod_of_ne_finset_one hsupp)
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, hite] at heq
  -- The factors divided by are nonzero.
  have hgN : Int.gcd r N ∣ N := by
    rw [show Int.gcd r N = Nat.gcd r.natAbs N from rfl]
    exact Nat.gcd_dvd_right _ _
  have hgpos : 0 < Int.gcd r N := Int.gcd_pos_of_ne_zero_right r (by exact_mod_cast hN.ne')
  have hg0 : (Int.gcd r N : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hT0 : ((N / Int.gcd r N).totient : ℝ) ≠ 0 := by
    have hM : 0 < N / Int.gcd r N := Nat.div_pos (Nat.le_of_dvd hN hgN) hgpos
    exact_mod_cast (Nat.totient_pos.2 hM).ne'
  have hpi : Real.pi ^ 2 / 6 * (6 / Real.pi ^ 2) = 1 := by
    rw [div_mul_div_cancel₀ (by norm_num : (6 : ℝ) ≠ 0), div_self (by positivity)]
  have hS : ∑' d : ℕ, squareDivisorWeight r N d =
      (∏ p ∈ N.primeFactors with ¬p ∣ N / Int.gcd r N, (1 - (p : ℝ)⁻¹)) *
        (∏ q ∈ N.primeFactors, (1 - 1 / (q : ℝ) ^ 2)⁻¹) * (6 / Real.pi ^ 2) := by
    calc ∑' d : ℕ, squareDivisorWeight r N d
        = (∑' d : ℕ, squareDivisorWeight r N d) * (Real.pi ^ 2 / 6 * (6 / Real.pi ^ 2)) := by
          rw [hpi, mul_one]
      _ = _ := by rw [← mul_assoc, heq]
  rw [hS, totient_eq_gcd_mul_totient_mul_prod r hN, mul_div_mul_left _ _ (mul_ne_zero hg0 hT0)]
  ring

private lemma tendsto_squarefree_count_real (r : ℤ) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun X : ℝ =>
      (((Icc 1 ⌊X⌋₊).filter fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ r [ZMOD N]).card : ℝ) / X)
      atTop (𝓝 ((∑' d : ℕ, squareDivisorWeight r N d) / (N : ℝ))) := by
  have h := ((tendsto_squarefree_count r hN).comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hfloor : (⌊X⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.floor_pos.mpr hX).ne'
  dsimp only [Function.comp_def]
  field_simp

private noncomputable def densityConstant (r : ℤ) (N : ℕ) : ℝ :=
  (N.totient : ℝ) / (Int.gcd r N * (N / Int.gcd r N).totient * N) *
    (∏ q ∈ N.primeFactors, (1 - 1 / (q : ℝ) ^ 2)⁻¹) * (6 / Real.pi ^ 2)

private lemma densityConstant_pos (r : ℤ) {N : ℕ} (hN : 0 < N) :
    0 < densityConstant r N := by
  have hg : 0 < Int.gcd r N := by
    simpa [Int.gcd] using Nat.gcd_pos_of_pos_right r.natAbs hN
  have hgN : Int.gcd r N ≤ N := by
    simpa [Int.gcd] using Nat.gcd_le_right r.natAbs hN
  have htot : 0 < (N / Int.gcd r N).totient := Nat.totient_pos.mpr (Nat.div_pos hgN hg)
  have htotN : 0 < N.totient := Nat.totient_pos.mpr hN
  have hprod : 0 < ∏ q ∈ N.primeFactors, (1 - 1 / (q : ℝ) ^ 2)⁻¹ := by
    apply Finset.prod_pos
    intro q hq
    have hq₂ : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
    have hsq : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith [sq_nonneg ((q : ℝ) - 2)]
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hsq)).mpr hsq))
  unfold densityConstant
  exact mul_pos (mul_pos (div_pos (by exact_mod_cast htotN) (by positivity)) hprod)
    (by positivity)

private lemma count_equivalent_of_constant (r : ℤ) {N : ℕ} (hN : 0 < N)
    (hc : (∑' d : ℕ, squareDivisorWeight r N d) / (N : ℝ) = densityConstant r N) :
    Asymptotics.IsEquivalent atTop
      (fun X : ℝ =>
        (((Icc 1 ⌊X⌋₊).filter fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ r [ZMOD N]).card : ℝ))
      (fun X : ℝ => densityConstant r N * X) := by
  have hC := (densityConstant_pos r hN).ne'
  have hn := tendsto_squarefree_count_real r hN
  rw [hc] at hn
  have hd := hn.div_const (densityConstant r N)
  rw [div_self hC] at hd
  apply Asymptotics.isEquivalent_of_tendsto_one
  exact hd.congr fun X => by simp only [Pi.div_apply, div_div, mul_comm]

end SquarefreeAP

@[expose] public section

/-- **Square-free integers in an arithmetic progression.** Let $r \in \mathbb{Z}$ and let $N \ge 1$
be an integer such that $s = \gcd(r, N)$ is square-free. Then, as the real number $X \to \infty$,
the number of square-free integers $t$ with $1 \le t \le X$ and $t \equiv r \pmod N$ is
asymptotically equivalent to
$$
\frac{\varphi(N)}{s \, \varphi(N/s) \, N} \prod_{q \mid N} \left(1 - \frac{1}{q^2}\right)^{-1}
\frac{6}{\pi^2} X,
$$
where $\varphi$ is Euler's totient function and the product runs over the primes $q$ dividing $N$.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Theorem 3 (`integers-2026-A21-thm-3`),
quoted from their reference [2]. -/
public theorem squarefree_count_arithmeticProgression_isEquivalent (r : ℤ) (N : ℕ)
    (hN : 1 ≤ N) (hs : Squarefree (Int.gcd r N)) :
    Asymptotics.IsEquivalent atTop
      (fun X : ℝ =>
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ r [ZMOD N])).card : ℝ))
      (fun X : ℝ =>
        (N.totient : ℝ) / (Int.gcd r N * (N / Int.gcd r N).totient * N) *
          (∏ q ∈ N.primeFactors, (1 - 1 / (q : ℝ) ^ 2)⁻¹) * (6 / Real.pi ^ 2) * X) := by
  exact SquarefreeAP.count_equivalent_of_constant r hN
    (SquarefreeAP.squareDivisorWeight_tsum_div r N hN hs)

end
end MetaMathlibExt
