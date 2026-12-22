/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic

/-! # A normalized sequence of dyadic harmonic sums -/

namespace MetaMathlibExt
open Finset Filter
open scoped Topology
private abbrev R :=
  ℤ_[2]

private abbrev K :=
  ℚ_[2]

private noncomputable abbrev den (i : ℕ) : R :=
  (2 * i + 1 : ℕ)

private lemma unitD (i : ℕ) : IsUnit (den i) :=
  PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_two_dvd_bit1 i)))

private noncomputable def w (i : ℕ) : R :=
  ↑(unitD i).unit⁻¹

private lemma wD (i : ℕ) : den i * w i = 1 := by
  rw [← (unitD i).unit_spec];
  exact Units.mul_inv ..

private lemma sqBlock (m : ℕ) :
    ∃ t : R, ∑ i ∈ range (2 ^ m), (w i) ^ 2 = (2 : R) ^ m * (1 + 2 * t) := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    have W : w 0 = 1 := by simpa [den] using wD 0
    simp [W]
  | succ m ih =>
    obtain ⟨t, T⟩ := ih; let N := 2 ^ m
    have diff (i : ℕ) :
      w (N + i) ^ 2 =
        w i ^ 2 + 4 * (N : R) * (-(w (N + i) * w i) * (w i - (N : R) * w (N + i) * w i)) := by
      let x := w i; let y := w (N + i); have A := wD i; have B := wD (N + i)
      have E : den (N + i) = den i + 2 * (N : R) := by dsimp [den]; push_cast; ring
      have H : y - x = -2 * (N : R) * x * y := by
        change den i * x = 1 at A;
        change den (N + i) * y = 1 at B; rw [E] at B; linear_combination x * B - y * A
      change y ^ 2 = x ^ 2 + 4 * (N : R) * (-(y * x) * (x - (N : R) * y * x));
      linear_combination (y + x - 2 * (N : R) * x * y) * H
    let f (i : ℕ) := -(w (N + i) * w i) * (w i - (N : R) * w (N + i) * w i)
    refine ⟨t + ∑ i ∈ range N, f i, ?_⟩;
    rw [pow_succ, show 2 ^ m * 2 = N + N by dsimp [N]; omega, sum_range_add]; simp_rw [diff];
    rw [sum_add_distrib, ← mul_sum, show ∑ i ∈ range N, w i ^ 2 = _ from T]; dsimp [f];
    push_cast [N]; rw [pow_succ]; ring

private lemma pairRecip (m : ℕ) :
    ∃ t : R, ∑ i ∈ range (2 ^ (m + 1)), w i = (2 : R) ^ (2 * m + 2) * (1 + 2 * t) := by
  let N := 2 ^ m; let f (i : ℕ) := w (N + (N - 1 - i))
  have E (i : ℕ) (I : i ∈ range N) : w i + f i = 4 * (N : R) * (w i * f i) := by
    have D : den i + den (N + (N - 1 - i)) = 4 * (N : R) := by
      dsimp [den];
      exact_mod_cast
        (show 2 * i + 1 + (2 * (N + (N - 1 - i)) + 1) = 4 * N by
          have := mem_range.mp I;
          omega)
    rw [← D]; dsimp [f];
    linear_combination -(w (N + (N - 1 - i))) * (wD i) - w i * (wD (N + (N - 1 - i)))
  obtain ⟨t, T⟩ := sqBlock m
  have G (i : ℕ) (I : i ∈ range N) : w i * f i = -(w i) ^ 2 + 4 * (N : R) * (w i ^ 2 * f i) :=
    by linear_combination (w i) * E i I
  let z := ∑ i ∈ range N, w i ^ 2 * f i
  have V : ∑ i ∈ range N, w i * f i = -(2 : R) ^ m * (1 + 2 * t) + 4 * (N : R) * z := by
    rw [sum_congr rfl G, sum_add_distrib, sum_neg_distrib, ← mul_sum,
      show ∑ i ∈ range N, w i ^ 2 = _ from T];
    ring
  refine ⟨-1 - t + 2 * z, ?_⟩;
  rw [pow_succ, show 2 ^ m * 2 = N + N by dsimp [N]; omega, sum_range_add, ←
    sum_range_reflect (fun i ↦ w (N + i)), ← sum_add_distrib];
  change ∑ i ∈ range N, (w i + f i) = _; rw [sum_congr rfl E, ← mul_sum, V]; push_cast [N];
  rw [show 2 * m + 2 = m + m + 2 by omega, pow_add, pow_add]; ring

private lemma normOdd (t : R) : ‖1 + 2 * t‖ = 1 := by
  have H : ‖2 * t‖ < 1 := by
    rw [norm_mul,
      show ‖(2 : R)‖ = (1 / 2 : ℝ) by simpa [one_div] using PadicInt.norm_p (p := 2)];
    linarith [PadicInt.norm_le_one t]
  rw [PadicInt.norm_add_eq_max_of_ne (by simpa using H.ne'), norm_one, max_eq_left H.le]

private noncomputable def B (n : ℕ) : R :=
  match n with
  | 0 => 0
  | n + 1 => B n + (2 : R) ^ (n + 1) * ∑ i ∈ range (2 ^ n), w i

private lemma wcoe (i : ℕ) : (w i : K) = (2 * (i : K) + 1)⁻¹ := by
  have H := congrArg (fun x : R ↦ (x : K)) (wD i); push_cast [den] at H;
  rw [show ((2 : R) : K) = 2 from PadicInt.coe_natCast 2] at H;
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using H)

private lemma harmonicEven (N : ℕ) :
    harmonic (2 * N) = harmonic N / 2 + ∑ i ∈ range N, (2 * (i : ℚ) + 1)⁻¹ := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    rw [Nat.mul_succ, show 2 * N + 2 = 2 * N + 1 + 1 by omega];
    simp only [harmonic_succ, Finset.sum_range_succ, ih]; push_cast;
    have H : (N : ℚ) + 1 ≠ 0 := by positivity
    rw [show 2 * (N : ℚ) + 1 + 1 = 2 * (N + 1) by ring, mul_inv_rev]; ring

private lemma Bcoe (n : ℕ) : (B n : K) = (2 : K) ^ n * (harmonic (2 ^ n - 1) : ℚ) := by
  induction n with
  | zero => simp [B, harmonic]
  | succ n ih =>
    have N : 0 < 2 ^ n := by positivity
    have h (t : ℕ) (H : 0 < t) : harmonic (t - 1) = harmonic t - (t : ℚ)⁻¹ := by
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero H.ne'; simp [harmonic_succ]
    rw [B, PadicInt.coe_add, PadicInt.coe_mul, ih, h (2 ^ n) N,
      h (2 ^ (n + 1)) (by positivity), show 2 ^ (n + 1) = 2 * (2 ^ n) by ring, harmonicEven];
    push_cast;
    simp only [PadicInt.coe_sum, wcoe, show ((2 : R) : K) = 2 from PadicInt.coe_natCast 2];
    field_simp; ring

private lemma inc (r : ℕ) : ‖B (r + 2) - B (r + 1)‖ = (1 / 2 : ℝ) ^ (3 * (r + 1) + 1) := by
  obtain ⟨t, T⟩ := pairRecip r
  rw [B, add_sub_cancel_left, T, norm_mul, norm_mul, normOdd, mul_one, norm_pow, norm_pow,
    show ‖(2 : R)‖ = (1 / 2 : ℝ) by simpa [one_div] using PadicInt.norm_p (p := 2), ←
    pow_add];
  congr 1; omega

private lemma distanceB (r m : ℕ) :
    ‖B (r + m + 2) - B (r + 1)‖ = (1 / 2 : ℝ) ^ (3 * (r + 1) + 1) := by
  induction m with
  | zero => simpa using inc r
  | succ m ih =>
    have A := inc (r + m + 1);
    have H : ‖B (r + m + 1 + 2) - B (r + m + 2)‖ < ‖B (r + m + 2) - B (r + 1)‖ := by
      rw [A, ih]; apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num); omega
    rw [show
        B (r + (m + 1) + 2) - B (r + 1) =
          (B (r + m + 1 + 2) - B (r + m + 2)) + (B (r + m + 2) - B (r + 1))
        by rw [show r + (m + 1) + 2 = r + m + 1 + 2 by omega]; abel,
      PadicInt.norm_add_eq_max_of_ne H.ne, max_eq_right H.le, ih]

private lemma limitB :
    ∃ L : R,
      Tendsto B atTop (𝓝 L) ∧ ∀ r : ℕ, ‖L - B (r + 1)‖ = (1 / 2 : ℝ) ^ (3 * (r + 1) + 1) := by
  obtain ⟨L, s, S, T⟩ := CompactSpace.tendsto_subseq B
  have H (r : ℕ) : ‖L - B (r + 1)‖ = (1 / 2 : ℝ) ^ (3 * (r + 1) + 1) := by
    apply tendsto_nhds_unique ((T.sub_const _).norm)
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (r + 2)] with j J;
    obtain ⟨m, M⟩ := Nat.exists_eq_add_of_le (J.trans (S.id_le j));
    change _ = ‖B (s j) - B (r + 1)‖; rw [M, show r + 2 + m = r + m + 2 by omega, distanceB]
  refine ⟨L, (tendsto_add_atTop_iff_nat 1).mp (tendsto_iff_norm_sub_tendsto_zero.mpr ?_), H⟩
  apply
    squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num));
  intro n; rw [norm_sub_rev, H]; apply pow_le_pow_of_le_one (by norm_num) (by norm_num); omega

private lemma bFive : PadicInt.toZModPow (p := 2) 16 (B 5) = 50 := by
  have E : (32 : ℚ) * harmonic 31 = 581548514594714 / 4512611027925 := by decide +kernel
  have V := Bcoe 5; change ((B 5) : K) = 32 * (harmonic 31 : ℚ) at V;
  have X := congrArg (fun z : ℚ ↦ (z : K)) E; push_cast at X
  have A : B 5 * (4512611027925 : R) = 581548514594714 := by
    apply PadicInt.coe_inj.mp;
    rw [PadicInt.coe_mul,
      show ((4512611027925 : R) : K) = 4512611027925 from PadicInt.coe_natCast _,
      show ((581548514594714 : R) : K) = 581548514594714 from PadicInt.coe_natCast _, V, X];
    field_simp
  let π := PadicInt.toZModPow (p := 2) 16; have W := congrArg π A;
  rw [map_mul, map_ofNat, map_ofNat] at W
  calc
    π (B 5) = (π (B 5) * 4512611027925) * 5501 := by
      rw [mul_assoc, show (4512611027925 : ZMod (2 ^ 16)) * 5501 = 1 by decide +kernel,
        mul_one]
    _ = _ := by rw [W]; decide +kernel

/-- **The normalized dyadic harmonic limit.**

Let $H_n=\sum_{k=1}^n1/k$. The normalized terms $2^rH_{2^r-1}$ converge in the dyadic integers
to a limit congruent to 50 modulo 65536. For every $r\ge1$ the difference from the limit
has valuation exactly $3r+1$. In particular the leading error does not cancel.

Source: Keith Conrad, [The p-adic Growth of Harmonic Sums](https://kconrad.math.uconn.edu/blurbs/gradnumthy/padicharmonicsum.pdf#page=2),
Theorem 1, second proof and Table 2. The normalized limit and the error are derived here. -/
public theorem dyadic_harmonic_normalized_limit :
    ∃ L : ℤ_[2],
      PadicInt.toZModPow 16 L = 50 ∧
        Tendsto (fun r : ℕ ↦ (2 : ℚ_[2]) ^ r * (harmonic (2 ^ r - 1) : ℚ)) atTop
            (𝓝 (L : ℚ_[2])) ∧
          ∀ r : ℕ,
            0 < r →
              let x := (L : ℚ_[2]) - (2 : ℚ_[2]) ^ r * (harmonic (2 ^ r - 1) : ℚ)
              x ≠ 0 ∧ x.valuation = 3 * (r : ℤ) + 1 := by
  obtain ⟨L, T, H⟩ := limitB
  have v (r : ℕ) : L - B (r + 1) ≠ 0 ∧ (L - B (r + 1)).valuation = 3 * (r + 1) + 1 := by
    have V := H r;
    have nz : L - B (r + 1) ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at V;
      exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (3 * (r + 1) + 1)).ne V
    refine ⟨nz, ?_⟩;
    rw [PadicInt.norm_eq_zpow_neg_valuation nz, one_div, inv_pow, ← zpow_natCast, ←
      zpow_neg] at V;
    have W := (zpow_right_inj₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)).mp V; omega
  have C : PadicInt.toZModPow (p := 2) 16 (L - B 5) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow,
      PadicInt.mem_span_pow_iff_le_valuation _ (v 4).1];
    rw [(v 4).2]
  rw [map_sub, bFive, sub_eq_zero] at C; refine ⟨L, C, ?_, ?_⟩
  · have V := (continuous_subtype_val.tendsto L).comp T; exact V.congr (fun n ↦ Bcoe n)
  · rintro (_ | r) J
    · omega
    · dsimp only; rw [← Bcoe, ← PadicInt.coe_sub];
      refine ⟨PadicInt.coe_ne_zero.mpr (v r).1, ?_⟩; rw [PadicInt.valuation_coe, (v r).2];
      push_cast; ring

/-- **The odd reciprocal block.**

The sum of the reciprocals of the odd positive integers below $2^n$ has dyadic valuation $2n-2$
for $n\ge2$. Pairing the denominators $j$ and $2^n-j$ reduces the calculation to a sum of
inverse squares. -/
public theorem dyadic_odd_reciprocal_block (m : ℕ) :
    let s : ℚ_[2] := ∑ i ∈ Finset.range (2 ^ (m + 1)), (2 * (i : ℚ_[2]) + 1)⁻¹
    s ≠ 0 ∧ s.valuation = 2 * (m : ℤ) + 2 := by
  obtain ⟨t, T⟩ := pairRecip m; let u := (1 + 2 * t : R);
  have U : IsUnit u := PadicInt.isUnit_iff.mpr (normOdd _)
  have V : u.valuation = 0 := by
    obtain ⟨b, B⟩ := U.exists_right_inv;
    have H := congrArg PadicInt.valuation B;
    rw [PadicInt.valuation_mul U.ne_zero (right_ne_zero_of_mul_eq_one B),
      PadicInt.valuation_one] at H;
    omega
  have E := congrArg (fun z : R ↦ (z : K)) T; rw [PadicInt.coe_sum] at E; simp_rw [wcoe] at E;
  rw [E]; constructor
  · exact
      PadicInt.coe_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero _ (by norm_num : (2 : R) ≠ 0)) U.ne_zero)
  · rw [PadicInt.valuation_coe,
      PadicInt.valuation_mul (pow_ne_zero _ (by norm_num : (2 : R) ≠ 0)) U.ne_zero,
      PadicInt.valuation_pow, show (2 : R).valuation = 1 from PadicInt.valuation_p, V,
      mul_one, add_zero];
    push_cast; ring

end MetaMathlibExt
