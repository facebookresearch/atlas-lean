/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Combinatorics.Enumerative.RiordanNumber
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.A005717ZeroDensity
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP


/-!
# Zero density of Riordan numbers modulo a prime

For an odd prime `p`, the theorem `riordan_zero_density` computes the natural density of the
indices of Riordan numbers divisible by `p`. The density is `1` when some central trinomial
coefficient `T_r` with `r < p` vanishes modulo `p`, and is given by the explicit digit-count
formula `D₀` otherwise. The theorem gives no density conclusion at `p = 2`. The proof relates
the alternating Catalan sum to central trinomial coefficients, then uses the trinomial
recurrence and base-prime digit counts.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 7.
-/

namespace MetaMathlibExt

@[expose] public section

open LaurentPolynomial

private theorem catalan_sub_choose (n : ℕ) :
    (catalan n : ℤ) = ((2 * n).choose n : ℤ) - ((2 * n).choose (n + 1) : ℤ) := by
  have h₁ : ((n : ℤ) + 1) * catalan n = ((2 * n).choose n : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h₂ : ((2 * n).choose (n + 1) : ℤ) * ((n : ℤ) + 1) =
      ((2 * n).choose n : ℤ) * n := by
    have h := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h
  nlinarith

private theorem catalan_constant_term (n : ℕ) :
    (((T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) ^ n) * (1 - T (-1))).coeff 0 =
      (catalan n : ℤ) := by
  have hP : (T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) =
      T (-1) * ((1 + Polynomial.X : Polynomial ℤ) ^ 2).toLaurent := by
    rw [map_pow, map_add, map_one, Polynomial.toLaurent_X, pow_two]
    simp only [mul_add, add_mul, mul_one, one_mul, ← T_add]
    norm_num
    ring
  rw [hP, mul_pow, ← map_pow, ← pow_mul, T_pow, mul_sub, mul_one]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hcoeff (k : ℕ) :
      (T (-(n : ℤ)) * ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * n)).toLaurent).coeff
        ((k : ℤ) - n) = ((2 * n).choose k : ℤ) := by
    rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
    simp only [one_mul]
    rw [show -(-(n : ℤ)) + ((k : ℤ) - n) = k by ring, coeff_toLaurent]
    change (Finsupp.mapDomain Nat.castEmbedding _ ) (Nat.castEmbedding k) = _
    rw [Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective,
      Polynomial.coeff_one_add_X_pow]
  have h0 := hcoeff n
  have h1 := hcoeff (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h1
  simp only [Int.mul_neg, Int.mul_one]
  rw [show (n : ℤ) - n = 0 by ring] at h0
  rw [show (n : ℤ) + 1 - n = 1 by ring] at h1
  rw [h0]
  nth_rw 2 [T]
  rw [AddMonoidAlgebra.coeff_mul_single_apply]
  simp only [zero_add, neg_neg, mul_one]
  rw [h1, ← catalan_sub_choose]

private theorem riordan_constant_term (n : ℕ) :
    riordanNumber n =
      ((trinomialLaurent 1 1 ^ n) * (1 - T (-1))).coeff 0 := by
  have hP : trinomialLaurent 1 1 =
      (T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) + C (-1) := by
    simp only [trinomialLaurent, map_one, one_mul]
    norm_num
    ring
  rw [hP, add_pow, Finset.sum_mul, riordanNumber_eq_sum]
  simp only [AddMonoidAlgebra.coeff_sum]
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← map_pow]
  rw [show (T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) ^ k * C ((-1 : ℤ) ^ (n - k)) *
      (n.choose k : LaurentPolynomial ℤ) * (1 - T (-1)) =
      ((T (-1) + C 2 + T 1 : LaurentPolynomial ℤ) ^ k * (1 - T (-1))) *
        C (((-1 : ℤ) ^ (n - k)) * (n.choose k : ℤ)) by
      simp only [map_mul, map_natCast]
      ring]
  rw [← single_eq_C (((-1 : ℤ) ^ (n - k)) * (n.choose k : ℤ)),
    AddMonoidAlgebra.coeff_mul_single_apply]
  simp only [neg_zero, add_zero, catalan_constant_term]
  ring

private theorem riordan_trinomial_identity (n : ℕ) :
    2 * riordanNumber n =
      3 * centralTrinomial 1 1 n -
        centralTrinomial 1 1 (n + 1) := by
  have hinv : invert (trinomialLaurent 1 1) =
      trinomialLaurent 1 1 := by
    simp [trinomialLaurent, add_comm, add_left_comm]
  have hsym : (trinomialLaurent 1 1 ^ n).coeff 1 =
      (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    simpa only [map_pow, hinv] using invert_apply (trinomialLaurent 1 1 ^ n) 1
  rw [riordan_constant_term, centralTrinomial,
    centralTrinomial, pow_succ]
  nth_rw 4 [trinomialLaurent]
  simp only [map_one, one_mul, mul_sub, mul_one, mul_add,
    AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    Finsupp.sub_apply, Finsupp.add_apply]
  simp only [T, AddMonoidAlgebra.coeff_mul_single_apply, zero_add, neg_neg, mul_one]
  rw [hsym]
  ring

private theorem riordan_eq_trinomial_sub_adjacent (n : ℕ) :
    riordanNumber n =
      centralTrinomial 1 1 n - a005717 n := by
  have hinv : invert (trinomialLaurent 1 1) =
      trinomialLaurent 1 1 := by
    simp [trinomialLaurent, add_comm, add_left_comm]
  have hsym : (trinomialLaurent 1 1 ^ n).coeff 1 =
      (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    simpa only [map_pow, hinv] using invert_apply (trinomialLaurent 1 1 ^ n) 1
  rw [riordan_constant_term, centralTrinomial, a005717]
  rw [mul_sub, mul_one]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_mul_single_apply, zero_add, neg_neg, mul_one]
  rw [hsym]

private theorem riordan_zero_of_adjacent_zeros (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ)
    (h0 : a005717 n ≡ 0 [ZMOD p])
    (h1 : a005717 (n + 1) ≡ 0 [ZMOD p])
    (h2 : a005717 (n + 2) ≡ 0 [ZMOD p]) :
    riordanNumber n ≡ 0 [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let t (i : ℕ) : ZMod p := centralTrinomial 1 1 i
  have step (i : ℕ) (hi : a005717 i ≡ 0 [ZMOD p]) : t (i + 1) = t i := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (riordan_trinomial_identity i)
    rw [riordan_eq_trinomial_sub_adjacent] at h
    have ha : (a005717 i : ZMod p) = 0 := by
      simpa only [Int.cast_zero] using (ZMod.intCast_eq_intCast_iff _ _ _).2 hi
    push_cast at h
    rw [ha] at h
    dsimp [t]
    linear_combination h
  have s0 := step n h0
  have s1 := step (n + 1) h1
  have s2 := step (n + 2) h2
  let recurrence := fun i : ℕ => congrArg (fun z : ℤ => (z : ZMod p))
    (centralTrinomial_recurrence 1 1 i)
  have e0 := recurrence n
  have e1 := recurrence (n + 1)
  push_cast at e0 e1
  simp only [one_mul, neg_mul, sub_neg_eq_add, Nat.add_assoc] at e0 e1
  change ((n : ZMod p) + 2) * t (n + 2) =
    (2 * (n : ZMod p) + 3) * t (n + 1) + 3 * ((n : ZMod p) + 1) * t n at e0
  have e1' : ((n : ZMod p) + 3) * t (n + 3) =
      (2 * (n : ZMod p) + 5) * t (n + 2) +
        3 * ((n : ZMod p) + 2) * t (n + 1) := by
    dsimp [t]
    linear_combination e1
  have s1' : t (n + 2) = t (n + 1) := by simpa only [Nat.add_assoc] using s1
  have s2' : t (n + 3) = t (n + 2) := by simpa only [Nat.add_assoc] using s2
  rw [s2', s1', s0] at e1'
  rw [s1', s0] at e0
  have ht4 : (4 : ZMod p) * t n = 0 := by linear_combination e0 - e1'
  have ht : t n = 0 := (mul_eq_zero.mp ht4).resolve_left (by
    have htwo : (2 : ZMod p) ≠ 0 := by
      exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        exact hp2 this)
    convert mul_ne_zero htwo htwo using 1; norm_num)
  rw [riordan_eq_trinomial_sub_adjacent]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have ha := (ZMod.intCast_eq_intCast_iff _ _ _).2 h0
  simp only [Int.cast_zero] at ha ⊢
  simpa only [Int.cast_sub, ha, sub_zero] using ht

open Filter Topology in
private theorem riordan_density_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hzero : ∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) :
    ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1 := by
  classical
  let A (n : ℕ) : Prop := a005717 n ≡ 0 [ZMOD p]
  let R (n : ℕ) : Prop := riordanNumber n ≡ 0 [ZMOD p]
  let : DecidablePred A := fun n => Classical.propDecidable (A n)
  let : DecidablePred R := fun n => Classical.propDecidable (R n)
  have good (n : ℕ) : A n → A (n + 1) → A (n + 2) → R n :=
    riordan_zero_of_adjacent_zeros p hp hp2 n
  have count_set (P : ℕ → Prop) (N : ℕ) :
      (({n | P n} : Set ℕ) ∩ Set.Iio N).ncard = Nat.count P N := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  have count_partition (P : ℕ → Prop) (N : ℕ) :
      Nat.count P N + Nat.count (fun n => ¬P n) N = N := by
    simp only [Nat.count_eq_card_filter_range]
    simpa only [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N) P
  have bound (N : ℕ) : Nat.count (fun n => ¬R n) N ≤
      Nat.count (fun n => ¬A n) N + Nat.count (fun n => ¬A (n + 1)) N +
        Nat.count (fun n => ¬A (n + 2)) N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hg := good N
      have indicator : (if ¬R N then 1 else 0) ≤
          (if ¬A N then 1 else 0) + (if ¬A (N + 1) then 1 else 0) +
            (if ¬A (N + 2) then 1 else 0) := by
        split_ifs <;> simp_all only [not_true_eq_false] <;> omega
      simp only [Nat.count_succ]
      omega
  have bound' (N : ℕ) : Nat.count (fun n => ¬R n) N ≤
      3 * Nat.count (fun n => ¬A n) (N + 2) := by
    have shift (d : ℕ) (hd : d ≤ 2) :
        Nat.count (fun n => ¬A (n + d)) N ≤ Nat.count (fun n => ¬A n) (N + 2) := by
      have h := Nat.count_add' (p := fun n => ¬A n) N d
      have hmono := Nat.count_monotone (fun n => ¬A n) (by omega : N + d ≤ N + 2)
      omega
    have b0 := shift 0 (by omega)
    have b1 := shift 1 (by omega)
    have b2 := shift 2 (by omega)
    simp only [Nat.add_zero] at b0
    have b := bound N
    omega
  have hA : Tendsto (fun N : ℕ => (Nat.count A N : ℝ) / N) atTop (𝓝 1) := by
    simpa only [count_set, A] using
      Set.hasDensity_nat_iff.mp ((a005717_zero_density p hp).1 hzero)
  have hB : Tendsto (fun N : ℕ => (Nat.count (fun n => ¬A n) N : ℝ) / N)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hA
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hpart : (Nat.count A N : ℝ) + Nat.count (fun n => ¬A n) N = N := by
      exact_mod_cast count_partition A N
    have hN' : (N : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have hshift : Tendsto (fun N : ℕ => N + 2) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_right N 2) tendsto_id
  have hratio : Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hBshift : Tendsto (fun N : ℕ => (Nat.count (fun n => ¬A n) (N + 2) : ℝ) / N)
      atTop (𝓝 0) := by
    have h := (hB.comp hshift).mul hratio
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNp : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp
  have hRbad : Tendsto (fun N : ℕ => (Nat.count (fun n => ¬R n) N : ℝ) / N)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds.mul hBshift :
        Tendsto (fun N : ℕ => 3 * ((Nat.count (fun n => ¬A n) (N + 2) : ℝ) / N))
          atTop (𝓝 ((3 : ℝ) * 0))))
    · intro N
      positivity
    · intro N
      dsimp only
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound' N) (Nat.cast_nonneg N)
  rw [Set.hasDensity_nat_iff]
  simp only [count_set]
  change Tendsto (fun N : ℕ => (Nat.count R N : ℝ) / N) atTop (𝓝 1)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hRbad
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hpart : (Nat.count R N : ℝ) + Nat.count (fun n => ¬R n) N = N := by
    exact_mod_cast count_partition R N
  have hN' : (N : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private theorem riordan_zero_iff (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    riordanNumber n ≡ 0 [ZMOD p] ↔
      3 * centralTrinomial 1 1 n ≡
        centralTrinomial 1 1 (n + 1) [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr (by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (riordan_trinomial_identity n)
  push_cast at h
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_zero, Int.cast_mul, Int.cast_ofNat]
  constructor
  · intro hr
    rw [hr, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro ht
    rw [ht, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left htwo

private theorem trinomial_digit_block_and_endpoint (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (K u v : ℕ) (hv : v < p ^ K) :
    centralTrinomial a b (u * p ^ K + v) ≡
        centralTrinomial a b u * centralTrinomial a b v [ZMOD p] ∧
      centralTrinomial a b (p ^ K - 1) ≡
        centralTrinomial a b (p - 1) ^ K [ZMOD p] := by
  have hz : centralTrinomial a b 0 = 1 := by
    simp [centralTrinomial, AddMonoidAlgebra.one_def,
      -LaurentPolynomial.single_eq_C_mul_T]
  let lucas := fun n : ℕ =>
    (constantTerm_linearLaurent_pow_digits a b a a b p n hp).2
  constructor
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp [hz]
    have hlen := (Nat.digits_length_le_iff hp.one_lt v).mpr hv
    have he := Nat.digits_append_zeroes_append_digits (b := p)
      (k := K - (p.digits v).length) (n := v) hp.one_lt hu
    rw [Nat.add_sub_of_le hlen] at he
    have h := lucas (u * p ^ K + v)
    rw [show u * p ^ K + v = v + p ^ K * u by ring, ← he, List.map_append,
      List.map_append, List.prod_append, List.prod_append, List.map_replicate,
      List.prod_replicate, hz, one_pow, mul_one] at h
    simpa only [mul_comm, add_comm] using h.trans ((lucas v).symm.mul (lucas u).symm)
  · have hof (J : ℕ) : Nat.ofDigits p (List.replicate J (p - 1)) = p ^ J - 1 := by
      induction J with
      | zero => simp
      | succ J ih =>
        rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
        have hpow := Nat.one_le_pow J p hp.pos
        have hmul := Nat.mul_le_mul_right p hpow
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm p (p ^ J)]
        have hp1 := hp.one_lt
        omega
    have hdigits := Nat.digits_ofDigits p hp.one_lt (List.replicate K (p - 1))
      (by intro d hd; rw [(List.mem_replicate.mp hd).2]; exact Nat.sub_lt hp.pos Nat.one_pos)
      (by intro h; rw [List.getLast_replicate]; exact Nat.sub_ne_zero_of_lt hp.one_lt)
    rw [hof] at hdigits
    simpa only [hdigits, List.map_replicate, List.prod_replicate] using lucas (p ^ K - 1)

private noncomputable def riordan_truncatedCount (p K : ℕ) : ℕ :=
  Nat.count (fun n => n + 1 < p ^ K ∧
    3 * (centralTrinomial 1 1 n : ZMod p) =
      (centralTrinomial 1 1 (n + 1) : ZMod p)) (p ^ K)

private noncomputable def riordan_digitCount (p : ℕ) (e : ZMod p) : ℕ :=
  Nat.count (fun m => 3 * (centralTrinomial 1 1 m : ZMod p) =
    e * (centralTrinomial 1 1 (m + 1) : ZMod p)) (p - 1)

private theorem riordan_truncated_recurrence (p : ℕ) (hp : p.Prime)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) (K : ℕ) :
    riordan_truncatedCount p (K + 1) = p * riordan_truncatedCount p K +
      riordan_digitCount p ((centralTrinomial 1 1 (p - 1) : ZMod p) ^ K) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let t (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  let τ := t (p - 1)
  let L := p ^ K
  have hL : 0 < L := pow_pos hp.pos K
  have ht0 : t 0 = 1 := by
    simp [t, centralTrinomial, AddMonoidAlgebra.one_def,
      -LaurentPolynomial.single_eq_C_mul_T]
  have htne (n : ℕ) : t n ≠ 0 := by
    intro h
    apply centralTrinomial_mod_prime_ne_zero 1 1 p n hp hne
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa only [Int.cast_zero] using h)
  have block (u v : ℕ) (hv : v < L) : t (u * L + v) = t u * t v := by
    have h := (trinomial_digit_block_and_endpoint 1 1 p hp K u v hv).1
    simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  have endpoint : t (L - 1) = τ ^ K := by
    have h := (trinomial_digit_block_and_endpoint 1 1 p hp K 0 0 hL).2
    simpa only [Int.cast_pow] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  have hτK : τ ^ K * τ ^ K = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm K 2, pow_mul]
    simpa only [one_pow] using congrArg (fun z : ZMod p => z ^ K) hτ
  let P (n : ℕ) : Prop := 3 * t n = t (n + 1)
  let E (d : ℕ) : Prop := 3 * t d = τ ^ K * t (d + 1)
  have interior (d w : ℕ) (hw : w + 1 < L) : P (d * L + w) ↔ P w := by
    dsimp only [P]
    rw [Nat.add_assoc, block d (w + 1) hw, block d w (by omega), mul_left_comm]
    exact ⟨mul_left_cancel₀ (htne d), congrArg (fun z => t d * z)⟩
  have carry (d : ℕ) : P (d * L + (L - 1)) ↔ E d := by
    have he : d * L + (L - 1) + 1 = (d + 1) * L := by
      rw [Nat.add_one_mul]; omega
    dsimp only [P, E]
    rw [he, block d (L - 1) (by omega)]
    have hi : t ((d + 1) * L) = t (d + 1) := by
      simpa only [Nat.add_zero, ht0, mul_one] using block (d + 1) 0 hL
    rw [hi, endpoint]
    constructor
    · intro h
      calc 3 * t d = (3 * t d) * (τ ^ K * τ ^ K) := by rw [hτK, mul_one]
        _ = τ ^ K * (3 * (t d * τ ^ K)) := by ring
        _ = τ ^ K * t (d + 1) := by rw [h]
    · intro h
      calc 3 * (t d * τ ^ K) = (3 * t d) * τ ^ K := by ring
        _ = (τ ^ K * t (d + 1)) * τ ^ K := by rw [h]
        _ = (τ ^ K * τ ^ K) * t (d + 1) := by ring
        _ = t (d + 1) := by rw [hτK, one_mul]
  have F : riordan_truncatedCount p K = Nat.count P (L - 1) := by
    rw [riordan_truncatedCount]
    change Nat.count (fun n => n + 1 < L ∧ P n) L = _
    conv_lhs => arg 2; rw [show L = L - 1 + 1 by omega]
    rw [Nat.count_succ]
    simp only [show ¬(L - 1 + 1 < L ∧ P (L - 1)) by omega, ite_false, add_zero]
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro w hw
    simp only [Finset.mem_range] at hw
    exact and_iff_right (by omega)
  let Q (n : ℕ) : Prop := n + 1 < p * L ∧ P n
  have count_block (d : ℕ) (hd : d < p) :
      Nat.count (fun w => Q (d * L + w)) L = riordan_truncatedCount p K +
        if d + 1 < p ∧ E d then 1 else 0 := by
    conv_lhs => arg 2; rw [show L = L - 1 + 1 by omega]
    rw [Nat.count_succ, F]
    congr 1
    · rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro w hw
      have hw' : w + 1 < L := by have := Finset.mem_range.mp hw; omega
      have hlt : d * L + w + 1 < p * L := by nlinarith
      simp only [Q, hlt, true_and, interior d w hw']
    · apply if_congr _ rfl rfl
      have he : d * L + (L - 1) + 1 = (d + 1) * L := by
        rw [Nat.add_one_mul]; omega
      simp only [Q, he, Nat.mul_lt_mul_right hL, carry]
  have block_sum (q : ℕ) : Nat.count Q (q * L) =
      ∑ d ∈ Finset.range q, Nat.count (fun w => Q (d * L + w)) L := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.add_mul, Nat.one_mul, Nat.count_add, ih, Finset.sum_range_succ]
  rw [riordan_truncatedCount, pow_succ']
  change Nat.count Q (p * L) = _
  rw [block_sum, Finset.sum_congr rfl (fun d hd => count_block d (Finset.mem_range.mp hd)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_boole, riordan_digitCount, Nat.count_eq_card_filter_range]
  simp only [Nat.cast_id]
  congr 2
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  dsimp only [E, τ, t]
  constructor
  · rintro ⟨_, hd, he⟩
    exact ⟨by omega, he⟩
  · rintro ⟨hd, he⟩
    exact ⟨by omega, by omega, he⟩

private theorem riordan_even_count (p : ℕ) (hp : p.Prime)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) (J : ℕ) :
    ((p : ℝ) ^ 2 - 1) * (riordan_truncatedCount p (2 * J) : ℝ) =
      ((riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) : ℝ) +
        p * riordan_digitCount p 1) * ((p : ℝ) ^ (2 * J) - 1) := by
  induction J with
  | zero => simp [riordan_truncatedCount, Nat.count_one]
  | succ J ih =>
    have he : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ (2 * J) = 1 := by
      rw [pow_mul, hτ, one_pow]
    have ho : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ (2 * J + 1) =
        (centralTrinomial 1 1 (p - 1) : ZMod p) := by
      rw [pow_succ, he, one_mul]
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by omega,
      riordan_truncated_recurrence p hp hne hτ,
      riordan_truncated_recurrence p hp hne hτ, ho, he]
    push_cast
    rw [pow_succ, pow_succ]
    linear_combination (p : ℝ) ^ 2 * ih

private theorem riordan_block_counts (p : ℕ) (hp : p.Prime)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) (K q : ℕ) :
    let P := fun n => 3 * (centralTrinomial 1 1 n : ZMod p) =
      (centralTrinomial 1 1 (n + 1) : ZMod p)
    q * riordan_truncatedCount p K ≤ Nat.count P (q * p ^ K) ∧
      Nat.count P (q * p ^ K) ≤ q * (riordan_truncatedCount p K + 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  intro P
  let L := p ^ K
  have hL : 0 < L := pow_pos hp.pos K
  let t (n : ℕ) : ZMod p := centralTrinomial 1 1 n
  have htne (n : ℕ) : t n ≠ 0 := by
    intro h
    apply centralTrinomial_mod_prime_ne_zero 1 1 p n hp hne
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa only [Int.cast_zero] using h)
  have interior (u v : ℕ) (hv : v + 1 < L) : P (u * L + v) ↔ P v := by
    have b0 := (trinomial_digit_block_and_endpoint 1 1 p hp K u v (by omega)).1
    have b1 := (trinomial_digit_block_and_endpoint 1 1 p hp K u (v + 1) hv).1
    have c0 : t (u * L + v) = t u * t v := by
      simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr b0
    have c1 : t (u * L + (v + 1)) = t u * t (v + 1) := by
      simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr b1
    change 3 * t (u * L + v) = t (u * L + v + 1) ↔ 3 * t v = t (v + 1)
    rw [Nat.add_assoc, c0, c1, mul_left_comm]
    exact ⟨mul_left_cancel₀ (htne u), congrArg (fun z => t u * z)⟩
  have single_block (u : ℕ) : riordan_truncatedCount p K ≤
      Nat.count (fun v => P (u * L + v)) L ∧
        Nat.count (fun v => P (u * L + v)) L ≤ riordan_truncatedCount p K + 1 := by
    have heq : Nat.count (fun v => P (u * L + v)) (L - 1) =
        riordan_truncatedCount p K := by
      rw [riordan_truncatedCount]
      conv_rhs => arg 2; rw [show p ^ K = (L - 1) + 1 by omega]
      rw [Nat.count_succ]
      simp only [show ¬(L - 1 + 1 < p ^ K) by omega, false_and, ite_false, add_zero]
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro v hv
      have hv' : v + 1 < L := by have := Finset.mem_range.mp hv; omega
      have hlt : v + 1 < p ^ K := hv'
      simpa only [hlt, true_and, P, t] using interior u v hv'
    have full : Nat.count (fun v => P (u * L + v)) L = riordan_truncatedCount p K +
        if P (u * L + (L - 1)) then 1 else 0 := by
      conv_lhs => arg 2; rw [show L = L - 1 + 1 by omega]
      rw [Nat.count_succ, heq]
    rw [full]
    constructor <;> split_ifs <;> omega
  induction q with
  | zero => simp
  | succ q ih =>
    change (q + 1) * riordan_truncatedCount p K ≤ Nat.count P ((q + 1) * L) ∧
      Nat.count P ((q + 1) * L) ≤ (q + 1) * (riordan_truncatedCount p K + 1)
    rw [Nat.add_one_mul q L, Nat.count_add]
    have hb := single_block q
    constructor <;> nlinarith [ih.1, ih.2, hb.1, hb.2]

private theorem riordan_count_estimates (p : ℕ) (hp : p.Prime)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (K N : ℕ) (hN : 0 < N) :
    let P := fun n => 3 * (centralTrinomial 1 1 n : ZMod p) =
      (centralTrinomial 1 1 (n + 1) : ZMod p)
    let F := (riordan_truncatedCount p K : ℝ)
    F / (p : ℝ) ^ K - F / N ≤ (Nat.count P N : ℝ) / N ∧
      (Nat.count P N : ℝ) / N ≤ (F + 1) / (p : ℝ) ^ K + (F + 1) / N := by
  intro P F
  let L := p ^ K
  have hL : 0 < L := pow_pos hp.pos K
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have lower : (N / L) * riordan_truncatedCount p K ≤ Nat.count P N :=
    (riordan_block_counts p hp hne K (N / L)).1.trans
      (Nat.count_monotone P (Nat.div_mul_le_self N L))
  have next_block : N ≤ (N / L + 1) * L := by
    have h := Nat.div_add_mod' N L
    have hm := Nat.mod_lt N hL
    rw [Nat.add_one_mul]
    omega
  have upper : Nat.count P N ≤ (N / L + 1) * (riordan_truncatedCount p K + 1) :=
    (Nat.count_monotone P next_block).trans (riordan_block_counts p hp hne K (N / L + 1)).2
  have hq : (N : ℝ) / L - 1 ≤ ((N / L : ℕ) : ℝ) := by
    have he : (N : ℝ) = ((N / L : ℕ) : ℝ) * L + (N % L : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' N L).symm
    have hm : ((N % L : ℕ) : ℝ) < L := by exact_mod_cast Nat.mod_lt N hL
    rw [div_sub_one hLr.ne', div_le_iff₀ hLr]
    linarith
  have hq' : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / L := Nat.cast_div_le
  have lower' : ((N / L : ℕ) : ℝ) * F ≤ Nat.count P N := by
    dsimp only [F]
    exact_mod_cast lower
  have upper' : (Nat.count P N : ℝ) ≤ (((N / L : ℕ) : ℝ) + 1) * (F + 1) := by
    dsimp only [F]
    exact_mod_cast upper
  simp only [← Nat.cast_pow]
  change F / L - F / N ≤ (Nat.count P N : ℝ) / N ∧
    (Nat.count P N : ℝ) / N ≤ (F + 1) / L + (F + 1) / N
  constructor
  · calc F / L - F / N = (F * ((N : ℝ) / L - 1)) / N := by field_simp
      _ ≤ (F * (N / L : ℕ)) / N := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)) hNr.le
      _ ≤ (Nat.count P N : ℝ) / N :=
        div_le_div_of_nonneg_right (by simpa only [mul_comm] using lower') hNr.le
  · calc (Nat.count P N : ℝ) / N ≤ (((N / L : ℕ) : ℝ) + 1) * (F + 1) / N :=
          div_le_div_of_nonneg_right upper' hNr.le
      _ ≤ ((N : ℝ) / L + 1) * (F + 1) / N := by gcongr
      _ = (F + 1) / L + (F + 1) / N := by field_simp

open Filter Topology in
private theorem riordan_density_formula (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hne : ∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]))
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) :
    ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity
      (((riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) : ℝ) +
        p * riordan_digitCount p 1) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))) := by
  classical
  let P (n : ℕ) : Prop := 3 * (centralTrinomial 1 1 n : ZMod p) =
    (centralTrinomial 1 1 (n + 1) : ZMod p)
  let D : ℝ := ((riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) : ℝ) +
    p * riordan_digitCount p 1) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hden : (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub hp.one_le]
    push_cast
    ring
  have hden0 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hcount (J : ℕ) : (riordan_truncatedCount p (2 * J) : ℝ) =
      D * ((p : ℝ) ^ (2 * J) - 1) := by
    dsimp only [D]
    rw [hden, div_mul_eq_mul_div, eq_div_iff hden0.ne']
    linear_combination riordan_even_count p hp hne hτ J
  have hsets : ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ) = {n | P n} := by
    ext n
    simp only [Set.mem_ofPred_eq, riordan_zero_iff p hp hp2 n]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul, Int.cast_ofNat, P]
  have count_set (N : ℕ) : (({n | P n} : Set ℕ) ∩ Set.Iio N).ncard = Nat.count P N := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  rw [hsets, Set.hasDensity_nat_iff]
  simp only [count_set]
  change Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / N) atTop (𝓝 D)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((D + 1) / (D - a))
      (show (1 : ℝ) < (p : ℝ) ^ 2 by nlinarith)
    rw [← pow_mul] at hJ
    have hM : (0 : ℝ) < (p : ℝ) ^ (2 * J) := by positivity
    have hbig : D + 1 < (p : ℝ) ^ (2 * J) * (D - a) :=
      (div_lt_iff₀ (by linarith : 0 < D - a)).mp hJ
    have hal : a < (riordan_truncatedCount p (2 * J) : ℝ) / (p : ℝ) ^ (2 * J) := by
      rw [lt_div_iff₀ hM, hcount]
      nlinarith
    have hlimit : Tendsto (fun N : ℕ =>
        (riordan_truncatedCount p (2 * J) : ℝ) / (p : ℝ) ^ (2 * J) -
          (riordan_truncatedCount p (2 * J) : ℝ) / N) atTop
        (𝓝 ((riordan_truncatedCount p (2 * J) : ℝ) / (p : ℝ) ^ (2 * J))) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_div_atTop_nhds_zero_nat (riordan_truncatedCount p (2 * J) : ℝ))
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hlimit).1 a hal] with N hN hbound
    exact hbound.trans_le (riordan_count_estimates p hp hne (2 * J) N hN).1
  · intro a ha
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((D + 1) / (a - D))
      (show (1 : ℝ) < (p : ℝ) ^ 2 by nlinarith)
    rw [← pow_mul] at hJ
    have hM : (0 : ℝ) < (p : ℝ) ^ (2 * J) := by positivity
    have hbig : D + 1 < (p : ℝ) ^ (2 * J) * (a - D) :=
      (div_lt_iff₀ (by linarith : 0 < a - D)).mp hJ
    have hua : ((riordan_truncatedCount p (2 * J) : ℝ) + 1) / (p : ℝ) ^ (2 * J) < a := by
      rw [div_lt_iff₀ hM, hcount]
      nlinarith
    have hlimit : Tendsto (fun N : ℕ =>
        ((riordan_truncatedCount p (2 * J) : ℝ) + 1) / (p : ℝ) ^ (2 * J) +
          ((riordan_truncatedCount p (2 * J) : ℝ) + 1) / N) atTop
        (𝓝 (((riordan_truncatedCount p (2 * J) : ℝ) + 1) / (p : ℝ) ^ (2 * J))) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat ((riordan_truncatedCount p (2 * J) : ℝ) + 1))
    filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hlimit).2 a hua] with N hN hbound
    exact (riordan_count_estimates p hp hne (2 * J) N hN).2.trans_lt hbound

private theorem riordan_density_lower_bound (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1) :
    1 / ((p - 1 : ℕ) : ℝ) ≤
      (((riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) : ℝ) +
        p * riordan_digitCount p 1) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))) := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  have hC : 1 ≤ riordan_digitCount p 1 := by
    rw [riordan_digitCount, Nat.count_eq_card_filter_range]
    apply Finset.one_le_card.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simp only [show 1 + 1 = 2 by rfl, h1, h2, Int.cast_one, Int.cast_ofNat, mul_one, one_mul]
  have hB : 1 ≤ riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) := by
    rcases sq_eq_one_iff.mp hτ with hplus | hminus
    · rw [hplus]
      exact hC
    · rw [riordan_digitCount, Nat.count_eq_card_filter_range]
      apply Finset.one_le_card.mpr
      refine ⟨p - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      have hr := congrArg (fun z : ℤ => (z : ZMod p))
        (centralTrinomial_recurrence 1 1 (p - 2))
      rw [show p - 2 + 2 = p by omega] at hr
      rw [show p - 2 + 1 = p - 1 by omega] at hr ⊢
      push_cast at hr
      rw [Nat.cast_sub hp.two_le, ZMod.natCast_self] at hr
      norm_num [hminus] at hr ⊢
      linear_combination hr
  have hBr : (1 : ℝ) ≤ riordan_digitCount p
      (centralTrinomial 1 1 (p - 1) : ZMod p) := by exact_mod_cast hB
  have hCr : (1 : ℝ) ≤ riordan_digitCount p 1 := by exact_mod_cast hC
  have hsub : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [le_div_iff₀ (by positivity :
    (0 : ℝ) < ((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))]
  have he : (1 / ((p - 1 : ℕ) : ℝ)) * (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) =
      (p + 1 : ℝ) := by field_simp
  rw [he]
  nlinarith

/-- **Zero density of Riordan numbers modulo a prime.** Let $p$ be a prime, and write $r_n$ for the
Riordan numbers and $T_m = T^{(1,1)}_m$ for the central trinomial coefficients. If
$T_m \equiv 0 \pmod p$ for some $m < p$, then the set of $n \in \mathbb{N}$ with
$r_n \equiv 0 \pmod p$ has natural density $1$. If instead $T_m \not\equiv 0 \pmod p$ for every
$m < p$ and $p > 2$, let $B$ be the number of $m < p - 1$ with
$3 T_m \equiv T_{p-1} T_{m+1} \pmod p$ and let $C$ be the number of $m < p - 1$ with
$3 T_m \equiv T_{m+1} \pmod p$; then this set has natural density
$$D_0 = \frac{B + pC}{(p-1)(p+1)},$$
and $D_0 \ge \frac{1}{p-1}$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 7. -/
public theorem riordan_zero_density
    (p : ℕ) (hp : p.Prime) :
    ((∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) →
      ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1) ∧
    ((∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) → 2 < p →
      let D₀ :=
        ((((Finset.range (p - 1)).filter (fun m =>
            3 * centralTrinomial 1 1 m ≡
              centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) +
          p * (((Finset.range (p - 1)).filter (fun m =>
            3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ)) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
      ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
        1 / ((p - 1 : ℕ) : ℝ) ≤ D₀)
    := by
  constructor
  · intro hzero
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨r, hr, h⟩ := hzero
      interval_cases r
      · have ht : centralTrinomial 1 1 0 = 1 := by
          simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
        rw [ht] at h
        exact absurd h (by decide)
      · have ht : centralTrinomial 1 1 1 = 1 := by
          simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
        rw [ht] at h
        exact absurd h (by decide)
    exact riordan_density_one p hp hp2 hzero
  · intro hne hp2
    let : Fact p.Prime := ⟨hp⟩
    have hp3 : p ≠ 3 := by
      rintro rfl
      apply hne 2 (by norm_num)
      have ht : centralTrinomial 1 1 2 = 3 := by
        simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
      rw [ht]
      decide
    have hpgt3 : 3 < p := by omega
    have hthree : (3 : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 3 p).not.mpr (by
      intro h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    have hdisc : ¬((1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2 ≡ 0 [ZMOD p]) := by
      rw [← ZMod.intCast_eq_intCast_iff]
      norm_num
      exact hthree
    have hτ : (centralTrinomial 1 1 (p - 1) : ZMod p) ^ 2 = 1 := by
      have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc)
      simpa only [Int.cast_pow, Int.cast_one] using h
    have hB : ((Finset.range (p - 1)).filter (fun m =>
        3 * centralTrinomial 1 1 m ≡
          centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card =
        riordan_digitCount p (centralTrinomial 1 1 (p - 1) : ZMod p) := by
      rw [riordan_digitCount, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro m _
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_ofNat]
    have hC : ((Finset.range (p - 1)).filter (fun m =>
        3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card =
        riordan_digitCount p 1 := by
      rw [riordan_digitCount, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro m _
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_ofNat, one_mul]
    have hd := riordan_density_formula p hp (by omega) hne hτ
    have hl := riordan_density_lower_bound p hp hpgt3 hτ
    have h := And.intro hd hl
    simpa only [← hB, ← hC] using h


end

end MetaMathlibExt
