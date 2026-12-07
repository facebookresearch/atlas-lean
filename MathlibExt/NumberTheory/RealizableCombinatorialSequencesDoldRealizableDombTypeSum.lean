/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ZagierNumber
public import MathlibExt.NumberTheory.ArithmeticFunction.BinomialPowerRealizability
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.MoebiusGeometricGrowth

/-!
# Dold realizability of Domb-type sums

Domb-type sums with binomial exponent at least one satisfy prime-power congruences and grow
by a factor of at least two. Their Möbius transforms are divisible by the index and nonnegative.

Source: Geng-Rui Zhang, *Realizability of Some Combinatorial Sequences*, Journal of Integer
Sequences 27 (2024), Article 24.3.3, Theorem 15 (`jis-2024-24.3.3-thm-15`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem centralBinom_prime_modEq (p l : ℕ) (hp : p.Prime) :
    (Nat.centralBinom (l * p) : ℤ) ≡ (Nat.centralBinom l : ℤ)
      [ZMOD (p : ℤ) ^ padicValNat p (l * p)] := by
  by_cases hl : l = 0
  · simp [hl]
  have hpositive : 0 < l * p := Nat.mul_pos (Nat.pos_of_ne_zero hl) hp.pos
  have hdiv : 2 * (l * p) / p = 2 * l := by
    rw [← mul_assoc, Nat.mul_div_cancel _ hp.pos]
  have hgap : ((2 * (l * p) : ℕ) : ℤ) - l * p = ((l * p : ℕ) : ℤ) := by
    push_cast
    ring
  have h := choose_mul_prime_modEq_choose_div (2 * (l * p)) p l hp
    (dvd_mul_of_dvd_right (dvd_mul_left p l) 2) (by omega) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  rw [hdiv, hgap, padicValInt.of_nat, ← Nat.padicValNat_def] at h
  exact h.of_dvd (pow_dvd_pow (p : ℤ) (le_max_right _ _))

private theorem domb_weighted_modEq (p m n k : ℕ) (a b : ℤ) (hp : p.Prime)
    (hm : p ^ m ∣ n) (hk : 0 < k)
    (h : a ≡ b [ZMOD (p : ℤ) ^ padicValNat p k]) :
    (n.choose k : ℤ) * a ≡ (n.choose k : ℤ) * b [ZMOD (p : ℤ) ^ m] := by
  have : Fact p.Prime := ⟨hp⟩
  let e := k.factorization p
  let q := k / p ^ e
  have he : padicValNat p k = e := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def k hp]
  have hfactor : p ^ e * q = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hcop : q.Coprime p := (Nat.coprime_ordCompl hp hk.ne').symm
  have habs : (k : ℤ) * (n.choose k : ℤ) =
      (n : ℤ) * ((n - 1).choose (k - 1) : ℤ) := by
    have hnat := Nat.choose_mul (n := n) (k := k) (s := 1) hk
    simpa only [Nat.choose_one_right, Nat.cast_mul, mul_comm] using
      congrArg (fun x : ℕ => (x : ℤ)) hnat
  rw [he, ← Nat.cast_pow, Int.modEq_iff_dvd] at h
  obtain ⟨z, hz⟩ := h
  have hmul : ((p ^ m : ℕ) : ℤ) ∣
      (q : ℤ) * ((n.choose k : ℤ) * b - (n.choose k : ℤ) * a) := by
    have heq : (q : ℤ) * ((n.choose k : ℤ) * b - (n.choose k : ℤ) * a) =
        (n : ℤ) * ((n - 1).choose (k - 1) : ℤ) * z := by
      calc
        _ = ((p ^ e * q : ℕ) : ℤ) * (n.choose k : ℤ) * z := by
          rw [← mul_sub, hz]
          push_cast
          ring
        _ = _ := by rw [hfactor, habs]
    rw [heq]
    exact (Int.natCast_dvd_natCast.mpr hm).mul_right _ |>.mul_right z
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hmul
  rw [Int.modEq_iff_dvd, ← Nat.cast_pow, Int.natCast_dvd]
  exact (hcop.pow_right m).symm.dvd_of_dvd_mul_left hmul

private def dombSummand (n r s t k : ℕ) : ℤ :=
  (n.choose k : ℤ) ^ r * (Nat.centralBinom k : ℤ) ^ s *
    (Nat.centralBinom (n - k) : ℤ) ^ t

private theorem dombSummand_prime_modEq (p m n l r s t : ℕ) (hp : p.Prime)
    (hn : 0 < n) (hm : p ^ m ∣ n * p) (hl : l ≤ n) (hr : 1 ≤ r) :
    dombSummand (n * p) r s t (l * p) ≡ dombSummand n r s t l
      [ZMOD (p : ℤ) ^ m] := by
  have : Fact p.Prime := ⟨hp⟩
  have hC : ((n * p).choose (l * p) : ℤ) ≡ (n.choose l : ℤ)
      [ZMOD (p : ℤ) ^ m] := by
    by_cases he : l = n
    · simp [he]
    have h := choose_mul_prime_modEq_choose_div (n * p) p l hp (dvd_mul_left p n)
      (Nat.mul_pos hn hp.pos) (by simpa [hp.ne_zero] using he)
    rw [Nat.mul_div_cancel _ hp.pos] at h
    have hval : m ≤ padicValNat p (n * p) := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.mul_pos hn hp.pos).ne').mp hm
    exact h.of_dvd (pow_dvd_pow (p : ℤ) (hval.trans (le_max_left _ _)))
  have hA : ((n * p).choose (l * p) : ℤ) * (Nat.centralBinom (l * p) : ℤ) ^ s ≡
      ((n * p).choose (l * p) : ℤ) * (Nat.centralBinom l : ℤ) ^ s
      [ZMOD (p : ℤ) ^ m] := by
    by_cases hl0 : l = 0
    · simp [hl0]
    exact domb_weighted_modEq p m (n * p) (l * p) _ _ hp hm
      (Nat.mul_pos (Nat.pos_of_ne_zero hl0) hp.pos) ((centralBinom_prime_modEq p l hp).pow s)
  have hB : ((n * p).choose (l * p) : ℤ) *
        (Nat.centralBinom ((n - l) * p) : ℤ) ^ t ≡
      ((n * p).choose (l * p) : ℤ) * (Nat.centralBinom (n - l) : ℤ) ^ t
      [ZMOD (p : ℤ) ^ m] := by
    by_cases he : l = n
    · simp [he]
    have h := domb_weighted_modEq p m (n * p) ((n - l) * p) _ _ hp hm
      (Nat.mul_pos (Nat.sub_pos_of_lt (lt_of_le_of_ne hl he)) hp.pos)
      ((centralBinom_prime_modEq p (n - l) hp).pow t)
    rw [Nat.sub_mul, Nat.choose_symm (Nat.mul_le_mul_right p hl)] at h
    simpa only [Nat.sub_mul] using h
  have hpow : r = 1 + (r - 1) := by omega
  have hpowC : ((n * p).choose (l * p) : ℤ) ^ r =
      ((n * p).choose (l * p) : ℤ) * ((n * p).choose (l * p) : ℤ) ^ (r - 1) := by
    conv_lhs => rw [hpow, pow_add, pow_one]
  have hstep := hA.mul_right
    (((n * p).choose (l * p) : ℤ) ^ (r - 1) *
      (Nat.centralBinom ((n - l) * p) : ℤ) ^ t)
  have hstep' := hB.mul_right
    (((n * p).choose (l * p) : ℤ) ^ (r - 1) * (Nat.centralBinom l : ℤ) ^ s)
  have hfinal := (hC.pow r).mul_right
    ((Nat.centralBinom l : ℤ) ^ s * (Nat.centralBinom (n - l) : ℤ) ^ t)
  dsimp [dombSummand]
  rw [← Nat.sub_mul]
  apply Int.ModEq.trans (b := ((n * p).choose (l * p) : ℤ) ^ r *
    (Nat.centralBinom l : ℤ) ^ s * (Nat.centralBinom ((n - l) * p) : ℤ) ^ t)
  · convert hstep using 1 <;> rw [hpowC] <;> ring
  apply Int.ModEq.trans (b := ((n * p).choose (l * p) : ℤ) ^ r *
    (Nat.centralBinom l : ℤ) ^ s * (Nat.centralBinom (n - l) : ℤ) ^ t)
  · convert hstep' using 1 <;> rw [hpowC] <;> ring
  simpa only [mul_assoc] using hfinal

private theorem dombTypeSum_prime_modEq (p m n r s t : ℕ) (hp : p.Prime)
    (hn : 0 < n) (hm : p ^ m ∣ n * p) (hr : 1 ≤ r) :
    (dombTypeSum (n * p) r s t : ℤ) ≡ (dombTypeSum n r s t : ℤ)
      [ZMOD (p : ℤ) ^ m] := by
  have hzero (k : ℕ) (hk : ¬ p ∣ k) :
      dombSummand (n * p) r s t k ≡ 0 [ZMOD (p : ℤ) ^ m] := by
    have hval : padicValNat p k = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hk
    have h := domb_weighted_modEq p m (n * p) k 1 0 hp hm
      (Nat.pos_of_ne_zero (by intro he; subst k; exact hk (dvd_zero _)))
      (by simp [hval, Int.ModEq])
    simp only [mul_one, mul_zero] at h
    have hterm := ((h.pow r).mul_right ((Nat.centralBinom k : ℤ) ^ s)).mul_right
      ((Nat.centralBinom (n * p - k) : ℤ) ^ t)
    simpa [dombSummand, zero_pow (by omega : r ≠ 0)] using hterm
  let S := (Finset.range (n * p + 1)).filter (fun k => p ∣ k)
  have hfilter : (∑ k ∈ Finset.range (n * p + 1), dombSummand (n * p) r s t k) ≡
      (∑ k ∈ S, dombSummand (n * p) r s t k) [ZMOD (p : ℤ) ^ m] := by
    rw [Int.modEq_iff_dvd]
    dsimp [S]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k hk
    by_cases hpk : p ∣ k
    · simp [hpk]
    simpa [hpk] using (hzero k hpk).dvd
  have hbij : (∑ l ∈ Finset.range (n + 1), dombSummand (n * p) r s t (l * p)) =
      ∑ k ∈ S, dombSummand (n * p) r s t k := by
    apply Finset.sum_bij (fun l _ => l * p)
    · intro l hl
      have hle := Nat.mul_le_mul_right p (by simpa using hl : l ≤ n)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_left p l⟩
    · intro l _ l' _ heq
      exact Nat.mul_right_cancel hp.pos heq
    · intro k hk
      obtain ⟨hk', hpk⟩ := Finset.mem_filter.mp hk
      have hle : k ≤ n * p := by simpa using hk'
      refine ⟨k / p, ?_, Nat.div_mul_cancel hpk⟩
      have hbound : k / p ≤ n * p / p := Nat.div_le_div_right hle
      rw [Nat.mul_div_cancel _ hp.pos] at hbound
      exact Finset.mem_range.mpr (by omega)
    · intro l _
      rfl
  have hsum : (∑ l ∈ Finset.range (n + 1), dombSummand (n * p) r s t (l * p)) ≡
      (∑ l ∈ Finset.range (n + 1), dombSummand n r s t l) [ZMOD (p : ℤ) ^ m] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun l hl =>
      (dombSummand_prime_modEq p m n l r s t hp hn hm (by simpa using hl) hr).dvd)
  have h := hfilter.trans (hbij ▸ hsum)
  simpa [dombTypeSum, dombSummand, Nat.centralBinom, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow] using h

private theorem dombTypeSum_moebius_dvd (r s t n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) *
      (dombTypeSum d r s t : ℤ) := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hj
  have he : j ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hj
  let a := n / p ^ n.factorization p
  have ha : 0 < a := Nat.ordCompl_pos p hn.ne'
  have hcop : a.Coprime p := (Nat.coprime_ordCompl hp hn.ne').symm
  have hnfac : n = a * p ^ n.factorization p := by
    rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  cases hf : n.factorization p with
  | zero => simp [show j = 0 by omega]
  | succ k =>
    rw [hf] at hnfac
    rw [← Int.natCast_dvd]
    apply dvd_trans (b := (p : ℤ) ^ (k + 1))
      (by exact_mod_cast pow_dvd_pow p (show j ≤ k + 1 by omega))
    rw [hnfac]
    have hsplit :
        (∑ d ∈ (a * p ^ (k + 1)).divisors,
          (ArithmeticFunction.moebius (a * p ^ (k + 1) / d) : ℤ) *
            (dombTypeSum d r s t : ℤ)) =
        ∑ d ∈ a.divisors, ∑ i ∈ Finset.range (k + 2),
          (ArithmeticFunction.moebius (a * p ^ (k + 1) / (d * p ^ i)) : ℤ) *
            (dombTypeSum (d * p ^ i) r s t : ℤ) := by
      rw [(hcop.pow_right (k + 1)).divisors_mul, Finset.sum_map]
      change (∑ x ∈ (a.divisors ×ˢ (p ^ (k + 1)).divisors).attach,
        (ArithmeticFunction.moebius (a * p ^ (k + 1) / (x.val.1 * x.val.2)) : ℤ) *
          (dombTypeSum (x.val.1 * x.val.2) r s t : ℤ)) = _
      rw [Finset.sum_attach (f := fun x : ℕ × ℕ =>
        (ArithmeticFunction.moebius (a * p ^ (k + 1) / (x.1 * x.2)) : ℤ) *
          (dombTypeSum (x.1 * x.2) r s t : ℤ)), Finset.sum_product]
      apply Finset.sum_congr rfl
      intro d hd
      simpa only [show k + 1 + 1 = k + 2 by omega] using Nat.sum_divisors_prime_pow
        (f := fun v => (ArithmeticFunction.moebius (a * p ^ (k + 1) / (d * v)) : ℤ) *
          (dombTypeSum (d * v) r s t : ℤ)) hp
    rw [hsplit]
    apply Finset.dvd_sum
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdcop : (a / d).Coprime p :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd)
    have hquot (i : ℕ) (hi : i ≤ k + 1) :
        a * p ^ (k + 1) / (d * p ^ i) = a / d * p ^ (k + 1 - i) := by
      rw [← Nat.div_mul_div_comm hdvd (pow_dvd_pow p hi)]
      rw [Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) (Nat.pow_sub_mul_pow p hi).symm]
    have hmu (i : ℕ) (hi : i ≤ k + 1) :
        (ArithmeticFunction.moebius (a * p ^ (k + 1) / (d * p ^ i)) : ℤ) =
          (ArithmeticFunction.moebius (a / d) : ℤ) *
            (ArithmeticFunction.moebius (p ^ (k + 1 - i)) : ℤ) := by
      rw [hquot i hi]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hdcop.pow_right _)
    have hsmall :
        (∑ i ∈ Finset.range k,
          (ArithmeticFunction.moebius (a * p ^ (k + 1) / (d * p ^ i)) : ℤ) *
            (dombTypeSum (d * p ^ i) r s t : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hmu i (by omega),
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show k + 1 - i ≠ 1 by omega]
    rw [show k + 2 = (k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, hsmall, zero_add, hmu k (by omega), hmu (k + 1) le_rfl]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, pow_one,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
      mul_neg_one, mul_one, neg_mul, neg_add_eq_sub, ← mul_sub]
    apply dvd_mul_of_dvd_right
    have hdiv : d * p ^ k * p = d * p ^ (k + 1) := by rw [pow_succ, mul_assoc]
    have hprime := dombTypeSum_prime_modEq p (k + 1) (d * p ^ k) r s t hp
      (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (pow_pos hp.pos _))
      (hdiv.symm ▸ dvd_mul_left (p ^ (k + 1)) d) hr
    rw [hdiv] at hprime
    exact hprime.symm.dvd

private theorem dombTypeSum_double (r s t n : ℕ) (hr : 1 ≤ r) :
    2 * dombTypeSum n r s t ≤ dombTypeSum (n + 1) r s t := by
  let w := fun n k : ℕ => Nat.centralBinom k ^ s * Nat.centralBinom (n - k) ^ t
  let f := fun n k : ℕ => n.choose k ^ r * w n k
  have hstep (k : ℕ) : f n k + f n (k + 1) ≤ f (n + 1) (k + 1) := by
    have hleft : w n k ≤ w (n + 1) (k + 1) := by
      dsimp [w]
      rw [Nat.add_sub_add_right]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.centralBinom_strictMono.monotone (by omega)) s)
    have hright : w n (k + 1) ≤ w (n + 1) (k + 1) := by
      dsimp [w]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.centralBinom_strictMono.monotone (by omega)) t)
    have hpowers : n.choose k ^ r + n.choose (k + 1) ^ r ≤
        (n + 1).choose (k + 1) ^ r := by
      rw [Nat.choose_succ_succ']
      exact pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
    calc
      f n k + f n (k + 1) ≤
          n.choose k ^ r * w (n + 1) (k + 1) +
            n.choose (k + 1) ^ r * w (n + 1) (k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hleft) (Nat.mul_le_mul_left _ hright)
      _ = (n.choose k ^ r + n.choose (k + 1) ^ r) * w (n + 1) (k + 1) :=
        (Nat.add_mul _ _ _).symm
      _ ≤ f (n + 1) (k + 1) := Nat.mul_le_mul_right _ hpowers
  have hzero : f n (n + 1) = 0 := by
    simp [f, zero_pow (by omega : r ≠ 0)]
  have hfirst : f n 0 ≤ f (n + 1) 0 := by
    simp only [f, w, Nat.choose_zero_right, one_pow, Nat.centralBinom_zero,
      Nat.sub_zero, one_mul]
    exact Nat.pow_le_pow_left (Nat.centralBinom_strictMono.monotone (by omega)) t
  have hshift : f n 0 + ∑ k ∈ Finset.range (n + 1), f n (k + 1) =
      ∑ k ∈ Finset.range (n + 1), f n k := by
    rw [Nat.add_comm, ← Finset.sum_range_succ', Finset.sum_range_succ, hzero, add_zero]
  have hsum := Finset.sum_le_sum (fun k (_hk : k ∈ Finset.range (n + 1)) => hstep k)
  rw [Finset.sum_add_distrib] at hsum
  have hend := Finset.sum_range_succ' (f (n + 1)) (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega] at hend
  have htotal : 2 * (∑ k ∈ Finset.range (n + 1), f n k) ≤
      ∑ k ∈ Finset.range (n + 2), f (n + 1) k := by omega
  simpa [dombTypeSum, f, w, Nat.centralBinom, mul_assoc] using htotal

private theorem dombTypeSum_moebius_nonneg (r s t n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) :
    0 ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) *
      (dombTypeSum d r s t : ℤ) := by
  have h := moebius_conv_nonneg_of_geometric_growth
    (fun k => (dombTypeSum k r s t : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    2 (by norm_num) (fun k _ => by exact_mod_cast dombTypeSum_double r s t k hr)
    n (by omega)
  exact_mod_cast h

/-- **Domb-type sums are Dold realizable.** For all natural numbers $r \ge 1$, $s$ and $t$, the
integer sequence $(D(n, r, s, t))_{n \ge 0}$ of Domb-type sums
$D(n, r, s, t) = \sum_{k=0}^{n} \binom{n}{k}^r \binom{2k}{k}^s \binom{2(n-k)}{n-k}^t$ is Dold
realizable.

Source: Geng-Rui Zhang, *Realizability of Some Combinatorial Sequences*, Journal of Integer
Sequences 27 (2024), Article 24.3.3, Theorem 15 (`jis-2024-24.3.3-thm-15`). -/
public theorem doldRealizable_dombTypeSum (r s t : ℕ) (hr : 1 ≤ r) :
    doldRealizable fun n => ((dombTypeSum n r s t : ℕ) : ℤ) := by
  intro n hn
  have hreindex := Nat.sum_div_divisors n
    (fun d => (ArithmeticFunction.moebius d : ℤ) * (dombTypeSum (n / d) r s t : ℤ))
  have heq : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) *
      (dombTypeSum d r s t : ℤ)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (dombTypeSum (n / d) r s t : ℤ) := by
    rw [← hreindex]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne']
  rw [← heq]
  exact ⟨dombTypeSum_moebius_dvd r s t n hr hn, dombTypeSum_moebius_nonneg r s t n hr hn⟩

end

end MetaMathlibExt
