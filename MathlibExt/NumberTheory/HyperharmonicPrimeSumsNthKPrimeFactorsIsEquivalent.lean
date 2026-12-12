/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import MathlibExt.NumberTheory.PrimeCounting.LandauAlmostPrimeAsymptotic
import MathlibExt.NumberTheory.PrimeCounting.PrimePrimeRatio

/-!
# Asymptotics of the n-th number with k prime factors

For `k ≥ 1`, the squarefree and multiplicity-counted enumerations have the same asymptotic,
both before and after multiplication by the stated power of their iterated logarithm.
The one-based prime enumeration is asymptotic to `n * log n`.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Lemma 8 (`jis-2024-24.4.1-lem-8`).
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset

@[expose] public section

private noncomputable def countingMain (d : ℕ) (C x : ℝ) : ℝ :=
  x * Real.log (Real.log x) ^ d / (C * Real.log x)

private theorem log_countingMain (d : ℕ) (C : ℝ) (hC : 0 < C) :
    (fun x : ℝ => Real.log (countingMain d C x)) ~[atTop] Real.log := by
  have h₁ : (fun x : ℝ => Real.log (Real.log x)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have h₂ : (fun x : ℝ => Real.log (Real.log (Real.log x))) =o[atTop] Real.log :=
    (Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).trans h₁
  have h₃ : (fun _ : ℝ => Real.log C) =o[atTop] Real.log :=
    Real.isLittleO_const_log_atTop
  refine (IsEquivalent.refl.add_isLittleO ((h₂.const_mul_left (d : ℝ)).sub h₃ |>.sub h₁))
    |>.congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ)] with x hx hlog
  have hL : 0 < Real.log x := lt_trans zero_lt_one hlog
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hlog
  simp only [Pi.add_apply, countingMain]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx.ne' (by positivity),
    Real.log_mul hC.ne' hL.ne', Real.log_pow]
  ring

private theorem countingMain_tendsto (d : ℕ) (C : ℝ) (hC : 0 < C) :
    Tendsto (countingMain d C) atTop atTop := by
  have hlog := (log_countingMain d C hC).symm.tendsto_atTop Real.tendsto_log_atTop
  refine (Real.tendsto_exp_atTop.comp hlog).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ)] with x hx hlog
  have hL : 0 < Real.log x := lt_trans zero_lt_one hlog
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hlog
  exact Real.exp_log (by unfold countingMain; positivity)

open scoped Classical in
private theorem counting_inverse (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (C : ℝ) (hC : 0 < C)
    (h : (fun x : ℕ => (Nat.count P (x + 1) : ℝ)) ~[atTop]
      fun x : ℕ => countingMain d C x) :
    let a : ℕ → ℝ := fun n => Nat.nth P (n - 1)
    (a ~[atTop] fun n : ℕ => C * n * Real.log n / Real.log (Real.log n) ^ d) ∧
      ((fun n => a n * Real.log (Real.log (a n)) ^ d) ~[atTop]
        fun n : ℕ => C * n * Real.log n) ∧ Tendsto a atTop atTop := by
  intro a
  have hN : Tendsto (fun x : ℕ => (Nat.count P (x + 1) : ℝ)) atTop atTop :=
    h.symm.tendsto_atTop ((countingMain_tendsto d C hC).comp tendsto_natCast_atTop_atTop)
  have hinf : (Set.ofPred P).Infinite := by
    by_contra hf
    have hf' : (Set.ofPred P).Finite := Set.not_infinite.mp hf
    obtain ⟨n, hn⟩ := (hN.eventually_gt_atTop (hf'.toFinset.card : ℝ)).exists
    have hle : (Nat.count P (n + 1) : ℝ) ≤ hf'.toFinset.card :=
      Nat.cast_le.mpr (Nat.count_le_card hf' _)
    exact (not_lt_of_ge hle) hn
  have hnat : Tendsto (fun n : ℕ => Nat.nth P (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have ha : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.comp hnat
  have hindex : (fun n : ℕ => (n : ℝ)) ~[atTop]
      fun n => countingMain d C (a n) := by
    refine (h.comp_tendsto hnat).congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [Nat.count_nth_succ_of_infinite hinf]
    congr 1
    omega
  have hlog : (fun n => Real.log (a n)) ~[atTop] fun n : ℕ => Real.log n :=
    ((log_countingMain d C hC).comp_tendsto ha).symm.trans
      (hindex.symm.log tendsto_natCast_atTop_atTop)
  have hloglog : (fun n => Real.log (Real.log (a n))) ~[atTop]
      fun n : ℕ => Real.log (Real.log n) :=
    hlog.log (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hweighted : (fun n => a n * Real.log (Real.log (a n)) ^ d) ~[atTop]
      fun n : ℕ => C * n * Real.log n := by
    refine ((hindex.symm.mul (IsEquivalent.refl (u := fun _ : ℕ => C))).mul hlog)
      |>.congr_left ?_ |>.congr_right ?_
    · filter_upwards [(Real.tendsto_log_atTop.comp ha).eventually_gt_atTop 0] with n hn
      change 0 < Real.log (a n) at hn
      simp only [Pi.mul_apply, countingMain]
      field_simp [hn.ne']
    · filter_upwards with n
      simp only [Pi.mul_apply]
      ring
  refine ⟨?_, hweighted, ha⟩
  refine (hweighted.div (hloglog.pow d)).congr_left ?_
  filter_upwards [(Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ha))
    |>.eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, Pi.pow_apply]
  exact mul_div_cancel_right₀ _ (pow_ne_zero d hn.ne')

open scoped Classical in
private theorem count_positive (P : ℕ → Prop) [DecidablePred P] (h0 : ¬P 0) (x : ℕ) :
    Nat.count P (x + 1) = ((Icc 1 x).filter P).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext n
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hn, hP⟩
    have hn0 : n ≠ 0 := fun he => h0 (he ▸ hP)
    exact ⟨⟨by omega, by omega⟩, hP⟩
  · rintro ⟨hn, hP⟩
    exact ⟨by omega, hP⟩

private theorem squarefree_predicate (k n : ℕ) :
    (Squarefree n ∧ n.primeFactors.card = k) ↔ Nat.IsAlmostPrime k n ∧ Squarefree n := by
  constructor
  · rintro ⟨hs, hk⟩
    refine ⟨⟨hs.ne_zero, ?_⟩, hs⟩
    rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr
      hs, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hk]
  · rintro ⟨⟨hn, hk⟩, hs⟩
    refine ⟨hs, ?_⟩
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hs, hk]

open scoped Classical in
private theorem nonsquarefree_count_bound (k x : ℕ) :
    ((Icc 1 x).filter (fun n => Nat.IsAlmostPrime k n ∧ ¬Squarefree n)).card ≤
      ∑ m ∈ (Icc 1 x).filter (Nat.IsAlmostPrime (k - 1)), m.primeFactors.card := by
  let B := (Icc 1 x).filter (Nat.IsAlmostPrime (k - 1))
  have hsub : (Icc 1 x).filter (fun n => Nat.IsAlmostPrime k n ∧ ¬Squarefree n) ⊆
      (B.sigma fun m => m.primeFactors).image fun q => q.1 * q.2 := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, ⟨hn0, hΩ⟩, hsq⟩ := hn
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    have hpn : p ∣ n := (Dvd.intro p rfl).trans hpp
    obtain ⟨m, rfl⟩ := hpn
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
    have hpm : p ∣ m := Nat.dvd_of_mul_dvd_mul_left hp.pos hpp
    have hΩm : ArithmeticFunction.cardFactors m = k - 1 := by
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm0,
        ArithmeticFunction.cardFactors_apply_prime hp] at hΩ
      omega
    refine mem_image.mpr ⟨⟨m, p⟩, ?_, by simp [mul_comm]⟩
    rw [mem_sigma]
    refine ⟨?_, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
    simp only [B, mem_filter, mem_Icc]
    refine ⟨⟨Nat.pos_of_ne_zero hm0, ?_⟩, hm0, hΩm⟩
    exact (Nat.le_mul_of_pos_left m hp.pos).trans hnx
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_sigma _ _))

open scoped Classical in
private theorem counting_error (k x : ℕ) :
    ‖(Nat.count (fun n => Squarefree n ∧ n.primeFactors.card = k) (x + 1) : ℝ) -
      (almostPrimeCounting k x : ℝ)‖ ≤ ((k - 1 : ℕ) : ℝ) * almostPrimeCounting (k - 1) x := by
  have hsplit : almostPrimeCounting k x =
      Nat.count (fun n => Squarefree n ∧ n.primeFactors.card = k) (x + 1) +
        ((Icc 1 x).filter (fun n => Nat.IsAlmostPrime k n ∧ ¬Squarefree n)).card := by
    rw [count_positive (fun n => Squarefree n ∧ n.primeFactors.card = k)
      (fun h => h.1.ne_zero rfl) x, almostPrimeCounting]
    rw [← card_filter_add_card_filter_not
      (s := (Icc 1 x).filter (Nat.IsAlmostPrime k)) (p := Squarefree)]
    congr 1
    · congr 1
      ext n
      simp only [mem_filter, squarefree_predicate, and_assoc]
    · congr 1
      ext n
      simp only [mem_filter, and_assoc]
  have hbound : ((Icc 1 x).filter (fun n => Nat.IsAlmostPrime k n ∧ ¬Squarefree n)).card ≤
      (k - 1) * almostPrimeCounting (k - 1) x := by
    refine (nonsquarefree_count_bound k x).trans ?_
    calc (∑ m ∈ (Icc 1 x).filter (Nat.IsAlmostPrime (k - 1)), m.primeFactors.card)
        ≤ ∑ _m ∈ (Icc 1 x).filter (Nat.IsAlmostPrime (k - 1)), (k - 1) := by
          refine sum_le_sum fun m hm => ?_
          have hΩ := (mem_filter.mp hm).2.2
          rw [← hΩ, ArithmeticFunction.cardFactors_apply]
          exact List.toFinset_card_le _
      _ = (k - 1) * almostPrimeCounting (k - 1) x := by
        simp [sum_const, smul_eq_mul, almostPrimeCounting, mul_comm]
  rw [hsplit, Nat.cast_add, sub_add_cancel_left, norm_neg, Real.norm_natCast]
  exact_mod_cast hbound

private theorem successive_countingMain (d : ℕ) (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (fun x : ℕ => countingMain d A x) =o[atTop]
      fun x : ℕ => countingMain (d + 1) B x := by
  have hLL : Tendsto (fun x : ℕ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall : (fun x : ℕ => (B / A) / Real.log (Real.log x)) =o[atTop]
      fun _ : ℕ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_const_nhds.div_atTop hLL)
  refine (hsmall.mul_isBigO (isBigO_refl
    (fun x : ℕ => countingMain (d + 1) B x) atTop)).congr' ?_
      (Eventually.of_forall fun _ => by simp)
  filter_upwards [hLL.eventually_gt_atTop 0] with x hx
  simp only [countingMain, pow_succ]
  field_simp [hA, hB, hx.ne']

open scoped Classical in
private theorem counting_asymptotics (k : ℕ) (hk : 1 ≤ k) :
    ((fun x : ℕ => (Nat.count (fun n => Squarefree n ∧ n.primeFactors.card = k)
      (x + 1) : ℝ)) ~[atTop] fun x : ℕ => countingMain (k - 1) (k - 1).factorial x) ∧
    ((fun x : ℕ => (Nat.count (fun n => ArithmeticFunction.cardFactors n = k)
      (x + 1) : ℝ)) ~[atTop] fun x : ℕ => countingMain (k - 1) (k - 1).factorial x) := by
  have hlandau := landau_almostPrimeCounting_isEquivalent k hk
  change (fun x : ℕ => (almostPrimeCounting k x : ℝ)) ~[atTop]
    (fun x : ℕ => countingMain (k - 1) (k - 1).factorial x) at hlandau
  have hsmall : (fun x : ℕ => ((k - 1 : ℕ) : ℝ) * almostPrimeCounting (k - 1) x)
      =o[atTop] fun x : ℕ => countingMain (k - 1) (k - 1).factorial x := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases j with _ | j
    · simp
    · have hprior := (landau_almostPrimeCounting_isEquivalent (j + 1) (by omega)).isBigO
      have hnext := successive_countingMain j (j.factorial : ℝ) ((j + 1).factorial : ℝ)
        (by positivity) (by positivity)
      simpa only [Nat.add_sub_cancel] using
        (hprior.trans_isLittleO hnext).const_mul_left ((j + 1 : ℕ) : ℝ)
  have herror : (fun x : ℕ =>
      (Nat.count (fun n => Squarefree n ∧ n.primeFactors.card = k) (x + 1) : ℝ) -
        almostPrimeCounting k x) =o[atTop]
      fun x : ℕ => countingMain (k - 1) (k - 1).factorial x := by
    refine IsBigO.trans_isLittleO ?_ hsmall
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg
      (show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * almostPrimeCounting (k - 1) x by positivity)]
      using counting_error k x
  refine ⟨(hlandau.add_isLittleO herror).congr_left
    (Eventually.of_forall fun x => by simp), hlandau.congr_left ?_⟩
  filter_upwards with x
  congr 1
  rw [count_positive (fun n => ArithmeticFunction.cardFactors n = k) (by simp; omega) x,
    almostPrimeCounting]
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨hn, hn0, hΩ⟩
    exact ⟨hn, hΩ⟩
  · rintro ⟨hn, hΩ⟩
    exact ⟨hn, by omega, hΩ⟩

/-- **Asymptotics of the $n$-th number with $k$ prime factors.** Let $k \ge 1$. For $n \ge 1$ let
$p_{n,k}$ be the $n$-th squarefree natural number with exactly $k$ distinct prime factors, and let
$q_{n,k}$ be the $n$-th natural number with exactly $k$ prime factors counted with multiplicity
(that is, $\Omega(q_{n,k}) = k$). Then, as $n \to \infty$,
$p_{n,k} \sim q_{n,k} \sim (k-1)!\, n \log n / (\log \log n)^{k-1}$ and
$p_{n,k} (\log \log p_{n,k})^{k-1} \sim q_{n,k} (\log \log q_{n,k})^{k-1} \sim (k-1)!\, n \log n$.
Moreover the $n$-th prime $p_n$ satisfies $p_n \sim n \log n$.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Lemma 8 (`jis-2024-24.4.1-lem-8`). -/
public theorem nth_kPrimeFactors_isEquivalent (k : ℕ) (hk : 1 ≤ k) :
    let p : ℕ → ℝ := fun n =>
      (Nat.nth (fun m => Squarefree m ∧ m.primeFactors.card = k) (n - 1) : ℝ)
    let q : ℕ → ℝ := fun n =>
      (Nat.nth (fun m => ArithmeticFunction.cardFactors m = k) (n - 1) : ℝ)
    (p ~[atTop] q) ∧
      (q ~[atTop] fun n : ℕ =>
        (k - 1).factorial * n * Real.log n / Real.log (Real.log n) ^ (k - 1)) ∧
      ((fun n => p n * Real.log (Real.log (p n)) ^ (k - 1)) ~[atTop]
        fun n => q n * Real.log (Real.log (q n)) ^ (k - 1)) ∧
      ((fun n => q n * Real.log (Real.log (q n)) ^ (k - 1)) ~[atTop]
        fun n : ℕ => (k - 1).factorial * n * Real.log n) ∧
      ((fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ)) ~[atTop]
        fun n : ℕ => n * Real.log n) := by
  intro p q
  have hK : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  obtain ⟨hpc, hqc⟩ := counting_asymptotics k hk
  obtain ⟨hp, -, -⟩ := counting_inverse
    (fun n => Squarefree n ∧ n.primeFactors.card = k) (k - 1) (k - 1).factorial hK hpc
  obtain ⟨hq, hqw, hqt⟩ := counting_inverse
    (fun n => ArithmeticFunction.cardFactors n = k) (k - 1) (k - 1).factorial hK hqc
  have hpq : p ~[atTop] q := hp.trans hq.symm
  have hloglog : (fun n => Real.log (Real.log (p n))) ~[atTop]
      fun n => Real.log (Real.log (q n)) :=
    (hpq.log hqt).log (Real.tendsto_log_atTop.comp hqt)
  refine ⟨hpq, hq, hpq.mul (hloglog.pow (k - 1)), hqw, ?_⟩
  have hsub : (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) ~[atTop] fun n : ℕ => (n : ℝ) := by
    have h : (fun n : ℕ => (n : ℝ) + (-1)) ~[atTop] fun n : ℕ => (n : ℝ) :=
      IsEquivalent.refl.add_const_of_norm_tendsto_atTop
        (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
    refine h.congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  exact (nth_prime_isEquivalent_mul_log.comp_tendsto (tendsto_sub_atTop_nat 1)).trans
    (hsub.mul (hsub.log tendsto_natCast_atTop_atTop))

end

end MetaMathlibExt
