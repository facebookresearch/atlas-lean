/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.RoughNumbers
import MathlibExt.NumberTheory.RoughNumberSieve

/-!
# Small sieves with reciprocal budget greater than one

A sieve with budget just above one can leave fewer survivors than any prescribed
$x/(\log x)^c$ bound with positive constant. For a cutoff $y$, choose minimal divisors
$b$ with $b P^-(b)>y$, restricting to integers with no small prime factors. Distinct such
$b$ have disjoint sets of multiples up to $y$, and their sparsity absorbs the rounding error
in estimating their reciprocal sum. Add primes between $y$ and $x$ to sieve large primes.
A survivor's rough part is then at most $y$; its smooth part is a square times a divisor
of a fixed primorial. Counting multiples of large squares bounds the survivors.

## References

* A. Weingartner, *The Schinzel–Szekeres function*, Research in Number Theory 11 (2025),
  Paper 63; [arXiv:2310.13038v2](https://arxiv.org/abs/2310.13038v2), §1.3, Theorem 5 (p. 4).
  We prove only the refutation, not the sharp order of the minimum.
* T. F. Bloom, [Erdős Problem 784](https://www.erdosproblems.com/784).
* UnsolvedMath Contributors, record UM-30007032 (`EP-784`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.SmallSieveReciprocalSumErdosProblem784Wanted

/-!

Source: T. F. Bloom, Erdős Problems, Problem #784, https://www.erdosproblems.com/784 (status
SOLVED). UnsolvedMath record UM-30007032 (`EP-784`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

As erdosproblems.com/784 notes, `A = {1}` makes the answer trivially no for `C ≥ 1`, and `1 ∉ A` is
intended: `A ⊆ {2, …, x}`. The implied constant `κ` may depend on `C` and `c`; `x` is a natural
number and the logarithm natural. The answer depends on `C`: one target for `0 < C ≤ 1` (holds for
every such `C`) and one for `C > 1` (fails for every such `C`, stated as the refutation of 'some `C
> 1` works'). formal-conjectures has no statement of this problem.
-/

@[expose] public section

open Classical in
/-- The number of `m ∈ {1, …, x}` divisible by no element of `A`. -/
noncomputable def unsiftedCount (A : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun m => ∀ a ∈ A, ¬ a ∣ m).card

/-- The bound asked for at reciprocal-sum level `C`: some `c > 0` and `κ > 0` satisfy
`#{m ≤ x : a ∤ m for all a ∈ A} ≥ κ x / (log x)^c` for all large `x` and every
`A ⊆ {2, …, x}` with `∑_{a ∈ A} 1/a ≤ C`. -/
def SieveLowerBound (C : ℝ) : Prop :=
  ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 2 x →
    ∑ a ∈ A, (1 : ℝ) / a ≤ C → κ * x / Real.log x ^ c ≤ unsiftedCount A x

/-- Erdős Problem 784 for some `C > 1`. -/
def sieveLowerBoundLargeReciprocalSum : Prop :=
  ∃ C : ℝ, 1 < C ∧ SieveLowerBound C

end

open Finset Filter Real Asymptotics
open scoped BigOperators Topology

-- A minimal divisor crossing the cutoff is detected by its least prime factor.
private def crosses (y b : ℕ) : Prop := 1 < b ∧ y < b * b.minFac

private noncomputable def stops (k y : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 y).filter fun b ↦ k < b.minFac ∧ crosses y b ∧
    ∀ d, d ∣ b → d < b → ¬ crosses y d

private lemma mem_stops {k y b : ℕ} : b ∈ stops k y ↔
    (2 ≤ b ∧ b ≤ y) ∧ k < b.minFac ∧ crosses y b ∧
      ∀ d, d ∣ b → d < b → ¬ crosses y d := by classical simp [stops]

private def multiples (y b : ℕ) : Finset ℕ := (Icc 1 y).filter (b ∣ ·)

private lemma card_multiples (y b : ℕ) : (multiples y b).card = y / b := by
  rw [← Nat.card_multiples']
  congr 1
  ext m
  simp only [multiples, mem_filter, mem_Icc, mem_range]
  omega

-- At a common multiple at most y, the quotient by c is smaller than every prime dividing b.
private lemma no_common_ordered {k y b c m : ℕ} (hb : b ∈ stops k y) (hc : c ∈ stops k y)
    (hbc : b < c) (hm₁ : m ∈ multiples y b) (hm₂ : m ∈ multiples y c) : False := by
  obtain ⟨⟨hb₂, -⟩, -, hbcut, -⟩ := mem_stops.mp hb
  obtain ⟨-, -, -, hmin⟩ := mem_stops.mp hc
  obtain ⟨hm, hd⟩ := mem_filter.mp hm₁
  obtain ⟨hepos, hmy⟩ := mem_Icc.mp hm
  obtain ⟨e, he⟩ := (mem_filter.mp hm₂).2
  have hep : 0 < e := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at he; omega
  have hlt : e < b.minFac := by
    by_contra! H
    exact hbcut.2.not_ge ((Nat.mul_le_mul hbc.le H).trans (he ▸ hmy))
  have hcop : b.Coprime e := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpe
    exact (Nat.minFac_le_of_dvd hp.two_le hpb).not_gt
      ((Nat.le_of_dvd hep hpe).trans_lt hlt)
  exact hmin b (hcop.dvd_of_dvd_mul_right (he ▸ hd)) hbc hbcut

private lemma sum_floor_le (k y : ℕ) : ∑ b ∈ stops k y, y / b ≤ y := by
  classical
  simp_rw [← card_multiples]
  rw [← card_biUnion]
  · have sub : (stops k y).biUnion (multiples y) ⊆ Icc 1 y := by
      intro m hm
      obtain ⟨b, _, hb⟩ := mem_biUnion.mp hm
      exact (mem_filter.mp hb).1
    simpa using card_le_card sub
  · intro b hb c hc hne
    apply disjoint_left.mpr
    intro m hmb hmc
    rcases lt_or_gt_of_ne hne with h | h
    · exact no_common_ordered hb hc h hmb hmc
    · exact no_common_ordered hc hb h hmc hmb

private lemma reciprocal_stops (k y : ℕ) (hy : 0 < y) :
    ∑ b ∈ stops k y, (1 : ℝ) / b ≤ 1 + (stops k y).card / (y : ℝ) := by
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  apply (mul_le_mul_iff_of_pos_left hyr).mp
  rw [mul_sum]
  calc
    ∑ b ∈ stops k y, (y : ℝ) * (1 / b) ≤ ∑ b ∈ stops k y, ((y / b : ℕ) + 1 : ℝ) := by
      apply sum_le_sum
      intro b hb
      have hb' : 0 < b := (mem_stops.mp hb).1.1.trans_lt' (by decide)
      have h : y ≤ (y / b + 1) * b := by
        have := Nat.mod_lt y hb'
        have := Nat.mod_add_div y b
        rw [Nat.add_mul, one_mul, Nat.mul_comm (y / b)]
        omega
      rw [mul_one_div, div_le_iff₀ (by exact_mod_cast hb' : 0 < (b : ℝ))]
      exact_mod_cast h
    _ ≤ _ := by
      have hh : (∑ b ∈ stops k y, ((y / b : ℕ) : ℝ)) ≤ y := by exact_mod_cast sum_floor_le k y
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add, mul_one]
      rw [show (y : ℝ) * ((stops k y).card / (y : ℝ)) = (stops k y).card by field_simp]
      linarith

-- A minimal crossing divisor of a rough number either stops below y or is a prime above y.
private lemma hits {k y x r : ℕ} (hy : 1 ≤ y) (hr : y < r) (hrx : r ≤ x)
    (hrk : r.IsRough k) : ∃ b ∈ stops k y ∪ (Nat.primesLE x \ Nat.primesLE y), b ∣ r := by
  classical
  have hex : ∃ d, d ∣ r ∧ crosses y d := ⟨r, dvd_rfl, by
    exact ⟨by omega, hr.trans_le (Nat.le_mul_of_pos_right _ (Nat.minFac_pos _))⟩⟩
  let b := Nat.find hex
  obtain ⟨hbr, hb⟩ := Nat.find_spec hex
  change b ∣ r at hbr
  change crosses y b at hb
  have hmin (d : ℕ) (hd : d ∣ b) (hlt : d < b) : ¬ crosses y d :=
    fun h ↦ (Nat.find_min hex hlt) ⟨hd.trans hbr, h⟩
  by_cases hby : b ≤ y
  · have hp := Nat.minFac_prime (by have := hb.1; omega : b ≠ 1)
    have hk := hrk.2 _ hp ((Nat.minFac_dvd b).trans hbr)
    exact ⟨b, mem_union_left _ (mem_stops.mpr ⟨⟨hb.1, hby⟩, hk, hb, hmin⟩), hbr⟩
  · have hp : b.Prime := by
      by_contra hnp
      let d := b / b.minFac
      have hbp := hb.1
      have hp₂ := (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      have hbd : b = d * b.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd b)).symm
      have hd₂ : 2 ≤ d := hp₂.trans (Nat.minFac_le_div (by omega) hnp)
      have hdb : d ∣ b := hbd ▸ dvd_mul_right _ _
      have hpf : b.minFac ≤ d.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by omega : d ≠ 1)).two_le ((Nat.minFac_dvd d).trans hdb)
      exact hmin d hdb (Nat.div_lt_self (by omega) hp₂) ⟨hd₂, (lt_of_not_ge hby).trans_le
        (hbd ▸ Nat.mul_le_mul_left d hpf)⟩
    refine ⟨b, mem_union_right _ (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hp⟩, ?_⟩), hbr⟩
    · exact (Nat.le_of_dvd (by omega) hbr).trans hrx
    · exact fun h ↦ hby (Nat.mem_primesLE.mp h).1


private lemma smooth_rough (k n : ℕ) (hn : 0 < n) :
    ∃ a r, a ∈ Nat.smoothNumbers (k + 1) ∧ r.IsRough k ∧ n = a * r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hr : n.IsRough k
    · exact ⟨1, n, Nat.mem_smoothNumbers'.mpr (fun p hp hd ↦ False.elim (hp.not_dvd_one hd)), hr,
        (one_mul n).symm⟩
    have he : ∃ p, p.Prime ∧ p ∣ n ∧ p ≤ k := by
      by_contra! h
      exact hr ⟨hn.ne', fun p hp hd ↦ h p hp hd⟩
    obtain ⟨p, hp, hpn, hpk⟩ := he
    obtain ⟨d, hd⟩ := hpn
    have hdpos : 0 < d := by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hd; omega
    have hlt : d < n := by rw [hd]; simpa using (Nat.mul_lt_mul_of_pos_right hp.one_lt hdpos)
    obtain ⟨a, r, ha, hr, har⟩ := ih d hlt hdpos
    have hps : p ∈ Nat.smoothNumbers (k + 1) := Nat.mem_smoothNumbers'.mpr fun q hq hdq ↦
      (Nat.le_of_dvd hp.pos hdq).trans_lt (by omega)
    exact ⟨p * a, r, Nat.mul_mem_smoothNumbers hps ha, hr, by rw [hd, har, mul_assoc]⟩

private lemma tail_sq {l x : ℕ} (hl : 0 < l) (hlx : l ≤ x) :
    ∑ j ∈ Ioc l x, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / l - 1 / x := by
  induction x, hlx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_Ioc_succ_top hx]
    have hx' : (0 : ℝ) < x := by exact_mod_cast hl.trans_le hx
    push_cast
    have hb : (1 : ℝ) / ((x : ℝ) + 1) ^ 2 ≤ 1 / x - 1 / ((x : ℝ) + 1) := by
      field_simp
      nlinarith
    linarith

private noncomputable def survivors (k y x : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 x).filter fun n ↦ ∀ b ∈ stops k y ∪ (Nat.primesLE x \ Nat.primesLE y), ¬ b ∣ n

private def smallProd (k : ℕ) : ℕ := ∏ p ∈ (k + 1).primesBelow, p

-- Write a survivor as r · j² · d, with r ≤ y and d dividing a fixed primorial.
private lemma survivor_cover (k y x l : ℕ) (hy : 1 ≤ y) :
    survivors k y x ⊆ Icc 1 (y * l ^ 2 * smallProd k) ∪
      (Ioc l x).biUnion (fun j ↦ multiples x (j ^ 2)) := by
  intro n hn
  obtain ⟨hnx, hs⟩ := mem_filter.mp hn
  obtain ⟨hn1, hnx⟩ := mem_Icc.mp hnx
  obtain ⟨a, r, ha, hr, har⟩ := smooth_rough k n hn1
  have hrd : r ∣ n := har ▸ dvd_mul_left _ _
  have hry : r ≤ y := by
    by_contra! hh
    obtain ⟨b, hb, hbr⟩ := hits hy hh ((Nat.le_of_dvd hn1 hrd).trans hnx) hr
    exact hs b hb (hbr.trans hrd)
  obtain ⟨s, hsub, j, hj⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers ha
  by_cases hjl : j ≤ l
  · apply mem_union_left
    apply mem_Icc.mpr
    refine ⟨hn1, ?_⟩
    have hprod : s.prod id ≤ smallProd k := prod_le_prod_of_subset_of_one_le
      (mem_powerset.mp hsub) (fun p hp _ ↦ (Nat.mem_primesBelow.mp hp).2.pos)
    calc n = r * j ^ 2 * s.prod id := by rw [har, hj]; ring
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hry (Nat.pow_le_pow_left hjl 2)) hprod
  · have hd : j ^ 2 ∣ n := by rw [har, hj]; exact (dvd_mul_right _ _).mul_right _
    have hjx : j ≤ x := (Nat.le_self_pow (by decide) j).trans ((Nat.le_of_dvd hn1 hd).trans hnx)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨by omega, hjx⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnx⟩, hd⟩⟩)

private lemma sum_div_squares (x l : ℕ) (hl : 0 < l) (hlx : l ≤ x) :
    ∑ j ∈ Ioc l x, ((x / j ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / l := by
  calc
    ∑ j ∈ Ioc l x, ((x / j ^ 2 : ℕ) : ℝ) ≤ ∑ j ∈ Ioc l x, (x : ℝ) * (1 / (j : ℝ) ^ 2) := by
      refine Finset.sum_le_sum (fun j _ ↦ ?_)
      rw [mul_one_div]
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := x) (n := j ^ 2))
    _ = (x : ℝ) * ∑ j ∈ Ioc l x, 1 / (j : ℝ) ^ 2 := (mul_sum ..).symm
    _ ≤ (x : ℝ) * (1 / l - 1 / x) := mul_le_mul_of_nonneg_left (tail_sq hl hlx) (Nat.cast_nonneg x)
    _ ≤ (x : ℝ) / l := by rw [mul_sub, mul_one_div]; exact sub_le_self _ (by positivity)

private lemma survivors_le (k y x l : ℕ) (hy : 1 ≤ y) (hl : 0 < l) (hlx : l ≤ x) :
    ((survivors k y x).card : ℝ) ≤ y * (l : ℝ) ^ 2 * smallProd k + x / (l : ℝ) := by
  classical
  have hcover := survivor_cover k y x l hy
  have hcard := (card_le_card hcover).trans (card_union_le _ _)
  have hu := card_biUnion_le (s := Ioc l x) (t := fun j ↦ multiples x (j ^ 2))
  have hh : (survivors k y x).card ≤ y * l ^ 2 * smallProd k + ∑ j ∈ Ioc l x, x / j ^ 2 := by
    simpa [card_multiples] using hcard.trans (Nat.add_le_add_left hu _)
  have hreal : ((survivors k y x).card : ℝ) ≤ y * (l : ℝ) ^ 2 * smallProd k +
      ∑ j ∈ Ioc l x, ((x / j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hh
  apply hreal.trans
  refine add_le_add le_rfl ?_
  exact sum_div_squares x l hl hlx

-- Sum the logarithmically weighted Chebyshev bound on successive dyadic intervals.
private lemma weighted_intervals (y j : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ j * y) \ Nat.primesLE y, log p / p ≤ 2 * log 4 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let z := 2 ^ j * y
    have hyz : y ≤ z := by
      dsimp [z]
      simpa using (Nat.mul_le_mul_right y (show 1 ≤ 2 ^ j from Nat.one_le_two_pow))
    have hzx : z ≤ 2 * z := by omega
    have hu : (Nat.primesLE (2 * z) \ Nat.primesLE z) ∪ (Nat.primesLE z \ Nat.primesLE y) =
        Nat.primesLE (2 * z) \ Nat.primesLE y := by
      ext p
      have h : p ∈ Nat.primesLE y → p ∈ Nat.primesLE z := fun H ↦ Nat.primesLE_mono hyz H
      have h' : p ∈ Nat.primesLE z → p ∈ Nat.primesLE (2 * z) := fun H ↦ Nat.primesLE_mono hzx H
      simp only [mem_union, Finset.mem_sdiff]; tauto
    have hd : Disjoint (Nat.primesLE (2 * z) \ Nat.primesLE z) (Nat.primesLE z \ Nat.primesLE y) :=
      disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
    have hs := Nat.sum_primesLE_sdiff_log_div_le z
    rw [show 2 ^ (j + 1) * y = 2 * z by dsimp [z]; ring, ← hu, sum_union hd, Nat.cast_succ]
    change (∑ p ∈ _, _) + (∑ p ∈ Nat.primesLE (2 ^ j * y) \ Nat.primesLE y, log p / p) ≤ _
    linarith

private lemma prime_interval (M t : ℕ) (hM : 0 < M) (ht : 0 < t) :
    ∑ p ∈ Nat.primesLE (2 ^ ((M + 3) * t)) \ Nat.primesLE (2 ^ (M * t)), (1 : ℝ) / p ≤ 12 / M := by
  let y : ℕ := 2 ^ (M * t)
  let x : ℕ := 2 ^ ((M + 3) * t)
  have hlog : log y = M * t * log 2 := by simp [y, log_pow]
  have hly : 0 < log y := by rw [hlog]; positivity
  have hwd := weighted_intervals y (3 * t)
  have hyx : 2 ^ (3 * t) * y = x := by dsimp [x, y]; rw [← pow_add]; congr 1; ring
  rw [hyx] at hwd
  have hcmp : (∑ p ∈ Nat.primesLE x \ Nat.primesLE y, (1 : ℝ) / p) * log y ≤
      ∑ p ∈ Nat.primesLE x \ Nat.primesLE y, log p / p := by
    rw [sum_mul]
    apply sum_le_sum; intro p hp
    obtain ⟨hpx, hpy⟩ := mem_sdiff.mp hp
    have hpp := (Nat.mem_primesLE.mp hpx).2
    have hgt : y ≤ p := le_of_lt (lt_of_not_ge (fun h ↦ hpy (Nat.mem_primesLE.mpr ⟨h, hpp⟩)))
    have hypos : (0 : ℝ) < y := by dsimp [y]; positivity
    have hl := log_le_log hypos (show (y : ℝ) ≤ p by exact_mod_cast hgt)
    simpa only [one_div, div_eq_inv_mul, mul_one] using
      mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr (Nat.cast_nonneg p))
  apply (le_div_iff₀ (show 0 < (M : ℝ) by exact_mod_cast hM)).mpr
  have hh := hcmp.trans hwd
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [hlog, hlog4] at hh
  push_cast at hh
  have pos : 0 < (t : ℝ) * log 2 := by positivity
  change (∑ p ∈ Nat.primesLE x \ Nat.primesLE y, (1 : ℝ) / p) * M ≤ 12
  apply (mul_le_mul_iff_of_pos_right pos).mp
  convert hh using 1 <;> ring

private lemma choose_rough_cut (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 2 ≤ k ∧
    ∀ y : ℕ, k ≤ y → ((stops k y).card : ℝ) / y ≤ ε := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.card_minFac_gt_le_div_log
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (exp (C / ε)))
  have hk₂ : (2 : ℝ) < k := (le_max_left ..).trans_lt hk
  have hkN : 2 < k := by exact_mod_cast hk₂
  have hkl : C / ε < log k := (lt_log_iff_exp_lt (by linarith)).mpr ((le_max_right ..).trans_lt hk)
  refine ⟨k, by exact_mod_cast hk₂.le, ?_⟩
  intro y hy
  have hs : stops k y ⊆ (Icc 1 y).filter (fun n ↦ (k : ℝ) < n.minFac) := by
    intro b hb
    have h := mem_stops.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans h.1.1, h.1.2⟩,
      by exact_mod_cast h.2.1⟩
  have hcount := hC (y : ℝ) k hk₂.le (by exact_mod_cast hy)
  rw [Nat.floor_natCast] at hcount
  have hl : 0 < log k := log_pos (by linarith)
  apply (div_le_iff₀ (show (0 : ℝ) < y by exact_mod_cast (show 0 < y by omega))).mpr
  calc
    ((stops k y).card : ℝ) ≤ _ := by exact_mod_cast card_le_card hs
    _ ≤ _ := hcount
    _ ≤ _ := by
      apply (div_le_iff₀ hl).mpr
      have hh := (div_lt_iff₀ hε).mp hkl
      nlinarith [mul_nonneg (show 0 ≤ log k * ε - C by linarith) (Nat.cast_nonneg (α:=ℝ) y)]

private lemma scaled_log (m : ℕ) (hm : 0 < m) (c B κ : ℝ) (hB : 0 < B) (hκ : 0 < κ) :
    ∀ᶠ t : ℕ in atTop, B * (log ((2 : ℝ) ^ (m * t))) ^ c < κ * 2 ^ t := by
  let D := (m : ℝ) * log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have ho := (isLittleO_rpow_exp_pos_mul_atTop c (show (0 : ℝ) < log 2 by positivity)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ho.bound (show 0 < κ / (2 * B * D ^ c) by positivity)
  filter_upwards [he] with t ht
  change ‖(t : ℝ) ^ c‖ ≤ _ * ‖exp (log 2 * t)‖ at ht
  rw [mul_comm (log 2), exp_nat_mul, exp_log (by norm_num)] at ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at ht
  have hz : B * D ^ c * (t : ℝ) ^ c ≤ κ * (2 : ℝ) ^ t / 2 := by
    have hb : 0 < 2 * B * D ^ c := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hb] at ht
    linarith
  rw [log_pow, Nat.cast_mul, show (m : ℝ) * t * log 2 = D * t by dsimp [D]; ring,
    mul_rpow hD.le (Nat.cast_nonneg _)]
  nlinarith only [hz, mul_pos hκ (show (0 : ℝ) < 2 ^ t by positivity)]

-- At x = 2^((M+3)t), take y = 2^(Mt) and separate square divisors at 2^t.
private lemma large_sieve_fails {C : ℝ} (hC : 1 < C) :
    ¬ ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ᶠ x : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 2 x →
      ∑ a ∈ A, (1 : ℝ) / a ≤ C → κ * x / (log x) ^ c ≤
        (((Icc 1 x).filter fun n ↦ ∀ a ∈ A, ¬ a ∣ n).card : ℝ) := by
  classical
  rintro ⟨c, κ, hc, hκ, hlarge⟩
  let ε := (C - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨k, hk, hst⟩ := choose_rough_cut ε hε
  obtain ⟨M, hm⟩ := exists_nat_gt (max 1 (12 / ε))
  have hm1 : (1 : ℝ) < M := (le_max_left ..).trans_lt hm
  have hM : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have hmε : (12 : ℝ) / M ≤ ε := by
    apply (div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM)).mpr
    have := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hm)
    linarith
  let Y (t : ℕ) := 2 ^ (M * t)
  let X (t : ℕ) := 2 ^ ((M + 3) * t)
  have hty : Tendsto Y atTop atTop := by
    have hbase : (1 : ℕ) < 2 ^ M := one_lt_pow₀ (by decide) hM.ne'
    simpa [Y, pow_mul] using (tendsto_pow_atTop_atTop_of_one_lt hbase)
  have htx : Tendsto X atTop atTop := by
    have hbase : (1 : ℕ) < 2 ^ (M + 3) := one_lt_pow₀ (by decide) (by omega)
    simpa [X, pow_mul] using (tendsto_pow_atTop_atTop_of_one_lt hbase)
  obtain ⟨t, ht, hky, hx0, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hty.eventually_ge_atTop k).and ((htx.eventually hlarge).and
      (scaled_log (M + 3) (by omega) c (smallProd k + 1) κ (by positivity) hκ)))).exists
  let A := stops k (Y t) ∪ (Nat.primesLE (X t) \ Nat.primesLE (Y t))
  have hyr : 1 ≤ Y t := by dsimp [Y]; exact Nat.one_le_two_pow
  have hyx : Y t ≤ X t := by dsimp [Y, X]; gcongr; omega
  have hsub : A ⊆ Icc 2 (X t) := by
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · have h := (mem_stops.mp hb).1; exact mem_Icc.mpr ⟨h.1, h.2.trans hyx⟩
    · have h := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hb).1
      exact mem_Icc.mpr ⟨h.2.two_le, h.1⟩
  have hd : Disjoint (stops k (Y t)) (Nat.primesLE (X t) \ Nat.primesLE (Y t)) := by
    apply disjoint_left.mpr
    intro p hp hmem
    obtain ⟨hpx, hpy⟩ := Finset.mem_sdiff.mp hmem
    exact hpy (Nat.mem_primesLE.mpr ⟨(mem_stops.mp hp).1.2, (Nat.mem_primesLE.mp hpx).2⟩)
  have hbudget : ∑ b ∈ A, (1 : ℝ) / b ≤ C := by
    dsimp only [A]; rw [sum_union hd]
    have h1 := reciprocal_stops k (Y t) hyr
    have h2 := hst (Y t) hky
    have h3 : (∑ p ∈ Nat.primesLE (X t) \ Nat.primesLE (Y t), (1 : ℝ) / p) ≤ 12 / M :=
      prime_interval M t hM ht
    dsimp [ε] at h2 hmε
    linarith
  have hlow := hx0 A hsub hbudget
  change κ * (X t : ℝ) / (log (X t)) ^ c ≤ (survivors k (Y t) (X t)).card at hlow
  have htx2 : 2 ^ t ≤ X t := by dsimp [X]; apply Nat.pow_le_pow_right (by decide); nlinarith
  have hu := survivors_le k (Y t) (X t) (2 ^ t) hyr (by positivity) htx2
  have hXY : (X t : ℝ) = (Y t : ℝ) * (2 ^ t : ℝ) ^ 3 := by
    dsimp [X, Y]
    push_cast
    rw [show (M + 3) * t = M * t + t * 3 by ring, pow_add, pow_mul (2 : ℝ) t 3]
  have hpow : (0 : ℝ) < 2 ^ t := by positivity
  have hXp : (0 : ℝ) < X t := by dsimp [X]; positivity
  have halg : (Y t : ℝ) * ((2 ^ t : ℕ):ℝ) ^ 2 * smallProd k + (X t : ℝ) / (2 ^ t : ℕ) =
      (X t : ℝ) * (smallProd k + 1) / (2 ^ t) := by
    push_cast; rw [hXY]; field_simp
  have hl := hlow.trans (hu.trans_eq halg)
  have hXt : 1 < X t :=
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : t ≠ 0)).trans_le htx2
  have hXp1 : (1 : ℝ) < X t := by exact_mod_cast hXt
  have hlogp : 0 < (log (X t)) ^ c := rpow_pos_of_pos (log_pos hXp1) _
  rw [div_le_div_iff₀ hlogp hpow] at hl
  have hfinal : κ * (2 : ℝ) ^ t ≤ (smallProd k + 1) * (log (X t)) ^ c :=
    (mul_le_mul_iff_of_pos_left hXp).mp (by convert hl using 1 <;> ring)
  exact not_lt_of_ge hfinal (by simpa [X] using hsmall)


/--
**Sifting by a set with reciprocal sum above one can leave few integers.**
It is not the case that the sieve bound holds at some level $C > 1$, where for a real $C$, the sieve
bound at level $C$ holds when there are $c > 0$ and $\kappa > 0$ such that for all sufficiently
large $x$ and every $A \subseteq \{2, \dots, x\}$ with $\sum_{a \in A} 1/a \le C$, at least
$\kappa x/(\log x)^c$ integers $m \in \{1, \dots, x\}$ are divisible by no element of $A$.

It asserts, for $A \subseteq \{2, \ldots, x\}$, the negation of the proposition [Erdős Problem 784
for reciprocal sums above one](sieve-lower-bound-large-reciprocal-sum.md) (Problem 784 is posed for
$A \subseteq [1, x]$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #784, https://www.erdosproblems.com/784 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "For fixed $C>1$ Ruzsa answered this
  question in the negative.").
- I. Z. Ruzsa, On the small sieve. II. Sifting by composite numbers, J. Number Theory (1982),
  260–268.
- E. Saias, Applications des entiers à diviseurs denses, Acta Arith. (1998), 225–240.
- A. Weingartner, The Schinzel–Szekeres function, Res. Number Theory (2025), Paper No. 63,
  arXiv:2310.13038, https://arxiv.org/abs/2310.13038.
-/
public theorem sieveLowerBoundLargeReciprocalSum_refuted :
    ¬ sieveLowerBoundLargeReciprocalSum := by
  rintro ⟨C, hC, h⟩
  exact large_sieve_fails hC h

end MathlibExt.NumberTheory.SmallSieveReciprocalSumErdosProblem784Wanted
