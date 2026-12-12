/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.NumberTheory.PollackPomeranceSieve
import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-!
# Comparing the totient with the totient of its complement

The proportion of natural numbers `n < N` satisfying `φ(n - φ(n)) < φ(n)` tends to `1`.
The proof compares finite Euler products, bounds the mean contribution of large prime factors,
and sieves by primes congruent to `1` modulo a fixed factorial.

## References

* T. F. Bloom, Erdős Problems, Problem #1064, https://www.erdosproblems.com/1064.
* F. Luca and C. Pomerance, On some problems of Mąkowski-Schinzel and Erdős concerning the
  arithmetical functions φ and σ, Colloq. Math. (2002), 111-130.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted

open Filter Finset
open scoped Topology

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1064, https://www.erdosproblems.com/1064 (status
PROVED). UnsolvedMath record UM-30007150 (`EP-1064`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

"Almost all" is natural density `1`, written as the proportion of `n < N` tending to `1`. `n - φ(n)`
is truncated subtraction, harmless since `φ(n) ≤ n`. Compared
with the formal-conjectures statement `ErdosProblems/1064.lean` (equivalent; no code imported).
-/

/-- The proportion of `n < N` with `φ(n - φ(n)) < φ(n)`. -/
noncomputable def totientExceedsProportion (N : ℕ) : ℝ :=
  (((Finset.range N).filter fun n => Nat.totient (n - Nat.totient n) < Nat.totient n).card : ℝ) / N

/-- Erdős Problem 1064, first part: `φ(n) > φ(n - φ(n))` for almost all `n` (natural density `1`).
-/
def totientExceedsAlmostAll : Prop :=
  Filter.Tendsto totientExceedsProportion Filter.atTop (nhds 1)


private lemma product_lower (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hfa := hf a (mem_insert_self _ _)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (hfs i hi).1
    have hmul := mul_le_mul_of_nonneg_left (ih hfs) (sub_nonneg.mpr hfa.2)
    nlinarith

private lemma totient_real (n : ℕ) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] using h

private lemma prime_factor_bounds {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)

private lemma complement_lt (n : ℕ) (hn : 0 < n) (s : Finset ℕ) (c : ℝ)
    (hc : 0 < c)
    (hs : ∀ p ∈ s, p ∣ Nat.totient n)
    (hsmall : c ≤ ∏ p ∈ n.primeFactors ∩ s, (1 - (p : ℝ)⁻¹))
    (htail : ∑ p ∈ n.primeFactors \ s, (p : ℝ)⁻¹ < c / 2) :
    Nat.totient (n - Nat.totient n) < Nat.totient n := by
  classical
  let t := n.primeFactors ∩ s
  let u := n.primeFactors \ s
  let b : ℝ := ∏ p ∈ t, (1 - (p : ℝ)⁻¹)
  let a : ℝ := ∏ p ∈ u, (1 - (p : ℝ)⁻¹)
  let T : ℝ := ∑ p ∈ u, (p : ℝ)⁻¹
  have hbn : 0 ≤ b := prod_nonneg fun p hp => by
    have hb := prime_factor_bounds (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)
    linarith
  have hb1 : b ≤ 1 := prod_le_one₀ (fun p hp => by
    have hb := prime_factor_bounds (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)
    linarith) fun p hp => by
    have hb := prime_factor_bounds (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)
    linarith
  have hc1 : c ≤ 1 := hsmall.trans hb1
  have hT0 : 0 ≤ T := sum_nonneg fun p hp => by positivity
  have hT1 : T < 1 / 2 := htail.trans_le (by linarith)
  have ha : 1 - T ≤ a := product_lower u _ fun p hp => by
    have hb := prime_factor_bounds (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
    constructor <;> linarith
  have hphi : (Nat.totient n : ℝ) = n * (b * a) := by
    rw [totient_real]
    change _ = n * ((∏ p ∈ t, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ u, (1 - (p : ℝ)⁻¹))
    rw [← prod_union (disjoint_sdiff_inter n.primeFactors s).symm]
    congr 2
    ext p
    simp
  have hphi0 := Nat.totient_pos.mpr hn
  by_cases hm : n - Nat.totient n = 0
  · simpa [hm] using hphi0
  have hsub : (n - Nat.totient n : ℕ) = n - (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.cast_sub (Nat.totient_le n)
  have hsubset : t ⊆ (n - Nat.totient n).primeFactors := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp1,
      Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp1) (hs p hp2), hm⟩
  have hcomp : (Nat.totient (n - Nat.totient n) : ℝ) ≤ (n - Nat.totient n : ℕ) * b := by
    rw [totient_real]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply prod_le_prod_of_subset_of_le_one₀ hsubset
    · intro p hp
      have hb := prime_factor_bounds (Nat.prime_of_mem_primeFactors hp)
      linarith
    · intro p hp _
      have hb := prime_factor_bounds (Nat.prime_of_mem_primeFactors hp)
      linarith
  have hnb := mul_le_mul_of_nonneg_left ha hbn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnt := mul_le_mul_of_nonneg_left hnb hn0.le
  rw [← mul_assoc, ← hphi] at hnt
  have hTphi : (n : ℝ) * T < Nat.totient n := by
    nlinarith
  rw [hsub] at hcomp
  exact_mod_cast (lt_of_le_of_lt hcomp (by nlinarith :
    ((n : ℝ) - Nat.totient n) * b < Nat.totient n))

private noncomputable def oddProduct (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (1 - (2 * (i : ℝ) + 3)⁻¹)

private lemma oddProduct_pos (k : ℕ) : 0 < oddProduct k := by
  apply prod_pos
  intro i hi
  apply sub_pos.mpr
  exact (inv_lt_one₀ (by positivity)).mpr (by have hi0 := Nat.cast_nonneg (α := ℝ) i; linarith)

private lemma oddProduct_sq (k : ℕ) : 1 ≤ (2 * (k : ℝ) + 1) * oddProduct k ^ 2 := by
  induction k with
  | zero => norm_num [oddProduct]
  | succ k ih =>
    have hstep : 2 * (k : ℝ) + 1 ≤
        (2 * (k : ℝ) + 3) * (1 - (2 * (k : ℝ) + 3)⁻¹) ^ 2 := by
      have hx : 0 < 2 * (k : ℝ) + 3 := by positivity
      field_simp
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hstep (sq_nonneg (oddProduct k))
    have hsucc : oddProduct (k + 1) =
        oddProduct k * (1 - (2 * (k : ℝ) + 3)⁻¹) := by
      exact prod_range_succ _ _
    rw [hsucc, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma small_product_lower (k n : ℕ) :
    oddProduct k / 2 ≤ ∏ p ∈ n.primeFactors ∩ Icc 2 (2 * k + 1),
      (1 - (p : ℝ)⁻¹) := by
  classical
  let A := insert 2 ((range k).image (fun i => 2 * i + 3))
  have hnot : 2 ∉ (range k).image (fun i => 2 * i + 3) := by
    simp only [mem_image, mem_range]
    omega
  have hsub : n.primeFactors ∩ Icc 2 (2 * k + 1) ⊆ A := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
    rcases (Nat.prime_of_mem_primeFactors hp1).eq_two_or_odd' with rfl | ho
    · exact mem_insert_self _ _
    obtain ⟨i, hi⟩ := ho
    have hipos : 0 < i := by
      have hpge := (mem_Icc.mp hp2).1
      omega
    apply mem_insert_of_mem
    apply mem_image.mpr
    have hpmax := (mem_Icc.mp hp2).2
    refine ⟨i - 1, mem_range.mpr ?_, ?_⟩ <;> omega
  have hprod : (∏ p ∈ A, (1 - (p : ℝ)⁻¹)) = oddProduct k / 2 := by
    rw [prod_insert hnot, prod_image (by intro i _ j _ h; dsimp at h; omega)]
    norm_num [oddProduct, Nat.cast_add, Nat.cast_mul]
    ring
  rw [← hprod]
  apply prod_le_prod_of_subset_of_le_one₀ hsub
  · intro p hp
    have hpge : 2 ≤ p := by
      rcases mem_insert.mp hp with rfl | hp
      · omega
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      omega
    have hp0 : 0 < (p : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hpge
    have hb : (p : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hp0).mpr
      (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hpge)
    linarith
  · intro p hp _
    have hinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
    linarith

private lemma exists_cutoff (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 2 / ((2 * (k : ℝ) + 1) * (oddProduct k / 2)) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (2 / ε) ^ 2)
  have hK : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hP := oddProduct_pos k
  have hpos : 0 < (2 * (k : ℝ) + 1) * (oddProduct k / 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (oddProduct_sq k)
    (show 0 ≤ (2 * (k : ℝ) + 1) / 4 by positivity)
  have hKB : 2 / ε < (2 * (k : ℝ) + 1) * (oddProduct k / 2) := by
    have hB : 0 < 2 / ε := by positivity
    nlinarith
  refine ⟨k, (div_lt_iff₀ hpos).mpr ?_⟩
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp hKB


private lemma progression_sum_large (M : ℕ) (hM : 0 < M) (B : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≡ 1 [MOD M]) ∧
      B < ∑ p ∈ s, (1 : ℝ) / p := by
  classical
  let f : ℝ → ℝ := fun x => ∑' p : Nat.Primes, (p.val : ℝ) ^ (-x)
  have hF : Tendsto f (𝓝[>] 1) atTop := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
      MetaMathlibExt.NumberTheory.PrimeCounting.prime_sums_near_one.1
    apply tendsto_atTop.2
    intro b
    have hlim : 1 < 1 + Real.exp (-b - C - 1) := lt_add_of_pos_right _ (Real.exp_pos _)
    filter_upwards [hC, Ioc_mem_nhdsGT hlim] with x hx hxx
    have hx0 : 0 < x - 1 := sub_pos.mpr hxx.1
    have hxlog : Real.log (x - 1) ≤ -b - C - 1 := by
      have hexp : x - 1 ≤ Real.exp (-b - C - 1) := by linarith [hxx.2]
      simpa using Real.log_le_log hx0 hexp
    simp only [Real.norm_eq_abs, norm_one, mul_one, one_div, Real.log_inv,
      sub_neg_eq_add] at hx
    change |f x + Real.log (x - 1)| ≤ C at hx
    linarith [(abs_le.mp hx).1]
  let P := {p : ℕ // p.Prime ∧ p ≡ 1 [MOD M]}
  let g : P → ℝ := fun p => 1 / p.val
  have hg : ¬ Summable g := by
    intro hg
    have hratio :=
      MetaMathlibExt.NumberTheory.PrimeCounting.dirichlet_density_primes_arithmetic_progression
        1 M hM (Nat.coprime_one_left M)
    have hpos : 0 < (1 / (Nat.totient M : ℝ)) := by
      exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM))
    have hnum := hratio.pos_mul_atTop hpos hF
    have hevent := hnum.eventually_gt_atTop (∑' p, g p)
    have hright : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
    obtain ⟨x, hx, hxx, hfx⟩ := (hevent.and
      (hright.and (hF.eventually_gt_atTop 0))).exists
    change _ < ((∑' p : P, (p.val : ℝ) ^ (-x)) / f x) * f x at hx
    rw [div_mul_cancel₀ _ hfx.ne'] at hx
    have hle (p : P) : (p.val : ℝ) ^ (-x) ≤ g p := by
      dsimp [g]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast p.prop.1.one_le) (by linarith [show 1 < x from hxx])
    exact hx.not_ge ((hg.of_nonneg_of_le (fun p => by positivity) hle).tsum_le_tsum hle hg)
  have hnonneg : ∀ p, 0 ≤ g p := fun p => by dsimp [g]; positivity
  obtain ⟨t, ht⟩ : ∃ t : Finset P, B < ∑ p ∈ t, g p := by
    by_contra! h
    exact hg (summable_of_sum_le hnonneg h)
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨p, _, rfl⟩ := mem_image.mp hp
    exact p.prop
  · rwa [sum_image (fun _ _ _ _ h => Subtype.ext h)]

private lemma totient_divisibility_density (M : ℕ) (hM : 0 < M) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n => ¬ M ∣ Nat.totient n).card : ℝ) / N)
      atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hsieve⟩ := MetaMathlibExt.card_free_of_prime_set_le_exp_neg_sum_inv
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨s, hs, hsum⟩ := progression_sum_large M hM (Real.log (C / ε))
  have hconst : C * Real.exp (-(∑ p ∈ s, (1 : ℝ) / p)) < ε := by
    have hce : 0 < C / ε := div_pos hC hε
    have hexp := Real.exp_lt_exp.mpr (neg_lt_neg hsum)
    have heq : C * Real.exp (-Real.log (C / ε)) = ε := by
      rw [Real.exp_neg, Real.exp_log hce]
      field_simp
    exact (mul_lt_mul_of_pos_left hexp hC).trans_eq heq
  filter_upwards [eventually_ge_atTop (max 2 (s.sup id))] with N hN
  have hN0 : 0 < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left _ _).trans hN)
  have hsub : (range N).filter (fun n => ¬ M ∣ Nat.totient n) ⊆
      (Icc 1 N).filter (fun n => ∀ p ∈ (s : Set ℕ), ¬ p ∣ n) := by
    intro n hn
    obtain ⟨hnN, hnM⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by intro h; subst n; exact hnM (by simp)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, (mem_range.mp hnN).le⟩, ?_⟩
    intro p hp hpn
    have hpt := Nat.totient_dvd_of_dvd hpn
    have hpm : M ∣ Nat.totient p := by
      rw [Nat.totient_prime (hs p hp).1]
      exact (hs p hp).2.symm.dvd'
    exact hnM (hpm.trans hpt)
  have hsup : s ⊆ Iic N := by
    intro p hp
    exact mem_Iic.mpr ((le_sup (f := id) hp).trans ((le_max_right _ _).trans hN))
  have hsumid : (∑ p ∈ Iic N, if p ∈ s then (1 : ℝ) / p else 0) =
      ∑ p ∈ s, (1 : ℝ) / p := by
    calc
      _ = ∑ p ∈ s, if p ∈ s then (1 : ℝ) / p else 0 := by
        symm
        exact sum_subset hsup (fun p hp hps => by simp [hps])
      _ = _ := sum_congr rfl (fun p hp => by simp [hp])
  have hcount := hsieve (s : Set ℕ) (fun p hp => (hs p hp).1) (N : ℝ) (by
    exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) ((le_max_left _ _).trans hN))
  simp only [Nat.floor_natCast, sum_filter, Finset.mem_coe] at hcount
  rw [hsumid] at hcount
  have hle : (((range N).filter fun n => ¬ M ∣ Nat.totient n).card : ℝ) / N ≤
      C * Real.exp (-(∑ p ∈ s, (1 : ℝ) / p)) := by
    apply (div_le_iff₀ hN0).mpr
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by
      simpa only [mul_assoc, mul_comm, mul_left_comm, Finset.mem_coe] using hcount)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle.trans_lt hconst


private noncomputable def primeTail (K n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors \ Icc 2 K, (p : ℝ)⁻¹

private lemma primeTail_mean (K N : ℕ) (hK : 0 < K) :
    ∑ n ∈ Ioc 0 N, primeTail K n ≤ (N : ℝ) / K := by
  have hsum : ∑ n ∈ Ioc 0 N, primeTail K n ≤
      ∑ n ∈ Ioc 0 N, ∑ p ∈ Ioc K N, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
    apply sum_le_sum
    intro n hn
    have hsub : n.primeFactors \ Icc 2 K ⊆ Ioc K N := by
      intro p hp
      obtain ⟨hpn, hpK⟩ := mem_sdiff.mp hp
      have hp2 := (Nat.prime_of_mem_primeFactors hpn).two_le
      have hpmax := Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_primeFactors hpn)
      exact mem_Ioc.mpr ⟨by simp only [mem_Icc] at hpK; omega, hpmax.trans (mem_Ioc.mp hn).2⟩
    calc
      primeTail K n = ∑ p ∈ n.primeFactors \ Icc 2 K,
          if p ∣ n then (p : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro p hp
        rw [ite_eq_left (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by split_ifs <;> positivity)
  rw [sum_comm] at hsum
  have hinner (p : ℕ) :
      (∑ n ∈ Ioc 0 N, if p ∣ n then (p : ℝ)⁻¹ else 0) = (N / p : ℕ) * (p : ℝ)⁻¹ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [hinner] at hsum
  have hle : ∑ p ∈ Ioc K N, (N / p : ℕ) * (p : ℝ)⁻¹ ≤
      (N : ℝ) * ∑ p ∈ Ioc K N, (p : ℝ)⁻¹ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast lt_trans hK (mem_Ioc.mp hp).1
    have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have hh := mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr hp0.le)
    simpa only [div_eq_mul_inv, pow_two, mul_assoc] using hh
  have htail : ∑ p ∈ Ioc K N, (p : ℝ)⁻¹ ^ 2 ≤ (K : ℝ)⁻¹ := by
    by_cases hKN : K ≤ N
    · exact (show ∑ p ∈ Ioc K N, (p : ℝ)⁻¹ ^ 2 ≤ (K : ℝ)⁻¹ - (N : ℝ)⁻¹ by
        simpa only [inv_pow] using sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' hKN).trans
          (sub_le_self _ (by positivity))
    · simp only [Ioc_eq_empty_of_le (le_of_not_ge hKN), sum_empty]
      positivity
  exact (hsum.trans hle).trans (by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg N))

private lemma tail_count (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (c : ℝ) (hc : 0 < c) :
    (((Ioc 0 N).filter fun n => c / 2 ≤ primeTail K n).card : ℝ) / N ≤ 2 / ((K : ℝ) * c) := by
  classical
  let S := (Ioc 0 N).filter fun n => c / 2 ≤ primeTail K n
  have hcount : (S.card : ℝ) * (c / 2) ≤ (N : ℝ) / K := by
    calc
      (S.card : ℝ) * (c / 2) = ∑ _n ∈ S, c / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, primeTail K n := sum_le_sum fun n hn => (mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Ioc 0 N, primeTail K n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => by
          apply sum_nonneg
          intro p hp
          positivity)
      _ ≤ _ := primeTail_mean K N hK
  have hK0 : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ hN0).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hK0 hc)).mpr
  apply (le_div_iff₀ hK0).mp at hcount
  change (S.card : ℝ) * ((K : ℝ) * c) ≤ 2 * N
  nlinarith

/--
Resolved true: Luca and Pomerance proved that `φ(n) > φ(n - φ(n))` holds on a set of natural density
`1` (indeed `φ(n) > φ(n - φ(n)) + f(n)` for almost all `n` whenever `f(n) = o(n)`);
erdosproblems.com/1064 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#1064, https://www.erdosproblems.com/1064 (status PROVED); resolution: F. Luca and C. Pomerance, On
some problems of Mąkowski-Schinzel and Erdős concerning the arithmetical functions φ and σ, Colloq.
Math. (2002), 111-130; A. Grytczuk, F. Luca and M. Wójtowicz, A conjecture of Erdős concerning
inequalities for the Euler totient function, Publ. Math. Debrecen (2001), 9-16, Luca-Pomerance: φ(n)
> φ(n - φ(n)) has density 1; Grytczuk-Luca-Wójtowicz: φ(n) < φ(n - φ(n)) infinitely often, e.g. n =
15 · 2^k (erdosproblems.com/1064), https://www.erdosproblems.com/1064.
-/
public theorem totientExceedsAlmostAll_holds : totientExceedsAlmostAll := by
  change Tendsto totientExceedsProportion atTop (𝓝 1)
  have hfail : Tendsto (fun N : ℕ =>
      (((range N).filter fun n => ¬ Nat.totient (n - Nat.totient n) < Nat.totient n).card : ℝ) / N)
      atTop (𝓝 0) := by
    classical
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨k, hk⟩ := exists_cutoff (ε / 3) (by positivity)
    let K := 2 * k + 1
    let c := oddProduct k / 2
    let M := Nat.factorial K
    have hK : 0 < K := by omega
    have hc : 0 < c := div_pos (oddProduct_pos k) (by norm_num)
    have hM : 0 < M := Nat.factorial_pos K
    have hdiv := totient_divisibility_density M hM
    have hbad := hdiv.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 3 by positivity))
    obtain ⟨L, hL⟩ := exists_nat_gt (3 / ε)
    filter_upwards [hbad, eventually_ge_atTop (max 1 L)] with N hbadN hN
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
    have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hzero : (1 : ℝ) / N < ε / 3 := by
      have hLN : (L : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
      have hgt := (div_lt_iff₀ hε).mp (hL.trans_le hLN)
      apply (div_lt_iff₀ hN0).mpr
      nlinarith
    let E := (range N).filter fun n => ¬ Nat.totient (n - Nat.totient n) < Nat.totient n
    let F := (range N).filter fun n => ¬ M ∣ Nat.totient n
    let G := (Ioc 0 N).filter fun n => c / 2 ≤ primeTail K n
    have hsub : E ⊆ insert 0 (F ∪ G) := by
      intro n hn
      obtain ⟨hnN, hnfail⟩ := mem_filter.mp hn
      by_cases hn0 : n = 0
      · subst n
        exact mem_insert_self _ _
      apply mem_insert_of_mem
      by_cases hnM : M ∣ Nat.totient n
      · apply mem_union.mpr
        right
        apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, (mem_range.mp hnN).le⟩, ?_⟩
        by_contra! htail
        have hs : ∀ p ∈ Icc 2 K, p ∣ Nat.totient n := by
          intro p hp
          have hpM : p ∣ M := Nat.dvd_factorial
            (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hp).1) (mem_Icc.mp hp).2
          exact hpM.trans hnM
        exact hnfail (complement_lt n (Nat.pos_of_ne_zero hn0) (Icc 2 K) c hc hs
          (small_product_lower k n) htail)
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hnN, hnM⟩))
    have hcard : E.card ≤ F.card + G.card + 1 := calc
      E.card ≤ (insert 0 (F ∪ G)).card := card_le_card hsub
      _ ≤ (F ∪ G).card + 1 := card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) 1
    have hcardR : (E.card : ℝ) ≤ F.card + G.card + 1 := by exact_mod_cast hcard
    have hle := div_le_div_of_nonneg_right hcardR hN0.le
    have htailN := tail_count K N hK hNpos c hc
    have hk' : 2 / ((K : ℝ) * c) < ε / 3 := by
      simpa only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, c] using hk
    change (F.card : ℝ) / N < ε / 3 at hbadN
    change (G.card : ℝ) / N ≤ 2 / ((K : ℝ) * c) at htailN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    change (E.card : ℝ) / N < ε
    rw [add_div, add_div] at hle
    linarith
  have H := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hfail
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard := card_filter_add_card_filter_not (s := range N)
    (p := fun n => Nat.totient (n - Nat.totient n) < Nat.totient n)
  simp only [card_range] at hcard
  unfold totientExceedsProportion
  have hcardR :
      ((((range N).filter fun n =>
        Nat.totient (n - Nat.totient n) < Nat.totient n).card : ℝ) +
      (((range N).filter fun n =>
        ¬ Nat.totient (n - Nat.totient n) < Nat.totient n).card : ℝ)) = N := by
    exact_mod_cast hcard
  field_simp
  linarith

end MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted
