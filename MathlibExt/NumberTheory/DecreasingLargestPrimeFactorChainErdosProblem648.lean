/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Increasing integers with decreasing largest prime factors (Erdős Problem 648)

The extremal function `decreasingPrimeFactorChain n` is the largest length of a strictly
increasing sequence of integers in `[2, n)` whose largest prime factors strictly decrease.
The upper bound separates small largest prime factors from small complementary divisors.
For the lower bound we take increasing multiples of descending primes whose squares exceed `n`.
The prime number theorem supplies both asymptotic bounds and proves
`decreasingPrimeFactorChainOrder_holds`.

Sources:
* T. F. Bloom, Erdős Problems, Problem #648, https://www.erdosproblems.com/648.
* S. Cambie, On Erdős problem #648, arXiv:2503.22691 (2025),
  https://arxiv.org/abs/2503.22691; published in Proceedings of the American Mathematical Society
  153 (2025), 3315–3317, https://doi.org/10.1090/proc/17279.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648Wanted

open Filter Asymptotics
open scoped Topology

/-!
Source: T. F. Bloom, Erdős Problems, Problem #648, https://www.erdosproblems.com/648 (status SOLVED
(LEAN)). UnsolvedMath record UM-30006968 (`EP-648`), dataset ulamai/UnsolvedMath v1.8.0.

'Estimate `g(n)`' is formalized as Cambie's order `g(n) ≍ (n / log n)^{1/2}` (`Asymptotics.IsTheta`
at `atTop`); his follow-up question whether `g(n) ∼ c (n / log n)^{1/2}` is open and not stated.
`P(m)` is written `m.primeFactors.sup id`, the largest element of `m.primeFactors` (`0` for
`m ≤ 1`), correct for `m ≥ 2`. Compared with the formal-conjectures statement
`ErdosProblems/648.lean` (equivalent; no code imported).
-/

/-- `g(n)`: the largest `t` such that there are integers `2 ≤ a₁ < a₂ < ⋯ < a_t < n` with
`P(a₁) > P(a₂) > ⋯ > P(a_t)` (bounded by `n`). -/
noncomputable def decreasingPrimeFactorChain (n : ℕ) : ℕ :=
  sSup {t | ∃ a : Fin t → ℕ, StrictMono a ∧ (∀ i, 2 ≤ a i ∧ a i < n) ∧
    StrictAnti fun i => (a i).primeFactors.sup id}

/-- Erdős Problem 648, in the form of its solution: `g(n) ≍ (n / log n)^{1/2}`. -/
def decreasingPrimeFactorChainOrder : Prop :=
  Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (decreasingPrimeFactorChain n : ℝ))
    fun n => Real.sqrt (n / Real.log n)

private theorem admissible_bdd (n : ℕ) :
    BddAbove {t | ∃ a : Fin t → ℕ, StrictMono a ∧ (∀ i, 2 ≤ a i ∧ a i < n) ∧
      StrictAnti fun i => (a i).primeFactors.sup id} := by
  refine ⟨n, ?_⟩
  rintro t ⟨a, ha, hn, _⟩
  have h := Fintype.card_le_of_injective (fun i : Fin t => (⟨a i, (hn i).2⟩ : Fin n))
    (fun i j hij => ha.injective (congrArg Fin.val hij))
  simpa using h

private theorem admissible_zero (n : ℕ) :
    0 ∈ {t | ∃ a : Fin t → ℕ, StrictMono a ∧ (∀ i, 2 ≤ a i ∧ a i < n) ∧
      StrictAnti fun i => (a i).primeFactors.sup id} := by
  exact ⟨Fin.elim0, by intro i; exact i.elim0, by intro i; exact i.elim0,
    by intro i; exact i.elim0⟩

private theorem largest_factor_mem (m : ℕ) (hm : 2 ≤ m) :
    m.primeFactors.sup id ∈ m.primeFactors := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup (f := id) (m.primeFactors)
    (Nat.nonempty_primeFactors.mpr (by omega))
  exact he ▸ hp

private theorem quotient_strictMono (t : ℕ) (a : Fin t → ℕ) (ha : StrictMono a)
    (hmin : ∀ i, 2 ≤ a i) (hp : StrictAnti fun i => (a i).primeFactors.sup id) :
    StrictMono fun i => a i / (a i).primeFactors.sup id := by
  intro i j hij
  have hi := Nat.dvd_of_mem_primeFactors (largest_factor_mem (a i) (hmin i))
  have hj := Nat.dvd_of_mem_primeFactors (largest_factor_mem (a j) (hmin j))
  have he_i := Nat.div_mul_cancel hi
  have he_j := Nat.div_mul_cancel hj
  have hlt := ha hij
  have hplt := hp hij
  by_contra h
  have hqle := Nat.le_of_not_gt h
  have hprod := Nat.mul_le_mul hqle (Nat.le_of_lt hplt)
  exact hlt.not_ge (by simpa only [he_i, he_j] using hprod)

private theorem admissible_upper (n b t : ℕ) (hb : 0 < b) (a : Fin t → ℕ)
    (ha : StrictMono a) (hn : ∀ i, 2 ≤ a i ∧ a i < n)
    (hp : StrictAnti fun i => (a i).primeFactors.sup id) :
    t ≤ Nat.primeCounting b + n / b + 1 := by
  classical
  let small := Finset.univ.filter fun i : Fin t => (a i).primeFactors.sup id ≤ b
  let large := Finset.univ.filter fun i : Fin t => ¬ (a i).primeFactors.sup id ≤ b
  have hsmall : small.card ≤ Nat.primeCounting b := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun i => (a i).primeFactors.sup id)
    · intro i hi
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hi).2,
        Nat.prime_of_mem_primeFactors (largest_factor_mem (a i) (hn i).1)⟩
    · exact hp.injective.injOn
  have hlarge : large.card ≤ n / b + 1 := by
    have hq := quotient_strictMono t a ha (fun i => (hn i).1) hp
    have hc := Finset.card_le_card_of_injOn (fun i => a i / (a i).primeFactors.sup id)
      (t := Finset.range (n / b + 1)) (s := large)
    have hmap : Set.MapsTo (fun i => a i / (a i).primeFactors.sup id) large
        (Finset.range (n / b + 1)) := by
      intro i hi
      have hpb : b ≤ (a i).primeFactors.sup id := by
        have := (Finset.mem_filter.mp hi).2
        omega
      have hdiv := (Nat.div_le_div_left hpb hb).trans
        (Nat.div_le_div_right (Nat.le_of_lt (hn i).2))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)
    simpa using hc hmap hq.injective.injOn
  have hsum : small.card + large.card = t := by
    simpa [small, large] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin t => (a i).primeFactors.sup id ≤ b))
  omega

private theorem chain_upper (n b : ℕ) (hb : 0 < b) :
    decreasingPrimeFactorChain n ≤ Nat.primeCounting b + n / b + 1 := by
  apply csSup_le ⟨0, admissible_zero n⟩
  rintro t ⟨a, ha, hn, hp⟩
  exact admissible_upper n b t hb a ha hn hp

private def greedy (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (greedy p i / p i + 1) * p i

private theorem greedy_step (p : ℕ → ℕ) (hp : ∀ i, 0 < p i) (i : ℕ) :
    greedy p i < greedy p (i + 1) ∧ greedy p (i + 1) ≤ greedy p i + p i := by
  rw [greedy]
  constructor
  · exact (Nat.div_lt_iff_lt_mul (hp i)).mp (Nat.lt_succ_self _)
  · have he := Nat.mod_add_div (greedy p i) (p i)
    nlinarith [Nat.zero_le (greedy p i % p i)]

private theorem chain_from_primes (n b t : ℕ) (p : Fin t → ℕ)
    (hp : ∀ i, (p i).Prime ∧ p i ≤ b ∧ n < p i * p i)
    (hanti : StrictAnti p) (hbound : t * b < n) :
    t ≤ decreasingPrimeFactorChain n := by
  classical
  let ps : ℕ → ℕ := fun i => if hi : i < t then p ⟨i, hi⟩ else 2
  have hpos : ∀ i, 0 < ps i := by
    intro i
    dsimp [ps]
    split
    · exact (hp _).1.pos
    · decide
  have hmono : StrictMono (greedy ps) := strictMono_nat_of_lt_succ
    (fun i => (greedy_step ps hpos i).1)
  have hg_bound : ∀ i, i ≤ t → greedy ps i ≤ i * b := by
    intro i
    induction i with
    | zero => simp [greedy]
    | succ i ih =>
      intro hit
      have hi : i < t := by omega
      have hpi : ps i ≤ b := by simpa [ps, hi] using (hp ⟨i, hi⟩).2.1
      have hstep := (greedy_step ps hpos i).2
      have := ih (by omega)
      nlinarith
  let a : Fin t → ℕ := fun i => greedy ps (i.val + 1)
  have ha_prime : ∀ i, (a i).primeFactors.sup id = p i := by
    intro i
    let q := greedy ps i.val / p i + 1
    have hai : a i = q * p i := by simp [a, greedy, ps, q]
    have hqpos : 0 < q := by exact Nat.succ_pos _
    have hai_lt : a i < n := lt_of_le_of_lt
      ((hg_bound (i.val + 1) (by omega)).trans (Nat.mul_le_mul_right b (by omega))) hbound
    have hq_lt : q < p i := by
      have he : q * p i < p i * p i := hai ▸ hai_lt.trans (hp i).2.2
      exact (Nat.mul_lt_mul_right (hp i).1.pos).mp he
    rw [hai, Nat.primeFactors_mul hqpos.ne' (hp i).1.ne_zero, (hp i).1.primeFactors,
      Finset.sup_union]
    simp only [Finset.sup_singleton, id_eq]
    change max (q.primeFactors.sup id) (p i) = p i
    apply max_eq_right
    apply Finset.sup_le
    intro r hr
    exact (Nat.le_of_mem_primeFactors hr).trans hq_lt.le
  apply le_csSup (admissible_bdd n)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    exact hmono (by change i.val + 1 < j.val + 1; omega)
  · intro i
    have hai : a i = (greedy ps i.val / p i + 1) * p i := by
      simp [a, greedy, ps]
    constructor
    · rw [hai]
      exact (hp i).1.two_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact lt_of_le_of_lt
        ((hg_bound (i.val + 1) (by omega)).trans (Nat.mul_le_mul_right b (by omega))) hbound
  · intro i j hij
    simp only [ha_prime]
    exact hanti hij

private theorem chain_finset_lower (n b : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ b ∧ n < p * p) (hbound : s.card * b < n) :
    s.card ≤ decreasingPrimeFactorChain n := by
  classical
  let e := s.orderIsoOfFin rfl
  let p : Fin s.card → ℕ := fun i => (e i.rev).val
  apply chain_from_primes n b s.card p ?_ ?_ hbound
  · intro i
    exact hs _ (e i.rev).property
  · intro i j hij
    exact e.strictMono (Fin.rev_lt_rev.mpr hij)

private theorem prime_interval_bounds : ∀ᶠ x : ℝ in atTop,
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x ∧
    x / (8 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) -
      (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
  have hpnt : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) /
      (x / Real.log x)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hc : Tendsto (fun x : ℝ => Real.log 2 / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hratio : Tendsto (fun x : ℝ => ((x / 2) / Real.log (x / 2)) /
      (x / Real.log x)) atTop (𝓝 (1 / 2)) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop
      (𝓝 (1 / 2))).div
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub hc)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    convert hh.congr' ?_ using 1
    · norm_num
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hxl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hhalf : Real.log (x / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
      dsimp only [Pi.div_apply, Pi.sub_apply]
      rw [Real.log_div (by linarith) (by norm_num)] at hhalf ⊢
      field_simp
  have hsmall : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) /
      (x / Real.log x)) atTop (𝓝 (1 / 2)) := by
    have hh := (hpnt.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).mul
      hratio
    convert hh.congr' ?_ using 1
    · norm_num
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hhalf : Real.log (x / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hx0 : x / 2 ≠ 0 := by linarith
      dsimp only [Function.comp_def, id_eq]
      field_simp
  filter_upwards [eventually_gt_atTop (2 : ℝ),
    hpnt.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    hpnt.eventually_const_lt (by norm_num : (7 / 8 : ℝ) < 1),
    hsmall.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with x hx hhi hlo hsm
  have hbase : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
  have hhi' := (div_lt_iff₀ hbase).mp hhi
  have hlo' := (lt_div_iff₀ hbase).mp hlo
  have hsm' := (div_lt_iff₀ hbase).mp hsm
  constructor
  · simpa only [mul_div_assoc] using hhi'.le
  · have he : x / (8 * Real.log x) = (x / Real.log x) / 8 := by ring
    rw [he]
    linarith

private theorem scale_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (n / Real.log n)) atTop atTop := by
  have hzero : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log n / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (Real.log_pos hn') (by linarith)
  have hgt : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hinv := (hgt.inv_tendsto_nhdsGT_zero).congr (fun n => inv_div _ _)
  exact Real.tendsto_sqrt_atTop.comp hinv

private theorem threshold_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))] with n hn
  apply Real.sqrt_le_sqrt
  exact le_mul_of_one_le_right (Nat.cast_nonneg n) hn

private theorem threshold_facts (n : ℕ) (hn : (1 : ℝ) < n)
    (hl : 4096 ≤ Real.log n) (hs : 1 ≤ Real.sqrt (n / Real.log n)) :
    Real.sqrt ((n : ℝ) * Real.log n) = Real.sqrt (n / Real.log n) * Real.log n ∧
    (Real.sqrt ((n : ℝ) * Real.log n) / 8) ^ 2 = (n : ℝ) * Real.log n / 64 ∧
    2 < Real.sqrt ((n : ℝ) * Real.log n) / 8 ∧
    Real.log n / 4 ≤ Real.log (Real.sqrt ((n : ℝ) * Real.log n) / 8) ∧
    Real.log (Real.sqrt ((n : ℝ) * Real.log n) / 8) ≤ Real.log n ∧
    Real.log n / 2 ≤ Real.log (Real.sqrt ((n : ℝ) * Real.log n)) := by
  have hlpos : 0 < Real.log n := by linarith
  have hHpos : 0 < Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_pos.mpr (by positivity)
  have he : Real.sqrt ((n : ℝ) * Real.log n) =
      Real.sqrt (n / Real.log n) * Real.log n := by
    calc
      Real.sqrt ((n : ℝ) * Real.log n) =
          Real.sqrt (((n : ℝ) / Real.log n) * Real.log n ^ 2) := by
        congr 1
        field_simp
      _ = Real.sqrt (n / Real.log n) * Real.sqrt (Real.log n ^ 2) :=
        Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (n / Real.log n) * Real.log n := by rw [Real.sqrt_sq hlpos.le]
  have hsq : (Real.sqrt ((n : ℝ) * Real.log n) / 8) ^ 2 =
      (n : ℝ) * Real.log n / 64 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hlog : Real.log (Real.sqrt ((n : ℝ) * Real.log n)) =
      (Real.log n + Real.log (Real.log n)) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by linarith) hlpos.ne']
  have hlogx : Real.log (Real.sqrt ((n : ℝ) * Real.log n) / 8) =
      (Real.log n + Real.log (Real.log n)) / 2 - Real.log 8 := by
    rw [Real.log_div hHpos.ne' (by norm_num), hlog]
  have hll0 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg (by linarith)
  have hll1 := Real.log_le_sub_one_of_pos hlpos
  have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
  have h80 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine ⟨he, hsq, ?_, ?_, ?_, ?_⟩
  · rw [he]
    nlinarith
  · rw [hlogx]
    linarith
  · rw [hlogx]
    linarith
  · rw [hlog]
    linarith

private theorem chain_upper_estimate (n : ℕ) (S H : ℝ) (hs : 1 ≤ S) (hS0 : 0 ≤ S)
    (he : H = S * Real.log n) (hSH : S * H = (n : ℝ)) (hH2 : 2 < H)
    (hlogH : 0 < Real.log H) (hlH : Real.log n / 2 ≤ Real.log H)
    (hpiH : (Nat.primeCounting ⌊H⌋₊ : ℝ) ≤ 2 * H / Real.log H) :
    (decreasingPrimeFactorChain n : ℝ) ≤ 7 * S := by
  have hH0 : 0 < H := by linarith
  let B := ⌊H⌋₊
  have hBpos : 0 < B := Nat.floor_pos.mpr (by linarith)
  have hBhalf : H / 2 ≤ (B : ℝ) := by
    have := Nat.lt_floor_add_one H
    dsimp [B]
    linarith
  have hpi : (Nat.primeCounting B : ℝ) ≤ 4 * S := by
    apply hpiH.trans
    apply (div_le_iff₀ hlogH).mpr
    nlinarith only [he, mul_le_mul_of_nonneg_left hlH hS0]
  have hdivNat : ((n / B : ℕ) : ℝ) * (B : ℝ) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n B
  have hdiv : ((n / B : ℕ) : ℝ) ≤ 2 * S := by
    have hh := (mul_le_mul_of_nonneg_left hBhalf
      (Nat.cast_nonneg (n / B))).trans hdivNat
    nlinarith only [hh, hSH, hH0]
  have hg : (decreasingPrimeFactorChain n : ℝ) ≤
      (Nat.primeCounting B : ℝ) + ((n / B : ℕ) : ℝ) + 1 := by
    exact_mod_cast chain_upper n B hBpos
  linarith only [hg, hpi, hdiv, hs]

private theorem chain_lower_estimate (n : ℕ) (S X : ℝ) (hn' : (1 : ℝ) < n)
    (hS0 : 0 ≤ S) (hl : 256 ≤ Real.log n) (hX2 : 2 < X)
    (hXsq : X ^ 2 = (n : ℝ) * Real.log n / 64)
    (hlX : Real.log n / 4 ≤ Real.log X) (hlX' : Real.log X ≤ Real.log n)
    (hXS : X = S * Real.log n / 8)
    (hpiX : (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ 2 * X / Real.log X ∧
      X / (8 * Real.log X) ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) -
        (Nat.primeCounting ⌊X / 2⌋₊ : ℝ)) :
    S / 64 ≤ (decreasingPrimeFactorChain n : ℝ) := by
  classical
  have hX0 : 0 ≤ X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  let A := ⌊X / 2⌋₊
  let B := ⌊X⌋₊
  let s := Nat.primesLE B \ Nat.primesLE A
  have hAB : A ≤ B := Nat.floor_mono (by linarith)
  have hcard : (s.card : ℝ) = (Nat.primeCounting B : ℝ) - Nat.primeCounting A := by
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hAB),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.cast_sub (Nat.monotone_primeCounting hAB)]
  have hcardLE : (s.card : ℝ) ≤ Nat.primeCounting B := by
    rw [hcard]
    have : (0 : ℝ) ≤ Nat.primeCounting A := Nat.cast_nonneg _
    linarith
  have hboundReal : (s.card : ℝ) * (B : ℝ) < n := by
    calc
      (s.card : ℝ) * (B : ℝ) ≤ (Nat.primeCounting B : ℝ) * X :=
        mul_le_mul hcardLE (Nat.floor_le hX0) (Nat.cast_nonneg B)
          (Nat.cast_nonneg (Nat.primeCounting B))
      _ ≤ (2 * X / Real.log X) * X := mul_le_mul_of_nonneg_right hpiX.1 hX0
      _ ≤ (n : ℝ) / 8 := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hlogX).mpr
        nlinarith only [hXsq, mul_le_mul_of_nonneg_left hlX (Nat.cast_nonneg n)]
      _ < n := by linarith
  have hbound : s.card * B < n := by exact_mod_cast hboundReal
  have hvalid : ∀ p ∈ s, p.Prime ∧ p ≤ B ∧ n < p * p := by
    intro p hp
    have hmem := Finset.mem_sdiff.mp hp
    have hpb := Nat.mem_primesLE.mp hmem.1
    have hpa : A < p := by
      by_contra h
      exact hmem.2 (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_gt h, hpb.2⟩)
    have hpX : X / 2 < (p : ℝ) := (Nat.lt_floor_add_one (X / 2)).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt hpa)
    have hsq : (X / 2) ^ 2 < (p : ℝ) ^ 2 :=
      (sq_lt_sq₀ (by linarith) (Nat.cast_nonneg p)).mpr hpX
    have hnX : (n : ℝ) ≤ (X / 2) ^ 2 := by
      rw [div_pow, hXsq]
      nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
    refine ⟨hpb.2, hpb.1, ?_⟩
    have : (n : ℝ) < (p : ℝ) * p := by nlinarith only [hsq, hnX]
    exact_mod_cast this
  have hchain : (s.card : ℝ) ≤ decreasingPrimeFactorChain n := by
    exact_mod_cast chain_finset_lower n B s hvalid hbound
  apply le_trans ?_ hchain
  rw [hcard]
  apply le_trans ?_ hpiX.2
  apply (le_div_iff₀ (by positivity : 0 < 8 * Real.log X)).mpr
  nlinarith only [hXS, mul_le_mul_of_nonneg_left hlX' hS0]

private theorem chain_bounds : ∀ᶠ n : ℕ in atTop,
    Real.sqrt (n / Real.log n) / 64 ≤ (decreasingPrimeFactorChain n : ℝ) ∧
    (decreasingPrimeFactorChain n : ℝ) ≤ 7 * Real.sqrt (n / Real.log n) := by
  classical
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX := threshold_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 8)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually (eventually_ge_atTop 4096),
    scale_tendsto.eventually (eventually_ge_atTop 1),
    threshold_tendsto.eventually prime_interval_bounds,
    hX.eventually prime_interval_bounds] with n hn hl hs hpiH hpiX
  dsimp only [Function.comp_def] at hl
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlpos : 0 < Real.log n := by linarith
  let S := Real.sqrt (n / Real.log n)
  let H := Real.sqrt ((n : ℝ) * Real.log n)
  let X := H / 8
  have hf := threshold_facts n hn' hl hs
  have he : H = S * Real.log n := hf.1
  have hXsq : X ^ 2 = (n : ℝ) * Real.log n / 64 := hf.2.1
  have hX2 : 2 < X := hf.2.2.1
  have hlX : Real.log n / 4 ≤ Real.log X := hf.2.2.2.1
  have hlX' : Real.log X ≤ Real.log n := hf.2.2.2.2.1
  have hlH : Real.log n / 2 ≤ Real.log H := hf.2.2.2.2.2
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hH2 : 2 < H := by dsimp [X] at hX2; linarith
  have hlogH : 0 < Real.log H := by linarith
  have hSH : S * H = (n : ℝ) := by
    have hsq : S ^ 2 = (n : ℝ) / Real.log n := Real.sq_sqrt (by positivity)
    rw [he]
    nlinarith [div_mul_cancel₀ (n : ℝ) hlpos.ne']
  have hupper := chain_upper_estimate n S H hs hS0 he hSH hH2 hlogH hlH hpiH.1
  have hlower := chain_lower_estimate n S X hn' hS0 (by linarith) hX2 hXsq hlX hlX'
    (by dsimp [X]; rw [he]) hpiX
  exact ⟨hlower, hupper⟩

/--
Resolved true: Cambie proved `g(n) ≍ (n / log n)^{1/2}` (whether `g(n) ∼ c (n / log n)^{1/2}`,
necessarily with `2 ≤ c ≤ 2√2`, is open); erdosproblems.com/648 lists the problem as solved, with a
Lean proof of the formal-conjectures statement. Source: T. F. Bloom, Erdős Problems, Problem #648,
https://www.erdosproblems.com/648 (status SOLVED (LEAN)); resolution: S. Cambie, On Erdős problem
#648, arXiv:2503.22691 (2025), erdosproblems.com/648: Cambie proved g(n) ≍ (n / log n)^{1/2};
abstract: 'We establish the order of the maximum length of an increasing sequence, bounded by n, in
which the largest prime divisor of the elements form a decreasing sequence',
https://arxiv.org/abs/2503.22691.
-/
public theorem decreasingPrimeFactorChainOrder_holds : decreasingPrimeFactorChainOrder
    := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 7
    filter_upwards [chain_bounds] with n hn
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hn.2
  · apply Asymptotics.IsBigO.of_bound 64
    filter_upwards [chain_bounds] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith [hn.1]

end MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648Wanted
