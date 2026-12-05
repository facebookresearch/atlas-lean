/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression
import Mathlib.NumberTheory.Primorial

/-!
# Eventual bound for $C(k)B(k)$ by an explicit logarithm

This module proves `exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul`: for $j \in \{1, 2, 3\}$
and all sufficiently large $k$, $C(k)\,B(k) < e^{\gamma} \log(L^-(k) \log 2.51 - \log p_j)$.

The proof has four steps.

* Abel summation with Mertens' estimate for $\sum_{n \le x} \Lambda(n)/n$ shows that
  $\sum_{p \le n} 1/p - \log\log n$ converges, so the Meissel–Mertens constant $c_1$ is its
  limit.
* Gronwall's theorem $\limsup_{n} \sigma(n)/(n \log\log n) = e^{\gamma}$, applied to
  $n = (N\#)^9$, together with $-\log(1 - 1/p) \ge 1/p$ and the exact contribution of the primes
  $2, 3, 5$, gives $e^{c_1} \le e^{\gamma} \cdot \frac{121}{120} \cdot \frac{4}{15} \cdot
  e^{1/128 + 31/30}$.
* The Euler product $\zeta(2) = \pi^2/6$ gives $B(k) \le \frac{\pi^2}{6}(1 - 1/p_j^2)$. Since
  $p_j \le 5$, the bounds $\pi < 3.1416$ and $e < 2.7182818286$ then show that
  $e^{c_1 - 1/p_j} B(k)$ stays below a constant $M < e^{\gamma}$.
* As $k \to \infty$, $\log L(k) / \log(k+1) \to 1$ and $5/\log L^-(k) \to 0$, while
  $\log(L^-(k) \log 2.51 - \log p_j) \ge \log(k+1)$ for large $k$.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Proposition 1
(`integers-2026-A86-prop-1`).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Real MeasureTheory Set

/-- Mertens' second theorem, existence part: `∑_{p ≤ x} 1/p - log log x` converges. -/
private lemma exists_tendsto_sum_inv_prime_sub_log_log : ∃ L : ℝ, Tendsto (fun x : ℝ =>
    (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), (1 : ℝ) / p) -
      log (log x)) atTop (𝓝 L) := by
  let Λ := ArithmeticFunction.vonMangoldt
  let c (n : ℕ) : ℝ := (if n.Prime then Λ n else 0) / n
  let d (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n
  let A (t : ℝ) := ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n
  let E (t : ℝ) := A t - log t
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hc (n : ℕ) : 0 ≤ c n := by
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have hd (n : ℕ) : 0 ≤ d n := by
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨B₀, hB₀⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le (q := 1) 1 isUnit_one
  simp only [Nat.totient_one, Nat.cast_one, div_one,
    ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    Subsingleton.elim (_ : ZMod 1) 1, ite_true] at hB₀
  have hdsum : Summable d := by
    have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
    simpa only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq, Subsingleton.elim (_ : ZMod 1) 1, ite_true] using h
  let B := B₀ + ∑' n, d n
  have hB (t : ℝ) (ht : 2 ≤ t) : |E t| ≤ B := by
    have hpow := hdsum.sum_le_tsum (Finset.Icc 0 ⌊t⌋₊) (fun n _ => hd n)
    have hsplit : A t + ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, d n =
        ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, Λ n / (n : ℝ) := by
      dsimp only [A]
      rw [← Finset.sum_add_distrib, Finset.Icc_eq_cons_Ioc (Nat.zero_le _),
        Finset.sum_cons, hc0, show d 0 = 0 by simp [d], zero_add, zero_add]
      exact Finset.sum_congr rfl fun n _ => by by_cases hn : n.Prime <;> simp [c, d, hn]
    have h := abs_le.mp (hB₀ t (by linarith))
    rw [← hsplit] at h
    have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, d n := Finset.sum_nonneg fun n _ => hd n
    rw [abs_le]
    dsimp only [E, B]
    constructor <;> linarith [h.1, h.2]
  let f (t : ℝ) : ℝ := (log t)⁻¹
  let g (t : ℝ) : ℝ := -t⁻¹ / log t ^ 2
  let H (t : ℝ) : ℝ := log (log t)
  have htpos (t : ℝ) (ht : 2 ≤ t) : 0 < t := by linarith
  have hlog (t : ℝ) (ht : 2 ≤ t) : 0 < log t := Real.log_pos (by linarith)
  have hf' (t : ℝ) (ht : 2 ≤ t) : HasDerivAt f (g t) t :=
    (Real.hasDerivAt_log (htpos t ht).ne').inv (hlog t ht).ne'
  have hf₀ : Tendsto f atTop (𝓝 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hg_le (t : ℝ) (ht : 2 ≤ t) : g t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (htpos t ht).le)) (sq_nonneg _)
  have hg : IntegrableOn g (Ioi 2) :=
    integrableOn_Ioi_deriv_of_nonpos' hf' (fun t ht => hg_le t ht.le) hf₀
  have hA : Measurable A := Monotone.measurable (fun t u htu =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono htu))
      (fun n _ _ => hc n))
  have hE : Measurable E := hA.sub Real.measurable_log
  have hgE : IntegrableOn (fun t => g t * E t) (Ioi 2) := by
    refine (hg.norm.const_mul B).mono' ((hg.aestronglyMeasurable).mul hE.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs (E t), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t ht.le) (norm_nonneg _)
  have hboundary : Tendsto (fun t => f t * E t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => f t * B) ?_ (by simpa using hf₀.mul_const B)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [norm_mul, Real.norm_eq_abs (f t), Real.norm_eq_abs (E t),
      abs_of_nonneg (inv_nonneg.mpr (hlog t ht).le : 0 ≤ f t)]
    exact mul_le_mul_of_nonneg_left (hB t ht) (inv_nonneg.mpr (hlog t ht).le)
  have hseries : Tendsto (fun x => 1 + f x * E x - (∫ t in (2 : ℝ)..x, g t * E t) - H 2) atTop
      (𝓝 (1 + 0 - (∫ t in Ioi (2 : ℝ), g t * E t) - H 2)) :=
    (((tendsto_const_nhds.add hboundary).sub
      (intervalIntegral_tendsto_integral_Ioi 2 hgE tendsto_id)).sub_const _)
  refine ⟨_, hseries.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have htne (t : ℝ) (ht : t ∈ Icc 2 x) : t ≠ 0 := (htpos t ht.1).ne'
  have hlog_cont : ContinuousOn Real.log (Icc 2 x) :=
    Real.continuousOn_log.mono fun t ht => htne t ht
  have hg_cont : ContinuousOn g (Icc 2 x) :=
    ((continuous_id.continuousOn.inv₀ htne).neg.div (hlog_cont.pow 2)
      (fun t ht => pow_ne_zero _ (hlog t ht.1).ne'))
  have hderiv : EqOn (deriv f) g (Icc 2 x) := fun t ht => (hf' t ht.1).deriv
  have hab := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x
    (fun t ht => (hf' t ht.1).differentiableAt)
    (hg_cont.integrableOn_Icc.congr_fun (fun t ht => (hderiv ht).symm) measurableSet_Icc)
  change (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n * c n) = f x * A x -
    (∫ t in Ioc (2 : ℝ) x, deriv f t * A t) at hab
  have hint : (∫ t in Ioc (2 : ℝ) x, deriv f t * A t) = ∫ t in (2 : ℝ)..x, g t * A t := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      congrArg (· * A t) (hderiv (Ioc_subset_Icc_self ht))
  have hsum : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n * c n) =
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), (1 : ℝ) / p := by
    rw [Finset.sum_filter, Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      simp only [f, c, hn, ite_true, Λ, ArithmeticFunction.vonMangoldt_apply_prime hn]
      field_simp [(hlog n hn₂).ne']
    · simp [c, hn]
  have hmain_int : IntervalIntegrable (fun t => g t * log t) volume 2 x :=
    (hg_cont.mul hlog_cont).intervalIntegrable_of_Icc hx
  have herror_int : IntervalIntegrable (fun t => g t * E t) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hgE.mono_set Ioc_subset_Ioi_self)
  have hmain : (∫ t in (2 : ℝ)..x, g t * log t) = -H x - -H 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hmain_int
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht₀ := (htpos t ht.1).ne'
    have hl := (hlog t ht.1).ne'
    have hH : HasDerivAt H ((log t)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log ht₀)
    have heq : g t * log t = -((log t)⁻¹ * t⁻¹) := by
      dsimp only [g]
      field_simp [hl]
    rw [heq]
    exact hH.neg
  have hsplit : (∫ t in (2 : ℝ)..x, g t * A t) =
      (∫ t in (2 : ℝ)..x, g t * log t) + ∫ t in (2 : ℝ)..x, g t * E t := by
    rw [← intervalIntegral.integral_add hmain_int herror_int]
    congr 1
    funext t
    dsimp [E]
    ring
  have hprod : f x * A x = 1 + f x * E x := by
    dsimp [f, E]
    field_simp [(hlog x hx).ne']
    ring
  rw [hsum, hint, hsplit, hmain, hprod] at hab
  change _ = (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), (1 : ℝ) / p) - H x
  linarith

/-- Gronwall's theorem gives an eventual upper bound for `σ(n) / (n log log n)`. -/
private lemma eventually_sigma_div_lt {b : ℝ} (hb : exp eulerMascheroniConstant < b) :
    ∀ᶠ n : ℕ in atTop, ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * log (log n)) < b := by
  have hG :=
    MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted.gronwall_sigma_limsup
  set u := fun n : ℕ => ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * log (log n)) with hu
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := by
    by_contra h
    have hempty : {a : ℝ | ∀ᶠ n in atTop, u n ≤ a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ha => h ⟨a, ha⟩
    have h0 : limsup u atTop = 0 := by
      rw [Filter.limsup_eq, hempty, Real.sInf_empty]
    have := exp_pos eulerMascheroniConstant
    rw [hG] at h0
    linarith
  exact Filter.eventually_lt_of_limsup_lt (hG ▸ hb) hbdd

/-- The powers of the primorials tend to infinity. -/
private lemma tendsto_primorial_pow {a : ℕ} (ha : a ≠ 0) :
    Tendsto (fun N : ℕ => primorial N ^ a) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M => ?_
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  refine ⟨p, fun N hN => ?_⟩
  have hmem : p ∈ Nat.primesLE N :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hdvd : p ∣ primorial N := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem _ hmem
  calc M ≤ p := hMp
    _ ≤ primorial N := Nat.le_of_dvd (primorial_pos N) hdvd
    _ ≤ primorial N ^ a := Nat.le_self_pow ha _

/-- `σ(n) / n` is multiplicative over the prime powers of `(N#)^a`. -/
private lemma sigma_primorial_pow_div (N a : ℕ) :
    ((ArithmeticFunction.sigma 1 (primorial N ^ a) : ℕ) : ℝ) / ((primorial N ^ a : ℕ) : ℝ) =
      ∏ p ∈ Nat.primesLE N, ((ArithmeticFunction.sigma 1 (p ^ a) : ℕ) : ℝ) / ((p : ℝ) ^ a) := by
  have hprod : primorial N ^ a = ∏ p ∈ Nat.primesLE N, p ^ a := by
    rw [primorial_eq_prod_primesLE, Finset.prod_pow]
  rw [hprod, ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ a) _ ?_,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  · simp [Nat.cast_pow]
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).2).mpr hpq)

/-- The local factor `σ(p^a) / p^a` as a quotient of geometric factors. -/
private lemma sigma_prime_pow_div_eq {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((ArithmeticFunction.sigma 1 (p ^ a) : ℕ) : ℝ) / ((p : ℝ) ^ a) =
      (1 - ((p : ℝ) ^ (a + 1))⁻¹) / (1 - (p : ℝ)⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [geom_sum_eq hp1.ne']
  have h0 : (p : ℝ) ≠ 0 := by positivity
  have h1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp
  ring

/-- `log (1 - t) ≥ -2t` for `0 ≤ t ≤ 1/2`. -/
private lemma neg_two_mul_le_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    -(2 * t) ≤ log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- `-log (1 - 1/p) - 1/p ≥ 0`. -/
private lemma neg_log_one_sub_inv_sub_inv_nonneg {p : ℝ} (hp : 1 < p) :
    0 ≤ -log (1 - p⁻¹) - p⁻¹ := by
  have hpos : 0 < 1 - p⁻¹ := by
    have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    linarith
  have := Real.log_le_sub_one_of_pos hpos
  linarith

/-- The tail error from the omitted factor `1 - p^{-10}`. -/
private lemma sum_primesLE_inv_pow_ten_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, 2 * ((p : ℝ) ^ 10)⁻¹ ≤ 1 / 128 := by
  have hsub : Nat.primesLE N ⊆ Finset.Ioo 1 (N + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_Ioo.mpr ⟨hp'.2.one_lt, Finset.mem_range.mp hp'.1⟩
  have hterm : ∀ p ∈ Nat.primesLE N, 2 * ((p : ℝ) ^ 10)⁻¹ ≤ 1 / 128 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have h8 : (2 : ℝ) ^ 8 ≤ (p : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hp2 8
    have hp0 : (0 : ℝ) < p := by linarith
    rw [show (p : ℝ) ^ 10 = (p : ℝ) ^ 8 * (p : ℝ) ^ 2 by ring, mul_inv]
    have hinv : ((p : ℝ) ^ 8)⁻¹ ≤ ((2 : ℝ) ^ 8)⁻¹ := inv_anti₀ (by positivity) h8
    have hq : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    calc 2 * (((p : ℝ) ^ 8)⁻¹ * ((p : ℝ) ^ 2)⁻¹) ≤ 2 * (((2 : ℝ) ^ 8)⁻¹ * ((p : ℝ) ^ 2)⁻¹) := by
          gcongr
      _ = 1 / 128 * ((p : ℝ) ^ 2)⁻¹ := by ring
  calc ∑ p ∈ Nat.primesLE N, 2 * ((p : ℝ) ^ 10)⁻¹
      ≤ ∑ p ∈ Nat.primesLE N, 1 / 128 * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = 1 / 128 * ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 1 / 128 * ∑ i ∈ Finset.Ioo 1 (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)) (by norm_num)
    _ ≤ 1 / 128 * (2 / ((1 : ℕ) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le 1 (N + 1)) (by norm_num)
    _ = 1 / 128 := by norm_num

/-- The contribution of the primes `2, 3, 5` to `∑ (-log (1 - 1/p) - 1/p)`. -/
private noncomputable def smallPrimesDefect : ℝ :=
  ∑ p ∈ ({2, 3, 5} : Finset ℕ), (-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹)

/-- Lower bound for `log (σ(n) / n)` at `n = (N#)^9`. -/
private lemma sum_inv_add_defect_le_log_sigma {N : ℕ} (hN : 5 ≤ N) :
    (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) + smallPrimesDefect - 1 / 128 ≤
      log (((ArithmeticFunction.sigma 1 (primorial N ^ 9) : ℕ) : ℝ) /
        ((primorial N ^ 9 : ℕ) : ℝ)) := by
  have hp1 : ∀ p ∈ Nat.primesLE N, (1 : ℝ) < p := fun p hp => by
    exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hfac : ∀ p ∈ Nat.primesLE N, (1 - ((p : ℝ) ^ (9 + 1))⁻¹) / (1 - (p : ℝ)⁻¹) ≠ 0 := by
    intro p hp
    have h1 := hp1 p hp
    have ha : ((p : ℝ) ^ (9 + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by norm_num))
    have hb : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    exact div_ne_zero (by linarith) (by linarith)
  have hpr : ∀ p ∈ Nat.primesLE N, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rw [sigma_primorial_pow_div, Finset.prod_congr rfl
    (fun p hp => sigma_prime_pow_div_eq (hpr p hp) 9), Real.log_prod hfac]
  have hsub : ({2, 3, 5} : Finset ℕ) ⊆ Nat.primesLE N := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rcases hp with rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_three, Nat.prime_five]
  have hdef : smallPrimesDefect ≤ ∑ p ∈ Nat.primesLE N, (-log (1 - (p : ℝ)⁻¹) - (p : ℝ)⁻¹) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => neg_log_one_sub_inv_sub_inv_nonneg (hp1 p hp))
  have hterm : ∀ p ∈ Nat.primesLE N,
      -log (1 - (p : ℝ)⁻¹) - 2 * ((p : ℝ) ^ 10)⁻¹ ≤
        log ((1 - ((p : ℝ) ^ (9 + 1))⁻¹) / (1 - (p : ℝ)⁻¹)) := by
    intro p hp
    have h1 := hp1 p hp
    have ha : ((p : ℝ) ^ (9 + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by norm_num))
    have hb : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    rw [Real.log_div (by linarith) (by linarith)]
    have hsmall : ((p : ℝ) ^ (9 + 1))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      calc (2 : ℝ) ≤ p := h2
        _ ≤ (p : ℝ) ^ (9 + 1) := le_self_pow₀ h1.le (by norm_num)
    have := neg_two_mul_le_log_one_sub (by positivity) hsmall
    norm_num at this ⊢
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hδ := sum_primesLE_inv_pow_ten_le N
  rw [Finset.sum_sub_distrib] at hsum hdef
  linarith

/-- Upper bound for the Mertens limit, from Gronwall's theorem at `n = (N#)^9`. -/
private lemma mertens_limit_le {L : ℝ}
    (hL : Tendsto (fun n : ℕ =>
      (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (1 : ℝ) / p) - log (log n))
      atTop (𝓝 L)) :
    L ≤ eulerMascheroniConstant + log (1 + 1 / 120) + 1 / 128 - smallPrimesDefect := by
  set K := exp eulerMascheroniConstant * (1 + 1 / 120) with hK
  have hγ := exp_pos eulerMascheroniConstant
  have hKgt : exp eulerMascheroniConstant < K := by
    rw [hK]
    nlinarith
  have hev := (tendsto_primorial_pow (a := 9) (by norm_num)).eventually
    (eventually_sigma_div_lt hKgt)
  set C := log (9 * log 4) with hC
  have hlog4 : 0 < log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun N : ℕ => eulerMascheroniConstant + log (1 + 1 / 120) + 1 / 128 -
      smallPrimesDefect + (log (log N + C) - log (log N))) atTop
      (𝓝 (eulerMascheroniConstant + log (1 + 1 / 120) + 1 / 128 - smallPrimesDefect + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h1 : Tendsto (fun N : ℕ => log (1 + C / log (N : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => 1 + C / log (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (hlogN.const_div_atTop C)
      rw [add_zero] at h2
      have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
      rw [Real.log_one] at h3
      exact h3
    refine h1.congr' ?_
    filter_upwards [hlogN.eventually_gt_atTop 0] with N hN
    have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 by norm_num)
    have hCpos : 0 < C := Real.log_pos (by norm_num at h4; linarith)
    rw [← Real.log_div (by linarith) hN.ne']
    congr 1
    field_simp
  rw [add_zero] at hR
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [hev, eventually_ge_atTop 5] with N hσ hN
  set n : ℕ := primorial N ^ 9 with hn
  have hprim2 : 2 ≤ primorial N := by
    have := primorial_mono (show 2 ≤ N by omega)
    rwa [primorial_two] at this
  have hn512 : (512 : ℝ) ≤ n := by
    have : 2 ^ 9 ≤ n := Nat.pow_le_pow_left hprim2 9
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 1 < log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hloglog : 0 < log (log (n : ℝ)) := Real.log_pos hlogn
  have hlogn_le : log (n : ℝ) ≤ (N : ℝ) * (9 * log 4) := by
    have hle : n ≤ (4 ^ N) ^ 9 := Nat.pow_le_pow_left (primorial_le_four_pow N) 9
    have hle' : (n : ℝ) ≤ ((4 : ℝ) ^ N) ^ 9 := by exact_mod_cast hle
    calc log (n : ℝ) ≤ log (((4 : ℝ) ^ N) ^ 9) := Real.log_le_log hn0 hle'
      _ = (N : ℝ) * (9 * log 4) := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by
    have : (5 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hloglog_le : log (log (n : ℝ)) ≤ log N + C := by
    calc log (log (n : ℝ)) ≤ log ((N : ℝ) * (9 * log 4)) :=
          Real.log_le_log (by linarith) hlogn_le
      _ = log N + C := Real.log_mul hN0.ne' (by positivity)
  have hσpos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℕ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 n (by positivity)
  have hσn : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n < K * log (log n) := by
    have hσ' : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * log (log n)) < K := hσ
    rw [div_lt_iff₀ (by positivity)] at hσ'
    rw [div_lt_iff₀ hn0]
    linarith
  have hlog_lt : log (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n) <
      log K + log (log (log n)) := by
    rw [← Real.log_mul (by positivity) hloglog.ne']
    exact Real.log_lt_log (by positivity) hσn
  have hlogK : log K = eulerMascheroniConstant + log (1 + 1 / 120) := by
    rw [hK, Real.log_mul hγ.ne' (by norm_num), Real.log_exp]
  have hlll : log (log (log (n : ℝ))) ≤ log (log N + C) := Real.log_le_log hloglog hloglog_le
  have hlow := sum_inv_add_defect_le_log_sigma hN
  have hS : (∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 : ℝ) / p) =
      ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ := by
    simp only [one_div]
    rfl
  rw [hS]
  linarith

/-- The Euler product for `ζ(2)` bounds every finite product of `p^2 / (p^2 - 1)` over the first
primes. -/
private lemma prod_sq_div_sq_sub_one_le (k : ℕ) :
    ∏ ℓ ∈ Finset.Icc 1 (k + 1),
      (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) ≤
        π ^ 2 / 6 := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => ((n : ℝ) ^ 2)⁻¹
      map_one' := by simp
      map_mul' := fun m n => by push_cast; rw [mul_pow, mul_inv] }
  have hf : ∀ n : ℕ, f n = ((n : ℝ) ^ 2)⁻¹ := fun n => rfl
  let s := (Finset.Icc 1 (k + 1)).image (fun ℓ => Nat.nth Nat.Prime (ℓ - 1))
  have hinj : Set.InjOn (fun ℓ => Nat.nth Nat.Prime (ℓ - 1)) (Finset.Icc 1 (k + 1) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_Icc.mp ha).1
    have hb' := (Finset.mem_Icc.mp hb).1
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hab
    omega
  have hprime : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime _
  have hfactor : ∀ p ∈ s, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) = (1 - f p)⁻¹ := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
      nlinarith
    have hx : (p : ℝ) ^ 2 ≠ 0 := by positivity
    rw [hf, show 1 - ((p : ℝ) ^ 2)⁻¹ = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 by
      rw [sub_div, div_self hx, inv_eq_one_div], inv_div]
  have hEuler := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) (fun {p} hp => by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      rw [hf, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)) s).2
  rw [Finset.filter_true_of_mem hprime] at hEuler
  have hsum : Summable (fun n : ℕ => f n) := by
    simp [hf]
  have hzeta : ∑' n : ℕ, f n = π ^ 2 / 6 := by
    simpa [hf, one_div] using hasSum_zeta_two.tsum_eq
  calc ∏ ℓ ∈ Finset.Icc 1 (k + 1),
        (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1)
      = ∏ p ∈ s, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := (Finset.prod_image
        (f := fun p : ℕ => (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) hinj).symm
    _ = ∏ p ∈ s, (1 - f p)⁻¹ := Finset.prod_congr rfl hfactor
    _ = ∑' m : Nat.factoredNumbers s, f m := hEuler.tsum_eq.symm
    _ ≤ ∑' n : ℕ, f n :=
        hsum.tsum_subtype_le (fun n => f n) _ (fun n => by rw [hf]; positivity)
    _ = π ^ 2 / 6 := hzeta

/-- The defect of the primes `2, 3, 5` in closed form. -/
private lemma smallPrimesDefect_eq : smallPrimesDefect = -log (4 / 15) - 31 / 30 := by
  have h4 : (4 / 15 : ℝ) = 1 / 2 * (2 / 3) * (4 / 5) := by norm_num
  rw [h4, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  simp only [smallPrimesDefect, Finset.sum_insert (show (2 : ℕ) ∉ ({3, 5} : Finset ℕ) by decide),
    Finset.sum_insert (show (3 : ℕ) ∉ ({5} : Finset ℕ) by decide), Finset.sum_singleton]
  norm_num
  ring

/-- The numerical inequality behind the case of the prime `5`. -/
private lemma key_numeric :
    (121 / 120 : ℝ) * (4 / 15) * exp (1 / 128 + 5 / 6) * (π ^ 2 / 6 * (24 / 25)) < 1 := by
  have he : exp (1 / 128 + 5 / 6) * exp (61 / 384) = exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 61 / 384 by norm_num)
  have h1 := Real.exp_one_lt_d9
  have hE0 := Real.exp_pos (1 / 128 + 5 / 6)
  have hE : exp (1 / 128 + 5 / 6) < 2.3205 := by nlinarith
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hpi2 : π ^ 2 < 9.8697 := by nlinarith
  have hpos : (0 : ℝ) ≤ π ^ 2 := sq_nonneg π
  nlinarith [mul_le_mul_of_nonneg_left hE.le hpos]

/-- `log (y + log y) / y → 0`. -/
private lemma tendsto_log_add_log_div_self :
    Tendsto (fun y : ℝ => log (y + log y) / y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => log y ^ 1 / (1 * y + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun y : ℝ => log 2 / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun y : ℝ => log 2 / y + log y ^ 1 / (1 * y + 0)) atTop (𝓝 (0 + 0)) :=
    h2.add h1
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hly : 0 ≤ log y := Real.log_nonneg hy
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hly : 0 ≤ log y := Real.log_nonneg hy
    have hle : log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hlog : log (y + log y) ≤ log 2 + log y := by
      rw [← Real.log_mul (by norm_num) hy0.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    simp only [pow_one, one_mul, add_zero]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog hy0.le

/-- The asymptotic comparison of both sides, for a constant `M < e^γ`. -/
private lemma eventually_bound_lt {M : ℝ} (hM : M < exp eulerMascheroniConstant) {q : ℝ}
    (hq1 : 1 ≤ q) (hq5 : q ≤ 5) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ log (x * (log x + log (log x))) ∧
      M * (log (x * (log x + log (log x))) * exp (5 / log (x * (log x + log (log x) - 1)))) <
        exp eulerMascheroniConstant *
          log (x * (log x + log (log x) - 1) * log (251 / 100) - log q) := by
  have hlog := Real.tendsto_log_atTop
  have hT1 : Tendsto (fun x : ℝ => 1 + log (log x + log (log x)) / log x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_log_add_log_div_self.comp hlog)
  have hLm : Tendsto (fun x : ℝ => log (x * (log x + log (log x) - 1))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [hlog.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hll : 0 ≤ log (log x) := Real.log_nonneg (by linarith)
    exact Real.log_le_log hx0 (by nlinarith)
  have hT2 : Tendsto (fun x : ℝ => exp (5 / log (x * (log x + log (log x) - 1)))) atTop
      (𝓝 (exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (hLm.const_div_atTop 5)
  have hT := (hT1.mul hT2).const_mul M
  rw [add_zero, Real.exp_zero, mul_one, mul_one] at hT
  filter_upwards [hT.eventually (gt_mem_nhds hM), hlog.eventually_ge_atTop 7,
    eventually_gt_atTop (0 : ℝ)] with x hxM hx7 hx0
  have hll : 0 ≤ log (log x) := Real.log_nonneg (by linarith)
  have hlx : 0 < log x := by linarith
  have hS : 0 < log x + log (log x) := by linarith
  have hlogL : log (x * (log x + log (log x))) = log x + log (log x + log (log x)) :=
    Real.log_mul hx0.ne' hS.ne'
  have hlogS : 0 ≤ log (log x + log (log x)) := Real.log_nonneg (by linarith)
  refine ⟨by rw [hlogL]; linarith, ?_⟩
  have hfac : log (x * (log x + log (log x))) =
      (1 + log (log x + log (log x)) / log x) * log x := by
    rw [hlogL]
    field_simp
  have hlt : M * (log (x * (log x + log (log x))) *
      exp (5 / log (x * (log x + log (log x) - 1)))) <
        exp eulerMascheroniConstant * log x := by
    rw [hfac]
    have := mul_lt_mul_of_pos_right hxM hlx
    linarith [this]
  refine hlt.trans_le (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h251 : (1 / 2 : ℝ) ≤ log (251 / 100) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 251 / 100 by norm_num)
    norm_num at this ⊢
    linarith
  have hlq : log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hx5 : (5 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (log x)
    rw [Real.exp_log hx0] at h
    linarith
  apply Real.log_le_log hx0
  have hA : 6 * x ≤ x * (log x + log (log x) - 1) := by nlinarith
  have hB : 0 ≤ x * (log x + log (log x) - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h251 hB]

/-- **Eventual bound for $C(k)B(k)$ by an explicit logarithm.** Let $p_\ell$ denote the $\ell$-th
prime ($p_1 = 2$), $\log$ the natural logarithm, $\gamma$ the Euler–Mascheroni constant and $c_1$
the Meissel–Mertens constant. For $j \in \{1, 2, 3\}$ and $k \in \mathbb{N}$ put
$L(k) = (k+1)(\log(k+1) + \log\log(k+1))$, $L^-(k) = (k+1)(\log(k+1) + \log\log(k+1) - 1)$ and
$$C(k) = \log L(k) \cdot \exp\Bigl(c_1 - \frac{1}{p_j} + \frac{5}{\log L^-(k)}\Bigr),
\qquad B(k) = \prod_{\substack{1 \le \ell \le k+1 \\ \ell \ne j}} \frac{p_\ell^2}{p_\ell^2 - 1}.$$
Then there is $K \in \mathbb{N}$ such that for every $k \ge K$,
$$C(k)\,B(k) < e^{\gamma} \log\bigl(L^-(k) \log 2.51 - \log p_j\bigr).$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Proposition 1
(`integers-2026-A86-prop-1`). -/
public theorem exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul (j : ℕ) (hj : 1 ≤ j)
    (hj3 : j ≤ 3) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
          exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
            5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
          ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
            (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
        exp eulerMascheroniConstant *
          log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) -
            log (Nat.nth Nat.Prime (j - 1))) := by
  obtain ⟨L, hL⟩ := exists_tendsto_sum_inv_prime_sub_log_log
  have hLn : Tendsto (fun n : ℕ =>
      (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (1 : ℝ) / p) - log (log n))
      atTop (𝓝 L) :=
    (hL.comp tendsto_natCast_atTop_atTop).congr fun n => by
      simp only [Function.comp_apply, Nat.floor_natCast]
  have hc : meisselMertensConstant = L := hLn.limUnder_eq
  have hcle := mertens_limit_le hLn
  rw [smallPrimesDefect_eq] at hcle
  have hp235 : Nat.nth Nat.Prime (j - 1) = 2 ∨ Nat.nth Nat.Prime (j - 1) = 3 ∨
      Nat.nth Nat.Prime (j - 1) = 5 := by
    interval_cases j
    · exact Or.inl Nat.nth_prime_zero_eq_two
    · exact Or.inr (Or.inl Nat.nth_prime_one_eq_three)
    · exact Or.inr (Or.inr Nat.nth_prime_two_eq_five)
  set p := Nat.nth Nat.Prime (j - 1) with hp
  have hp2 : (2 : ℝ) ≤ p := by rcases hp235 with h | h | h <;> rw [h] <;> norm_num
  have hp5 : (p : ℝ) ≤ 5 := by rcases hp235 with h | h | h <;> rw [h] <;> norm_num
  have hpsq : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  set Bmax := π ^ 2 / 6 * (((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2) with hBmax
  have hBmax_le : Bmax ≤ π ^ 2 / 6 * (24 / 25) := by
    have h : ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 ≤ 24 / 25 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hBmax0 : 0 ≤ Bmax := by positivity
  set M := exp (meisselMertensConstant - 1 / (p : ℝ)) * Bmax with hMdef
  have hM : M < exp eulerMascheroniConstant := by
    have hexp : exp (meisselMertensConstant - 1 / (p : ℝ)) ≤
        exp eulerMascheroniConstant * ((121 / 120 : ℝ) * (4 / 15) * exp (1 / 128 + 5 / 6)) := by
      have h1p : (1 / 5 : ℝ) ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le (by linarith) hp5
      have hle : meisselMertensConstant - 1 / (p : ℝ) ≤ eulerMascheroniConstant +
          (log (121 / 120) + log (4 / 15) + (1 / 128 + 5 / 6)) := by
        rw [hc]
        rw [show (1 : ℝ) + 1 / 120 = 121 / 120 by norm_num] at hcle
        linarith
      calc exp (meisselMertensConstant - 1 / (p : ℝ))
          ≤ exp (eulerMascheroniConstant +
              (log (121 / 120) + log (4 / 15) + (1 / 128 + 5 / 6))) := Real.exp_le_exp.mpr hle
        _ = exp eulerMascheroniConstant * ((121 / 120 : ℝ) * (4 / 15) * exp (1 / 128 + 5 / 6)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
            Real.exp_log (by norm_num)]
    have hkey := key_numeric
    have hγ := Real.exp_pos eulerMascheroniConstant
    calc M ≤ exp eulerMascheroniConstant * ((121 / 120 : ℝ) * (4 / 15) * exp (1 / 128 + 5 / 6)) *
          (π ^ 2 / 6 * (24 / 25)) :=
          mul_le_mul hexp hBmax_le hBmax0 (by positivity)
      _ < exp eulerMascheroniConstant * 1 := by
          rw [mul_assoc]
          exact mul_lt_mul_of_pos_left hkey hγ
      _ = exp eulerMascheroniConstant := mul_one _
  have hev := eventually_bound_lt hM (q := (p : ℝ)) (by linarith) hp5
  have hk1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hk1.eventually hev)
  refine ⟨max K₀ 2, fun k hk => ?_⟩
  obtain ⟨hlogL, hlt⟩ := hK₀ k (le_of_max_le_left hk)
  have hk2 : 2 ≤ k := le_of_max_le_right hk
  have hjmem : j ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨hj, by omega⟩
  have hfull := prod_sq_div_sq_sub_one_le k
  rw [← Finset.prod_erase_mul _ _ hjmem] at hfull
  have hFj : (0 : ℝ) < (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := by positivity
  have hB : ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
      (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) ≤ Bmax := by
    have heq : π ^ 2 / 6 * (((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2) =
        π ^ 2 / 6 / ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
      rw [div_div_eq_mul_div, mul_div_assoc]
    rw [hBmax, heq]
    exact (le_div_iff₀ hFj).mpr hfull
  have hexp : exp (meisselMertensConstant - 1 / (p : ℝ) +
      5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) =
      exp (meisselMertensConstant - 1 / (p : ℝ)) *
        exp (5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) :=
    Real.exp_add _ _
  rw [hexp]
  have hnn : 0 ≤ log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
      (exp (meisselMertensConstant - 1 / (p : ℝ)) *
        exp (5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1)))) :=
    mul_nonneg hlogL (by positivity)
  calc _ ≤ log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        (exp (meisselMertensConstant - 1 / (p : ℝ)) *
          exp (5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1)))) * Bmax :=
        mul_le_mul_of_nonneg_left hB hnn
    _ = M * (log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
          exp (5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1)))) := by
        rw [hMdef]
        ring
    _ < _ := hlt

end

end MetaMathlibExt
