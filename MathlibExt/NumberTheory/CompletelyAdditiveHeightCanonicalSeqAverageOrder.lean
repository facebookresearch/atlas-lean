/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.LSeries.WeakPNT
import MathlibExt.NumberTheory.BalLogarithmicIntegralSum
import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile

/-!
# Average order of the canonical sequential realization

This module proves two-sided average-order bounds for the canonical sequential
realization of a profile whose cumulative sums are asymptotic to a positive power.
The proof uses the prime harmonic sum, its scaling limit, and prime-power decomposition.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 2.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Asymptotics Finset
open scoped Topology

section

open Real

private noncomputable abbrev primes (x : ℝ) := (Iic ⌊x⌋₊).filter Nat.Prime
private noncomputable abbrev harmonic (H : ℕ → ℕ) (x : ℝ) :=
  ∑ p ∈ primes x, (H p : ℝ) / p
private noncomputable abbrev primeTotal (H : ℕ → ℕ) (x : ℝ) :=
  ∑ p ∈ primes x, (H p : ℝ)
private noncomputable abbrev weighted (H : ℕ → ℕ) (x : ℝ) :=
  ∑ p ∈ primes x, (H p : ℝ) * (log x / log p)
private noncomputable abbrev total (H : ℕ → ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (H n : ℝ)
private lemma primeTotal_bounds (H : ℕ → ℕ) {x : ℝ} (hx : 2 ≤ x) :
    x / 2 * (harmonic H x - harmonic H (x / 2)) ≤ primeTotal H x ∧
      primeTotal H x ≤ weighted H x ∧ primeTotal H x ≤ total H x := by
  classical
  have hx₀ : 0 ≤ x := by linarith
  have hsub : primes (x / 2) ⊆ primes x := by
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr
      ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono (by linarith))), hprime⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [harmonic, harmonic, ← sum_sdiff hsub, add_sub_cancel_right, mul_sum]
    calc
      _ ≤ ∑ p ∈ primes x \ primes (x / 2), (H p : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpx, hpn⟩ := mem_sdiff.mp hp
        have hpprime := (mem_filter.mp hpx).2
        have hp₀ : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
        have hcut : x / 2 ≤ p := by
          by_contra h
          apply hpn
          exact mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor (le_of_not_ge h)), hpprime⟩
        rw [← mul_div_assoc, div_le_iff₀ hp₀, mul_comm (H p : ℝ)]
        exact mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg _)
      _ ≤ primeTotal H x := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
  · apply sum_le_sum
    intro p hp
    have hprime := (mem_filter.mp hp).2
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hpx : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (mem_Iic.mp (mem_filter.mp hp).1)).trans (Nat.floor_le hx₀)
    have hlp : 0 < log p := log_pos (by linarith)
    have hl : 1 ≤ log x / log p :=
      (le_div_iff₀ hlp).mpr (by simpa using log_le_log (by linarith) hpx)
    simpa using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (H p) : (0 : ℝ) ≤ _)
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, mem_Iic.mp (mem_filter.mp hp).1⟩
private lemma weighted_upper (H : ℕ → ℕ) {x : ℝ} (hx : 2 ≤ x) :
    weighted H x ≤ 2 * x * harmonic H x := by
  classical
  rw [weighted, harmonic, mul_sum]
  apply sum_le_sum
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have hpx : (p : ℝ) ≤ x :=
    (Nat.cast_le.mpr (mem_Iic.mp (mem_filter.mp hp).1)).trans (Nat.floor_le (by linarith))
  have hlp : 0 < log p := log_pos (by linarith)
  have hhalf : 1 / 2 ≤ log p := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h.trans (log_le_log (by norm_num) hp₂)
  have hlog : log x ≤ (2 * (x / p)) * log p := by
    have hratio : 1 ≤ x / p := (le_div_iff₀ hp₀).mpr (by simpa using hpx)
    have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hp₀)
    rw [log_div (by linarith : x ≠ 0) hp₀.ne'] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hhalf)]
  have hweight : log x / log p ≤ 2 * x / p := by
    apply (div_le_iff₀ hlp).mpr
    simpa only [mul_div_assoc] using hlog
  calc
    (H p : ℝ) * (log x / log p) ≤ H p * (2 * x / p) :=
      mul_le_mul_of_nonneg_left hweight (Nat.cast_nonneg _)
    _ = 2 * x * ((H p : ℝ) / p) := by ring
private lemma total_upper (H : ℕ → ℕ) (hH : IsCompletelyAdditiveNat H) {x : ℝ}
    (hx : 2 ≤ x) : total H x ≤ 2 * x * harmonic H x := by
  classical
  have hx₀ : 0 ≤ x := by linarith
  let n := ⌊x⌋₊
  rw [total, ← Nat.cast_sum, sum_height_eq_sum_prime_powers hH (Nat.le_floor hx), Nat.cast_sum]
  rw [harmonic, mul_sum]
  apply sum_le_sum
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hgeom : ∑ a ∈ Icc 1 n, ((p : ℝ)⁻¹) ^ a ≤ 1 / ((p : ℝ) - 1) := by
    rw [← Ico_add_one_right_eq_Icc]
    have h := geom_sum_Ico_le_of_lt_one (inv_nonneg.mpr hp₀.le)
      ((inv_lt_one₀ hp₀).mpr (by linarith)) (m := 1) (n := n + 1)
    rw [pow_one] at h
    convert h using 1
    field_simp
  calc
    ((∑ a ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n), H p * (n / p ^ a) : ℕ) : ℝ)
        ≤ ∑ a ∈ (Icc 1 n).filter (fun a => p ^ a ≤ n), (H p : ℝ) * (x * ((p : ℝ)⁻¹) ^ a) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro a ha
      rw [Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        ((n / p ^ a : ℕ) : ℝ) ≤ (n : ℝ) / (p ^ a : ℕ) := Nat.cast_div_le
        _ ≤ x / (p ^ a : ℕ) := div_le_div_of_nonneg_right (Nat.floor_le hx₀) (by positivity)
        _ = x * ((p : ℝ)⁻¹) ^ a := by rw [Nat.cast_pow, div_eq_mul_inv, inv_pow]
    _ ≤ ∑ a ∈ Icc 1 n, (H p : ℝ) * (x * ((p : ℝ)⁻¹) ^ a) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = (H p : ℝ) * x * ∑ a ∈ Icc 1 n, ((p : ℝ)⁻¹) ^ a := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ (H p : ℝ) * x * (1 / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (H p : ℝ) * x * (2 / p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ hp1 hp₀).mpr
      nlinarith
    _ = 2 * x * ((H p : ℝ) / p) := by ring

private lemma half_log (f : ℝ → ℝ) (hf : Tendsto f atTop atTop) :
    (fun x => log (f x / 2)) ~[atTop] (fun x => log (f x)) := by
  have hl := tendsto_norm_atTop_atTop.comp (tendsto_log_atTop.comp hf)
  refine (IsEquivalent.refl.add_const_of_norm_tendsto_atTop (c := -log 2) hl).congr_left ?_
  filter_upwards [hf.eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
private lemma half_count :
    (fun x : ℝ => (Nat.primeCounting ⌊x / 2⌋₊ : ℝ)) ~[atTop]
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / 2) := by
  have h := Nat.isEquivalent_primeCounting
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const zero_lt_two
  have hlog := half_log id tendsto_id
  have hmodel : (fun x : ℝ => (x / 2) / log (x / 2)) ~[atTop]
      (fun x : ℝ => (x / log x) / 2) := by
    exact (IsEquivalent.refl.div hlog).congr_right (.of_forall fun x => by dsimp; ring)
  exact (h.comp_tendsto hhalf).trans (hmodel.trans (h.symm.div IsEquivalent.refl))
private lemma harmonic_ratio (S : ℝ → ℝ) {c β : ℝ} (hc : 0 < c)
    (hS : S ~[atTop] (fun x : ℝ => c *
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) ^ β / log (Nat.primeCounting ⌊x⌋₊)))) :
    Tendsto (fun x => S (x / 2) / S x) atTop (𝓝 ((1 / 2 : ℝ) ^ β)) := by
  let m (x : ℝ) := (Nat.primeCounting ⌊x⌋₊ : ℝ)
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const zero_lt_two
  have hm : Tendsto m atTop atTop := Nat.isEquivalent_primeCounting.symm.tendsto_atTop
    (by simpa only [rpow_one] using tendsto_rpow_div_log_atTop (β := 1) zero_lt_one)
  have hmh : (fun x => m (x / 2)) ~[atTop] (fun x => m x / 2) := half_count
  have hlog : (fun x => log (m (x / 2))) ~[atTop] (fun x => log (m x)) :=
    (hmh.log (hm.atTop_div_const zero_lt_two)).trans (half_log m hm)
  have hr : Tendsto (fun x => m (x / 2) / m x) atTop (𝓝 (1 / 2 : ℝ)) := by
    apply (hmh.div IsEquivalent.refl).symm.tendsto_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually_ne_atTop 0] with x hx
    dsimp
    field_simp
  have hl : Tendsto (fun x => log (m x) / log (m (x / 2))) atTop (𝓝 (1 : ℝ)) :=
    (isEquivalent_iff_tendsto_one
      ((tendsto_log_atTop.comp (hm.comp hhalf)).eventually_ne_atTop 0)).mp hlog.symm
  have ht := (hr.rpow_const (p := β) (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))).mul hl
  simp only [mul_one] at ht
  apply ((hS.comp_tendsto hhalf).div hS).symm.tendsto_nhds
  apply ht.congr'
  filter_upwards [hm.eventually_gt_atTop 1,
    (hm.comp hhalf).eventually_gt_atTop 1] with x hx hx'
  dsimp only [Function.comp_apply, Pi.div_apply, m] at hx hx' ⊢
  rw [div_rpow (zero_lt_one.trans hx').le (zero_lt_one.trans hx).le]
  field_simp [hc.ne', (rpow_pos_of_pos (zero_lt_one.trans hx) β).ne',
    (log_pos hx).ne', (log_pos hx').ne']

private lemma weighted_total_growth (H : ℕ → ℕ) (hH : IsCompletelyAdditiveNat H)
    {r : ℝ} (hr : r < 1) (hpos : ∀ᶠ x : ℝ in atTop, 0 < harmonic H x)
    (hlim : Tendsto (fun x => harmonic H (x / 2) / harmonic H x) atTop (𝓝 r)) :
    weighted H =Θ[atTop] (fun x => x * harmonic H x) ∧
      total H =Θ[atTop] (fun x => x * harmonic H x) := by
  let q := (1 + r) / 2
  have hrq : r < q := by dsimp [q]; linarith
  have hq : 0 < 1 - q := by dsimp [q]; linarith
  have hratio := hlim.eventually (eventually_lt_nhds hrq)
  have htheta (f : ℝ → ℝ)
      (hf : ∀ x : ℝ, 2 ≤ x → primeTotal H x ≤ f x ∧ f x ≤ 2 * x * harmonic H x) :
      f =Θ[atTop] (fun x => x * harmonic H x) := by
    have hf₀ (x : ℝ) (hx : 2 ≤ x) : 0 ≤ f x :=
      (by positivity : 0 ≤ primeTotal H x).trans (hf x hx).1
    refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound (2 / (1 - q)) ?_⟩
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (hf₀ x hx),
        Real.norm_of_nonneg (by positivity : 0 ≤ x * harmonic H x)]
      simpa only [mul_assoc] using (hf x hx).2
    · filter_upwards [hratio, hpos, eventually_ge_atTop (2 : ℝ)] with x hratio hpos hx
      have hsmall : harmonic H (x / 2) ≤ q * harmonic H x :=
        ((div_lt_iff₀ hpos).mp hratio).le
      have htail := (primeTotal_bounds H hx).1.trans (hf x hx).1
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ x * harmonic H x),
        Real.norm_of_nonneg (hf₀ x hx)]
      calc
        x * harmonic H x = (2 / (1 - q)) * (x / 2 * ((1 - q) * harmonic H x)) := by
          field_simp
        _ ≤ (2 / (1 - q)) * (x / 2 * (harmonic H x - harmonic H (x / 2))) := by
          gcongr
          linarith
        _ ≤ (2 / (1 - q)) * f x := mul_le_mul_of_nonneg_left htail (by positivity)
  exact ⟨htheta (weighted H) (fun x hx => ⟨(primeTotal_bounds H hx).2.1, weighted_upper H hx⟩),
    htheta (total H) (fun x hx => ⟨(primeTotal_bounds H hx).2.2, total_upper H hH hx⟩)⟩

end

/-- **Average order of the canonical sequential realization.** Let $(\pi_k)_{k \ge 1}$ be a
sequence of nonnegative integers with partial sums $\Pi_k = \sum_{1 \le j \le k} \pi_j$, let
$H_{\mathrm{seq}}$ be its canonical sequential realization, and suppose that $C > 0$ and
$\alpha > 0$ are real numbers with $\Pi_k \sim C k^\alpha$ as $k \to \infty$. Then, as
$x \to \infty$ over the reals, each of the three functions
$x \sum_{p \le x} H_{\mathrm{seq}}(p)/p$, $\sum_{p \le x} H_{\mathrm{seq}}(p) \log x / \log p$
(both sums over primes $p \le x$) and $\sum_{1 \le n \le x} H_{\mathrm{seq}}(n)$ is
$\Theta\bigl(x^{1+1/\alpha} / (\log x)^{1+1/\alpha}\bigr)$, where $f = \Theta(g)$ means
$f = O(g)$ and $g = O(f)$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 2 (`integers-2026-A116-cor-2`),
statement read from the journal PDF (the corpus record carries the prose of Section 7.6 that
follows it). -/
public theorem canonicalSeq_averageOrder {π : ℕ → ℕ} {C α : ℝ} (hC : 0 < C)
    (hα : 0 < α)
    (hcum : Asymptotics.IsEquivalent atTop (fun k : ℕ => (profilePartialSum π k : ℝ))
      (fun k : ℕ => C * (k : ℝ) ^ α)) :
    (fun x : ℝ => x * ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
        (canonicalSeqHeight π p : ℝ) / p) =Θ[atTop]
        (fun x : ℝ => x ^ (1 + 1 / α) / Real.log x ^ (1 + 1 / α)) ∧
      (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
        (canonicalSeqHeight π p : ℝ) * (Real.log x / Real.log p)) =Θ[atTop]
        (fun x : ℝ => x ^ (1 + 1 / α) / Real.log x ^ (1 + 1 / α)) ∧
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (canonicalSeqHeight π n : ℝ)) =Θ[atTop]
        (fun x : ℝ => x ^ (1 + 1 / α) / Real.log x ^ (1 + 1 / α))
    := by
  let H := canonicalSeqHeight π
  obtain ⟨hS, hΘ⟩ := canonicalSeq_primeHarmonicSum hC hα hcum
  have hβ : 0 < 1 / α := one_div_pos.mpr hα
  have hc : 0 < α / C ^ (1 / α) := div_pos hα (Real.rpow_pos_of_pos hC _)
  have hfirst : (fun x : ℝ => x * harmonic H x) =Θ[atTop]
      (fun x : ℝ => x ^ (1 + 1 / α) / Real.log x ^ (1 + 1 / α)) := by
    refine ((isTheta_refl (fun x : ℝ => x) atTop).mul hΘ).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Real.rpow_add hx, Real.rpow_one, mul_div_assoc]
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < harmonic H x := by
    filter_upwards [hΘ.eq_zero_iff, eventually_gt_atTop (1 : ℝ)] with x he hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hl : 0 < Real.log x := Real.log_pos hx
    have hg : 0 < x ^ (1 / α) / Real.log x ^ (1 + 1 / α) := by positivity
    have hs : harmonic H x ≠ 0 := fun hs => hg.ne' (he.mp hs)
    exact lt_of_le_of_ne (by positivity : 0 ≤ harmonic H x) hs.symm
  have hlim := harmonic_ratio (harmonic H) hc hS
  have hH : IsCompletelyAdditiveNat H := isCompletelyAdditiveNat_additiveOfPrimeValues _
  obtain ⟨hw, ht⟩ := weighted_total_growth H hH
    (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hβ) hpos hlim
  exact ⟨hfirst, hw.trans hfirst, ht.trans hfirst⟩


end

end MetaMathlibExt
