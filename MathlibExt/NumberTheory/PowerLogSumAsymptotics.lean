/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.Series.StolzCesaro
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymptotics of power-logarithm sums

For natural exponents `m`, `n`, and `k`, the partial sums of
$x^m(\log x)^n/(\log\log x)^k$ are asymptotic to
$x^{m+1}(\log x)^n/((m+1)(\log\log x)^k)$. The mean value theorem relates differences
of the comparison function to the summand; Stolz–Cesàro then gives the asymptotic.
Setting `k = 0` gives the sum with no iterated logarithm.

## References

- Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024), Article 24.4.1,
  pp. 1–16, Lemma 9 (p. 6). https://cs.uwaterloo.ca/journals/JIS/VOL27/Li/li15.pdf
- Rusen Li, *Sums over Primes*, INTEGERS 21 (2021), Article A94 (cited in Lemma 9).
  https://doi.org/10.5281/zenodo.10834893
-/

namespace MathlibExt.NumberTheory.PowerLogSumAsymptotics

open Asymptotics Filter Finset Real
open scoped Topology

private noncomputable def weight (m n k : ℕ) (x : ℝ) : ℝ :=
  x ^ m * log x ^ n / log (log x) ^ k

private noncomputable def comparison (m n k : ℕ) (x : ℝ) : ℝ :=
  x ^ (m + 1) * log x ^ n / ((m + 1) * log (log x) ^ k)

private noncomputable def correction (m n k : ℕ) (x : ℝ) : ℝ :=
  1 + (n : ℝ) / ((m + 1) * log x) - (k : ℝ) / ((m + 1) * log x * log (log x))

private theorem hasDerivAt_pow_mul (f : ℝ → ℝ) {x d : ℝ} (h : HasDerivAt f d x)
    (hx : f x ≠ 0) (r : ℕ) :
    HasDerivAt (fun t => f t ^ r) (f x ^ r * ((r : ℝ) * d / f x)) x := by
  cases r with
  | zero => simpa using h.fun_pow 0
  | succ r =>
    convert h.fun_pow (r + 1) using 1
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

private theorem comparison_hasDerivAt (m n k : ℕ) {x : ℝ} (hx : 1 < log x) (hx0 : 0 < x) :
    HasDerivAt (comparison m n k) (weight m n k x * correction m n k x) x := by
  have hlog : 0 < log x := zero_lt_one.trans hx
  have hll := log_pos hx
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hlogd := hasDerivAt_log hx0.ne'
  have hloglog := hlogd.log hlog.ne'
  have htop := (hasDerivAt_pow_mul id (hasDerivAt_id x) hx0.ne' (m + 1)).mul
    (hasDerivAt_pow_mul log hlogd hlog.ne' n)
  have hbot := (hasDerivAt_pow_mul (fun x => log (log x)) hloglog hll.ne' k).const_mul
    ((m : ℝ) + 1)
  convert htop.div hbot (mul_ne_zero hm.ne' (pow_ne_zero _ hll.ne')) using 1
  · rfl
  · simp only [weight, correction, Pi.mul_apply, id_eq, Nat.cast_add, Nat.cast_one,
      pow_succ x m, inv_eq_one_div]
    field_simp [hx0.ne', hlog.ne', hll.ne', hm.ne']

private theorem tendsto_log_ratio {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop)
    (h : Tendsto (fun i => f i / g i) l (𝓝 1)) :
    Tendsto (fun i => log (f i) / log (g i)) l (𝓝 1) := by
  have hd : Tendsto (fun i => log (f i / g i)) l (𝓝 0) := by
    have h' : Tendsto (fun i => log (f i / g i)) l (𝓝 (log 1)) :=
      (continuousAt_log one_ne_zero).tendsto.comp h
    rwa [log_one] at h'
  have hi := tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hg)
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hd.mul hi)
  simp only [zero_mul, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0, hg.eventually_gt_atTop 1] with i hfi hgi
  dsimp only [Function.comp_apply]
  rw [log_div hfi.ne' (zero_lt_one.trans hgi).ne', ← div_eq_mul_inv, sub_div,
    div_self (log_pos hgi).ne']
  ring

private theorem tendsto_comparison (m n k : ℕ) : Tendsto (comparison m n k) atTop atTop := by
  have hlo : ∀ᶠ x : ℝ in atTop, 1 < log x := tendsto_log_atTop.eventually_gt_atTop 1
  have hlo' : ∀ᶠ x : ℝ in atTop, 0 < log (log x) := hlo.mono fun _ hx => log_pos hx
  have hratio : Tendsto (fun x : ℝ => log x ^ k / x) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
  have hratio' : Tendsto (fun x : ℝ => log x ^ k / x) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hratio, ?_⟩
    filter_upwards [hlo, eventually_gt_atTop (0 : ℝ)] with x hx hx'
    exact div_pos (pow_pos (zero_lt_one.trans hx) _) hx'
  have ht : Tendsto (fun x : ℝ => x / log x ^ k / (m + 1)) atTop atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.comp hratio'
    exact (hinv.congr fun x => inv_div _ _).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hlo, hlo', eventually_ge_atTop (1 : ℝ)] with x hx hll hx1
  have hlog : 0 < log x := zero_lt_one.trans hx
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hd : log (log x) ^ k ≤ log x ^ k := pow_le_pow_left₀ hll.le (log_le_self hlog.le) _
  have hn : x ≤ x ^ (m + 1) * log x ^ n := by
    rw [pow_succ' x m, mul_assoc]
    exact le_mul_of_one_le_right (zero_le_one.trans hx1)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) (one_le_pow₀ hx.le))
  rw [comparison, div_div, mul_comm (log x ^ k)]
  exact div_le_div₀ (by positivity) hn (mul_pos hm (pow_pos hll _))
    (mul_le_mul_of_nonneg_left hd hm.le)

private theorem power_log_sum (m n k : ℕ) :
    (fun x : ℕ => ∑ l ∈ Icc 1 x, weight m n k l) ~[atTop]
      fun x : ℕ => comparison m n k x := by
  let W := weight m n k
  let A := comparison m n k
  let E := correction m n k
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto E atTop (𝓝 1) := by
    have hlog := tendsto_log_atTop
    have hll := tendsto_log_atTop.comp hlog
    have hm : (0 : ℝ) < m + 1 := by positivity
    have h1 := hlog.const_mul_atTop hm
    have h2 := h1.atTop_mul_atTop₀ hll
    have h1' := tendsto_const_nhds (x := (n : ℝ)) |>.mul (tendsto_inv_atTop_zero.comp h1)
    have h2' := tendsto_const_nhds (x := (k : ℝ)) |>.mul (tendsto_inv_atTop_zero.comp h2)
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.add h1').sub h2'
    simp only [mul_zero, add_zero, sub_zero] at h
    exact h.congr fun x => by simp only [E, correction, Function.comp_apply, div_eq_mul_inv]
  have htail : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 1 < log x ∧ 0 < E x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_gt_atTop 1,
      he.eventually (lt_mem_nhds zero_lt_one)] with x hx hlog hE
    exact ⟨hx, hlog, hE⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp htail
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hderiv (x : ℝ) (hx : (N : ℝ) ≤ x) : HasDerivAt A (W x * E x) x :=
    comparison_hasDerivAt m n k (hR _ (hN.trans hx)).2.1 (hR _ (hN.trans hx)).1
  let a : ℕ → ℝ := fun i => ((N + i : ℕ) : ℝ)
  have ha : Tendsto a atTop atTop :=
    hcast.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N)
  have haN (i : ℕ) : (N : ℝ) ≤ a i := by dsimp [a]; exact_mod_cast Nat.le_add_right N i
  have ha' (i : ℕ) : a (i + 1) = a i + 1 := by simp [a, add_assoc]
  have hM (i : ℕ) : ∃ t : ℝ, t ∈ Set.Ioo (a i) (a (i + 1)) ∧
      W t * E t = A (a (i + 1)) - A (a i) := by
    obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope A (fun x => W x * E x)
      (a := a i) (b := a (i + 1)) (by rw [ha']; linarith)
      (fun x hx => (hderiv x ((haN i).trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x ((haN i).trans hx.1.le))
    refine ⟨t, ht, ?_⟩
    simpa only [ha', add_sub_cancel_left, div_one] using hd
  choose t ht hd using hM
  have htt : Tendsto t atTop atTop := tendsto_atTop_mono (fun i => (ht i).1.le) ha
  have hat : Tendsto (fun i => a (i + 1)) atTop atTop := ha.comp (tendsto_add_atTop_nat 1)
  have htr : Tendsto (fun i => t i / a (i + 1)) atTop (𝓝 1) := by
    have hinv := tendsto_inv_atTop_zero.comp hat
    have hlow : Tendsto (fun i => 1 - (a (i + 1))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hat.eventually_gt_atTop 0] with i hi
      calc
        1 - (a (i + 1))⁻¹ = (a (i + 1) - 1) / a (i + 1) := by
          rw [sub_div, div_self hi.ne', one_div]
        _ ≤ t i / a (i + 1) := by
          apply div_le_div_of_nonneg_right _ hi.le
          rw [ha']
          linarith [(ht i).1]
    · filter_upwards [hat.eventually_gt_atTop 0] with i hi
      exact (div_le_one hi).mpr (ht i).2.le
  have hl := tendsto_log_ratio htt hat htr
  have hll := tendsto_log_ratio (tendsto_log_atTop.comp htt) (tendsto_log_atTop.comp hat) hl
  have hw : Tendsto (fun i => W (t i) / W (a (i + 1))) atTop (𝓝 1) := by
    have h := ((htr.pow m).mul (hl.pow n)).div (hll.pow k) (by simp)
    simp only [one_pow, mul_one, div_one] at h
    refine h.congr fun i => ?_
    simp only [W, weight, Pi.div_apply, Function.comp_apply, div_pow]
    ring
  have hwpos (x : ℝ) (hx : (N : ℝ) ≤ x) : 0 < W x := by
    obtain ⟨hp, hl, _⟩ := hR _ (hN.trans hx)
    exact div_pos (mul_pos (pow_pos hp _) (pow_pos (zero_lt_one.trans hl) _))
      (pow_pos (log_pos hl) _)
  have hdpos (i : ℕ) : 0 < A (a (i + 1)) - A (a i) := by
    rw [← hd]
    have hi := (haN i).trans (ht i).1.le
    exact mul_pos (hwpos _ hi) (hR _ (hN.trans hi)).2.2
  have hA : Tendsto (fun i => A (a i)) atTop atTop := (tendsto_comparison m n k).comp ha
  have hslope : Tendsto (fun i => W (a (i + 1)) / (A (a (i + 1)) - A (a i))) atTop (𝓝 1) := by
    have h := (hw.mul (he.comp htt)).inv₀ (by norm_num)
    simp only [mul_one, inv_one] at h
    refine h.congr fun i => ?_
    dsimp only [Function.comp_apply]
    rw [← hd]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  let S : ℕ → ℝ := fun x => ∑ l ∈ Icc 1 x, W l
  have hsum : Tendsto (fun i => S (N + i) / A (a i)) atTop (𝓝 1) := by
    apply MetaMathlibExt.stolz_cesaro (strictMono_nat_of_lt_succ fun i => sub_pos.mp (hdpos i)) hA
    refine hslope.congr fun i => ?_
    dsimp only [S, a]
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega : 1 ≤ (N + i) + 1), add_sub_cancel_left]
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun x : ℕ => S x / A (x : ℝ)) atTop (𝓝 1)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact hsum.congr fun i => by simp only [a, Nat.add_comm N i]

/-- **Asymptotics of power-logarithm sums.** For all $m, n, k \in \mathbb{N}$, as the natural
number $x$ tends to infinity,
$$\sum_{\ell=1}^{x} \ell^m (\log \ell)^n \sim \frac{x^{m+1} (\log x)^n}{m+1}$$
and
$$\sum_{\ell=1}^{x} \frac{\ell^m (\log \ell)^n}{(\log \log \ell)^k} \sim
\frac{x^{m+1} (\log x)^n}{(m+1)(\log \log x)^k}.$$

In the second sum the term $\ell = 1$, where $\log \log 1 = \log 0$ is undefined, is evaluated with
the conventions $\log 0 = 0$ and $t/0 = 0$; a single term does not affect the asymptotic.

Source: Rusen Li, *Sums over Primes II*, Journal of Integer Sequences 27 (2024),
Article 24.4.1, Lemma 9 (`jis-2024-24.4.1-lem-9`). -/
public theorem sum_pow_mul_log_pow_isEquivalent (m n k : ℕ) :
    ((fun x : ℕ => ∑ l ∈ Icc 1 x, (l : ℝ) ^ m * Real.log l ^ n) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (m + 1) * Real.log x ^ n / (m + 1)) ∧
    ((fun x : ℕ => ∑ l ∈ Icc 1 x,
        (l : ℝ) ^ m * Real.log l ^ n / Real.log (Real.log l) ^ k) ~[atTop]
      fun x : ℕ => (x : ℝ) ^ (m + 1) * Real.log x ^ n /
        ((m + 1) * Real.log (Real.log x) ^ k)) := by
  exact ⟨by simpa only [weight, comparison, pow_zero, div_one, mul_one] using power_log_sum m n 0,
    power_log_sum m n k⟩

end MathlibExt.NumberTheory.PowerLogSumAsymptotics
