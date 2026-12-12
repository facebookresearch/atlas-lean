/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded power sums of gaps between successive divisors

We construct integers whose divisors on a dyadic shell have a fine multiplicative mesh.
The choices between a power of two and its successor allow the mesh to be refined at each
level. Complementary divisors account for the upper half of the divisor list.

## References

* D. Berend and J. E. Harmse, [*Gaps between consecutive divisors of factorials*](https://aif.centre-mersenne.org/item/10.5802/aif.1348.pdf),
  Ann. Inst. Fourier **43** (1993), §1, pp. 569–570, equations (1)–(2), reporting M. D. Vose's
  theorem (*J. Number Theory* **19** (1984), 233–238).
* UnsolvedMath Contributors, record UM-30007162 (`EP-1099`), ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.DivisorRatioPowerSumErdosProblem1099Wanted

open Finset Filter

@[expose] public section

/-- The divisor of `n` that follows `d`: the least divisor of `n` exceeding `d`. -/
noncomputable def nextDivisor (n d : ℕ) : ℕ :=
  sInf {e | e ∣ n ∧ d < e}

/-- `h_α(n) = ∑ᵢ (dᵢ₊₁ / dᵢ - 1) ^ α` over consecutive divisors `dᵢ < dᵢ₊₁` of `n`. -/
noncomputable def divisorRatioPowerSum (α : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· < n), ((nextDivisor n d : ℝ) / d - 1) ^ α

/-- Erdős Problem 1099: for every `α > 1`, `liminf_{n → ∞} h_α(n) < ∞`, i.e. `h_α(n)` stays below
some constant `C_α` for infinitely many `n`. -/
def divisorRatioPowerSumLiminfFinite : Prop :=
  ∀ α : ℝ, 1 < α → ∃ C : ℝ, ∃ᶠ n in Filter.atTop, divisorRatioPowerSum α n ≤ C


private def factors : ℕ → ℕ
  | 0 => 1
  | k + 1 => factors k * (2 ^ (k + 1) + 1)

private lemma factors_pos (k : ℕ) : 0 < factors k := by induction k <;> simp [factors, *]

private lemma factors_dvd {k K : ℕ} (h : k ≤ K) : factors k ∣ factors K := by
  induction K, h using Nat.le_induction with
  | base => rfl
  | succ K _ ih => exact ih.trans (dvd_mul_right ..)

private def level (K : ℕ) := (K + 1) ^ 2
private def whole (K : ℕ) : ℕ := 2 ^ (level K) * factors K

private lemma factors_le (K : ℕ) : factors K ≤ 2 ^ (level K) := by
  induction K with
  | zero => decide
  | succ K ih =>
    have h : 2 ^ (K + 1) + 1 ≤ (2 : ℕ) ^ (K + 2) := by
      rw [pow_succ 2 (K + 1)]
      have : 1 ≤ (2 : ℕ) ^ (K + 1) := Nat.one_le_two_pow
      omega
    exact (Nat.mul_le_mul ih h).trans (by
      rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [level]; nlinarith)

private lemma mesh (m j : ℕ) (hj : m ^ 2 ≤ j) (t : ℝ) (ht : (2 : ℝ) ^ j ≤ t)
    (ht' : t ≤ 2 * (2 : ℝ) ^ j) : ∃ d : ℕ, d ∣ 2 ^ j * factors m ∧ (d : ℝ) ≤ t ∧
      t ≤ (1 + 1 / (2 : ℝ) ^ m) * d := by
  induction m generalizing j t with
  | zero => exact ⟨2 ^ j, dvd_mul_right .., by exact_mod_cast ht, by convert ht' using 1; norm_num⟩
  | succ m ih =>
    let k := m + 1
    let j' := j - k
    have hk : j' + k = j := by
      dsimp [j', k]
      have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    have h₀ : m ^ 2 ≤ j' := by
      dsimp [j',k]
      have : m ^ 2 + (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
      omega
    let P : ℕ := 2 ^ k
    have hp : 0 < P := pow_pos (by decide) _
    have hp' : 0 < (P : ℝ) := by exact_mod_cast hp
    have hpow : (2 : ℝ) ^ j' * P = 2 ^ j := by dsimp [P]; push_cast; rw [← pow_add,hk]
    obtain ⟨e,he,he₁,he₂⟩ := ih j' h₀ (t / P) ((le_div_iff₀ hp').mpr (by linarith))
      ((div_le_iff₀ hp').mpr (by nlinarith only [ht',hpow]))
    have he₀ : 0 ≤ (e : ℝ) := Nat.cast_nonneg _
    have hid : (2 ^ j * factors (m + 1)) = (2 ^ j'*factors m) * (P * (P + 1)) := by
      rw [factors,← hk,pow_add]; change _ = (2 ^ j'*factors m) * (2 ^ k * (2 ^ k + 1)); ring
    have hP : (P : ℝ) = 2 ^ m * 2 := by dsimp [P,k]; push_cast; rw [pow_succ]
    have he₃ : t ≤ (P + 2 : ℝ) * e := by
      have H := (div_le_iff₀ hp').mp he₂
      rw [hP] at H ⊢; field_simp at H; nlinarith
    by_cases h : ((P : ℝ) + 1) * e ≤ t
    · refine ⟨e * (P + 1), hid.symm ▸ Nat.mul_dvd_mul he (dvd_mul_left ..),
        by push_cast; linarith, ?_⟩
      rw [show (2 : ℝ) ^ (m + 1) = (P : ℝ) by simp [P,k]]
      push_cast; field_simp; nlinarith [mul_le_mul_of_nonneg_right he₃ hp'.le]
    · refine ⟨e * P, hid.symm ▸ Nat.mul_dvd_mul he (dvd_mul_right ..),
        by exact_mod_cast (le_div_iff₀ hp').mp he₁, ?_⟩
      have he' := (not_le.mp h).le
      have H : t ≤ (1 + 1 / (P : ℝ)) * ((e : ℝ) * P) := by
        field_simp; nlinarith [mul_le_mul_of_nonneg_right he' hp'.le]
      simpa [P] using H

private lemma next_spec {n d : ℕ} (hd : d < n) : nextDivisor n d ∣ n ∧ d < nextDivisor n d :=
  Nat.sInf_mem (s := {e : ℕ | e ∣ n ∧ d < e}) ⟨n,dvd_refl _,hd⟩
private lemma next_min {n d e : ℕ} (he : e ∣ n) (h : d < e) : nextDivisor n d ≤ e :=
  Nat.sInf_le (s := {e : ℕ | e ∣ n ∧ d < e}) ⟨he,h⟩

private noncomputable abbrev gap (n d : ℕ) : ℝ := (nextDivisor n d : ℝ) / d - 1

private lemma gap_nonneg {d n : ℕ} (hd : 0 < d) (h : d < n) : 0 ≤ gap n d := by
  apply sub_nonneg.mpr; rw [one_le_div (by exact_mod_cast hd : (0 : ℝ)<d)]
  exact_mod_cast (next_spec h).2.le

private lemma shell_bound {K j d : ℕ} (hj : j < level K) (hd₁ : 2 ^ j ≤ d) (hd₂ : d < 2 ^ (j + 1)) :
    nextDivisor (whole K) d ≤ 2 ^ (j + 1) ∧ gap (whole K) d ≤ 2 / (2 : ℝ) ^ j.sqrt := by
  let n := whole K
  have ha : 2 ^ (j + 1) ∣ n := dvd_trans (pow_dvd_pow 2 hj) (dvd_mul_right ..)
  have hn : 0 < n := Nat.mul_pos (by positivity) (factors_pos _)
  have hdn : d < n := hd₂.trans_le (Nat.le_of_dvd hn ha)
  have hnext := next_min ha hd₂
  refine ⟨hnext,?_⟩
  let e := nextDivisor n d
  have hd := (next_spec hdn).2
  have hjm : j.sqrt ≤ K := Nat.le_of_lt_succ ((Nat.sqrt_lt').mpr hj)
  have hpow : (2 : ℝ) ^ j ≤ d := by exact_mod_cast hd₁
  have hpos : 0 < (d : ℝ) := by positivity [lt_of_lt_of_le (pow_pos (by decide : 0 < 2) j) hd₁]
  have h₁ : (2 : ℝ) ^ j ≤ (e : ℝ) - 1 := by
    have H : (2 : ℝ) ^ j + 1 ≤ e := by exact_mod_cast (by omega : 2 ^ j + 1 ≤ e)
    linarith
  have h₂ : (e : ℝ) - 1 ≤ 2 * (2 : ℝ) ^ j := by
    have h : (e : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hnext
    rw [pow_succ'] at h; linarith
  obtain ⟨f,hf,hf₁,hf₂⟩ := mesh j.sqrt j (Nat.sqrt_le' _) _ h₁ h₂
  have hf' : f ∣ n := hf.trans (Nat.mul_dvd_mul (pow_dvd_pow 2 hj.le) (factors_dvd hjm))
  have hf₀ : f ≤ d := by
    by_contra! h
    have h' := next_min hf' h
    change e ≤ f at h'
    have H : (e : ℝ) ≤ f := by exact_mod_cast h'
    linarith
  have hmj : j.sqrt ≤ j := Nat.sqrt_le_self _
  have hsmall : (2 : ℝ) ^ j.sqrt ≤ d := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hmj).trans hd₁
  change (e : ℝ) / d - 1 ≤ _
  have hg := mul_le_mul_of_nonneg_left (by exact_mod_cast hf₀ : (f : ℝ) ≤ d)
    (show 0 ≤ 1 + 1 / (2 : ℝ) ^ j.sqrt by positivity)
  have hp : 0 < (2 : ℝ) ^ j.sqrt := by positivity
  have hh := hf₂.trans hg
  field_simp at hh ⊢; nlinarith


private def starts (n : ℕ) := n.divisors.filter (· < n)

private lemma dual_spec {n d : ℕ} (hd : d ∈ starts n) :
    let e := nextDivisor n d
    n / e ∈ starts n ∧ nextDivisor n (n / e) = n / d ∧ gap n (n / e) = gap n d := by
  have ⟨hdv,hdn⟩ := mem_filter.mp hd
  have hn := (Nat.mem_divisors.mp hdv).2
  have hdvd := Nat.dvd_of_mem_divisors hdv
  have hdpos := Nat.pos_of_mem_divisors hdv
  let e := nextDivisor n d
  obtain ⟨hev,hde⟩ := next_spec hdn
  change e ∣ n at hev; change d < e at hde
  have hne : n / e < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
  have hdu := Nat.div_dvd_of_dvd hev
  have h₁ : n / e < n / d := (Nat.div_lt_div_left hn hev hdvd).mpr hde
  have heq : nextDivisor n (n / e) = n / d := by
    refine le_antisymm (next_min (Nat.div_dvd_of_dvd hdvd) h₁) ?_
    obtain ⟨hf, hxf⟩ := next_spec hne
    let f := nextDivisor n (n / e)
    change f ∣ n at hf; change n / e < f at hxf
    by_contra! H
    have hfd := (Nat.div_lt_div_left hn (Nat.div_dvd_of_dvd hdvd) hf).mpr H
    rw [Nat.div_div_self hdvd hn] at hfd
    have h' := next_min (Nat.div_dvd_of_dvd hf) hfd
    have hrev := (Nat.div_lt_div_left hn hf hdu).mpr hxf
    rw [Nat.div_div_self hev hn] at hrev
    omega
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdu,hn⟩,hne⟩,heq,?_⟩
  change (nextDivisor n (n / e) : ℝ) / (n / e : ℕ) - 1 = (e : ℝ) / d - 1
  rw [heq, Nat.cast_div hdvd (by exact_mod_cast hdpos.ne'),
    Nat.cast_div hev (by exact_mod_cast (show e≠0 by omega))]
  field_simp

private lemma gap_mass {n j : ℕ} (s : Finset ℕ) (hd : ∀ d ∈ s, d ∈ starts n)
    (hj : ∀ d ∈ s, 2 ^ j ≤ d ∧ nextDivisor n d ≤ 2 ^ (j + 1)) : ∑ d ∈ s, gap n d ≤ 1 := by
  let I d := Ico d (nextDivisor n d)
  have disj : (↑s : Set ℕ).PairwiseDisjoint I := by
    intro d hd₁ e he hne
    rw [Function.onFun, disjoint_left]
    intro t ht₁ ht₂
    have h₁ := mem_Ico.mp ht₁; have h₂ := mem_Ico.mp ht₂
    rcases lt_or_gt_of_ne hne with h|h
    · have := next_min (Nat.dvd_of_mem_divisors (mem_filter.mp (hd _ he)).1) h; omega
    · have := next_min (Nat.dvd_of_mem_divisors (mem_filter.mp (hd _ hd₁)).1) h; omega
  have hsub : s.biUnion I ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro t ht; obtain ⟨d,hd',ht⟩ := mem_biUnion.mp ht
    exact mem_Ico.mpr ⟨(hj _ hd').1.trans (mem_Ico.mp ht).1,(mem_Ico.mp ht).2.trans_le (hj _ hd').2⟩
  have hsum := card_le_card hsub
  rw [card_biUnion disj, Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel] at hsum
  have hcast : (∑ d ∈ s, ((nextDivisor n d - d : ℕ) : ℝ)) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast (by simpa [I] using hsum : ∑ d ∈ s, (nextDivisor n d - d) ≤ 2 ^ j)
  calc
    _ ≤ ∑ d ∈ s, ((nextDivisor n d - d : ℕ) : ℝ) / (2 : ℝ) ^ j := by
      apply sum_le_sum; intro d ha
      have hdpos := Nat.pos_of_mem_divisors (mem_filter.mp (hd d ha)).1
      have hde := (next_spec (mem_filter.mp (hd d ha)).2).2
      rw [Nat.cast_sub hde.le]
      change (nextDivisor n d : ℝ) / d - 1 ≤ _
      rw [show (nextDivisor n d : ℝ) / d - 1 = ((nextDivisor n d : ℝ) - d) / d by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hde.le)) (by positivity)
        (by exact_mod_cast (hj d ha).1)
    _ ≤ 1 := by rw [← sum_div,div_le_one (by positivity)]; exact hcast

private lemma finite_estimate (K : ℕ) {α : ℝ} (hα : 1 < α) :
    divisorRatioPowerSum α (whole K) ≤
    2 * ∑ m ∈ range (K + 1), (2 * (m : ℝ) + 1) * (2 / (2 : ℝ) ^ m) ^ (α - 1) := by
  let n := whole K
  let B := level K
  let A := 2 ^ B
  let U := starts n
  let L := U.filter (· < A)
  let H := U.filter (fun d ↦ ¬ d < A)
  let F (d : ℕ) := (gap n d) ^ α
  have hn : 0 < n := Nat.mul_pos (by positivity) (factors_pos K)
  have hA : 0 < A := by dsimp [A]; positivity
  have hnA : n ≤ A * A := Nat.mul_le_mul_left _ (factors_le K)
  have hF {d : ℕ} (hd : d ∈ U) : 0 ≤ F d := Real.rpow_nonneg
    (gap_nonneg (Nat.pos_of_mem_divisors (mem_filter.mp hd).1) (mem_filter.mp hd).2) _
  let dual (d : ℕ) := n / (nextDivisor n d)
  have hmap {d} (hd : d ∈ H) : dual d ∈ L := by
    have ⟨hh,hx⟩ := mem_filter.mp hd
    have he := (next_spec (mem_filter.mp hh).2).2
    refine mem_filter.mpr ⟨(dual_spec hh).1, (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_⟩
    exact hnA.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hA)
  have hhi : ∑ d ∈ H, F d ≤ ∑ d ∈ L, F d := by
    calc
      _ = ∑ d ∈ H, F (dual d) := sum_congr rfl fun d hd ↦ by
        change (gap n d) ^ α = (gap n (n / nextDivisor n d)) ^ α
        rw [(dual_spec (mem_filter.mp hd).1).2.2]
      _ = ∑ i ∈ H.image dual, F i := (sum_image (by
        intro d hd e he h
        have hu := (dual_spec (mem_filter.mp hd).1).2.1
        have hv := (dual_spec (mem_filter.mp he).1).2.1
        change nextDivisor n (dual d) = _ at hu; change nextDivisor n (dual e) = _ at hv
        rw [h,hv] at hu
        have ht := congrArg (n / ·) hu
        simpa only [Nat.div_div_self
          (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hd).1).1) hn.ne',
          Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp he).1).1) hn.ne']
          using ht.symm)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun _ hx ↦ hmap hx))
        (fun _ hx _ ↦ hF (mem_filter.mp hx).1)
  have hjL (d : ℕ) (hd : d ∈ L) : d.log2 ∈ range B := mem_range.mpr
    ((Nat.log2_lt (Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp hd).1).1).ne').mpr
      (mem_filter.mp hd).2)
  have hlocal (j) (hj : j ∈ range B) : ∑ d ∈ L.filter (fun d ↦ d.log2 = j), F d ≤
      (2 / (2 : ℝ) ^ j.sqrt) ^ (α - 1) := by
    let s := L.filter (fun d ↦ d.log2 = j)
    have hdU d (hd : d ∈ s) : d ∈ U := (mem_filter.mp (mem_filter.mp hd).1).1
    have hd' d (hd : d ∈ s) := (Nat.log2_eq_iff (Nat.pos_of_mem_divisors
      (mem_filter.mp (hdU d hd)).1).ne').mp (mem_filter.mp hd).2
    have hb d (hd : d ∈ s) := shell_bound (mem_range.mp hj) (hd' _ hd).1 (hd' _ hd).2
    have hm := gap_mass s hdU (fun d hd ↦ ⟨(hd' d hd).1,(hb d hd).1⟩)
    let c := (2 / (2 : ℝ) ^ j.sqrt) ^ (α - 1)
    calc
      _ ≤ ∑ d ∈ s, gap n d * c := by
        apply sum_le_sum; intro d hd
        have hg := gap_nonneg (Nat.pos_of_mem_divisors (mem_filter.mp (hdU d hd)).1)
          (mem_filter.mp (hdU d hd)).2
        change (gap n d) ^ α ≤ gap n d * c
        rw [show α = 1 + (α - 1) by ring,
          Real.rpow_add_of_nonneg hg (by norm_num) (by linarith), Real.rpow_one]
        apply mul_le_mul_of_nonneg_left _ hg
        exact Real.rpow_le_rpow hg (hb d hd).2 (by linarith)
      _ ≤ c := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hm (by dsimp [c]; positivity)).trans_eq (one_mul _)
  have hsumL : ∑ d ∈ L, F d ≤ ∑ j ∈ range B, (2 / (2 : ℝ) ^ j.sqrt) ^ (α - 1) := by
    rw [← sum_fiberwise_of_maps_to hjL F]; exact sum_le_sum hlocal
  have hsumJ : ∑ j ∈ range B, (2 / (2 : ℝ) ^ j.sqrt) ^ (α - 1) ≤
      ∑ m ∈ range (K + 1), (2 * (m : ℝ) + 1) * (2 / (2 : ℝ) ^ m) ^ (α - 1) := by
    have hmapJ j (hj : j ∈ range B) :=
      mem_range.mpr ((Nat.sqrt_lt').mpr (mem_range.mp hj) : j.sqrt < K + 1)
    rw [← sum_fiberwise_of_maps_to hmapJ (fun j ↦ (2 / (2 : ℝ) ^ j.sqrt) ^ (α - 1))]
    apply sum_le_sum; intro m hm
    let s := (range B).filter (fun j ↦ j.sqrt = m)
    have hc : s.card ≤ 2 * m + 1 := by
      have hs : s ⊆ Ico (m ^ 2) ((m + 1) ^ 2) := by
        intro j hj; have he := (mem_filter.mp hj).2
        exact mem_Ico.mpr ⟨he ▸ Nat.sqrt_le' j,he ▸ (Nat.sqrt_lt'.mp (Nat.lt_succ_self j.sqrt))⟩
      have := card_le_card hs
      simpa [Nat.card_Ico,show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring] using this
    calc
      _ = ∑ _j ∈ s, (2 / (2 : ℝ) ^ m) ^ (α - 1) :=
        sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
      _ = (s.card : ℝ) * (2 / (2 : ℝ) ^ m) ^ (α - 1) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  change ∑ d ∈ U, F d ≤ _
  rw [← sum_filter_add_sum_filter_not U (· < A)]
  change (∑ d ∈ L, F d) + (∑ d ∈ H, F d) ≤ _
  linarith [hsumL.trans hsumJ]
/--
**Integers whose consecutive divisor ratios are close to one.**
For every real $\alpha > 1$ there is a real $C$ with $h_\alpha(n) \le C$ for infinitely many $n$,
where for a real $\alpha$ and a natural number $n$ with divisors
$1 = d_1 < \dots < d_{\tau(n)} = n$, $h_\alpha(n) = \sum_{i < \tau(n)} (d_{i+1}/d_i - 1)^\alpha$.

It asserts the proposition [Erdős Problem 1099 (consecutive divisor
ratios)](divisor-ratio-power-sum-liminf-finite.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #1099, https://www.erdosproblems.com/1099 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "A positive answer to the main
  question was provided by Vose [Vo84] by constructing a specific sequence.").
- M. D. Vose, Integers with consecutive divisors in small ratio, J. Number Theory 19 (1984),
  233–238, https://doi.org/10.1016/0022-314X(84)90107-4.
-/
public theorem divisorRatioPowerSumLiminfFinite_holds : divisorRatioPowerSumLiminfFinite := by
  intro α hα
  let γ := α - 1
  let r : ℝ := (1 / 2 : ℝ) ^ γ
  have hγ : 0 < γ := sub_pos.mpr hα
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  let f (m : ℕ) := (2 * (m : ℝ) + 1) * (2 / (2 : ℝ) ^ m) ^ γ
  have hs₁ : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hr₀])
  have hs₂ := summable_geometric_of_lt_one hr₀.le hr
  have hs : Summable f := by
    apply ((((hs₁.mul_left 2).add hs₂).mul_left ((2 : ℝ) ^ γ))).congr
    intro m
    have he : ((2 : ℝ) / (2 : ℝ) ^ m) ^ γ = 2 ^ γ * r ^ m := by
      rw [show (2 : ℝ) / 2 ^ m = 2 * (1 / 2) ^ m by rw [one_div_pow]; ring,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (m : ℝ),Real.rpow_mul_natCast (by norm_num)]
    dsimp [f]; rw [he]; ring
  refine ⟨2 * ∑' m, f m, frequently_atTop.mpr (fun K ↦ ⟨whole K,?_,?_⟩)⟩
  · have hK : K ≤ level K := by dsimp [level]; nlinarith
    exact hK.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (factors_pos K)))
  · exact (finite_estimate K hα).trans (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun i _ ↦ by positivity)) (by norm_num))

end
end MathlibExt.NumberTheory.DivisorRatioPowerSumErdosProblem1099Wanted
