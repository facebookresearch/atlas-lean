/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Probability.Sampling.SimpleRandomSampling

/-!
# Finite FracMinHash containment moments

The finite query population consists of the distinct labels of `A`; `B` marks the labels
also present in the reference set. Mathlib's `setBernoulli Set.univ p` independently retains
labels with probability `0 ≤ p ≤ 1`. The same decision is used for both sets. Only decisions
on `A` affect the ratio: `(A ∩ S) ∩ (B ∩ S) = (A ∩ S) ∩ B`. This is the collision-free
inclusion model of a perfect continuous hash, not a claim about an integer hash, its threshold
rounding, or coincident hash values.

Rahman Hera, Pierce-Ward and Koslicki, *Deriving confidence intervals for mutation rates across
a wide range of evolutionary distances using FracMinHash* (2023), doi:10.1101/gr.277651.123,
equations (1)–(4), Theorems 1–3 and Corollary 1. The ratio is defined to be zero on an empty
sketch. True containment uses a nonempty query of size `N`. Bias correction and the first-order
expansion at the mean counts require `0 < p ≤ 1`, so that `p*N > 0`. The variance of that
linearization need not equal the exact finite ratio variance. No asymptotic or mutation-model
result is asserted here.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset
open scoped unitInterval ProbabilityTheory

set_option autoImplicit false

open MathlibExt.Probability.Causality MathlibExt.Probability.Sampling

namespace FracMinHash

/-- For a finite query, the fraction of retained labels that are also in `B`.
An empty retained set is scored zero before division. -/
noncomputable def ratio {α : Type*} [Fintype α] (B : Finset α) (S : Set α) : ℝ :=
  by classical exact if S = ∅ then 0 else ((S ∩ (B : Set α)).ncard : ℝ) / S.toFinset.card

private abbrev N (α : Type*) [Fintype α] := Fintype.card α

private noncomputable def mass (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p : ℝ) ^ (n - k)

private theorem atom {α : Type*} [Fintype α] (p : unitInterval) (T : Finset α) :
    (setBer(Set.univ, p)).real {(T : Set α)} =
      (p : ℝ) ^ T.card * (1 - p : ℝ) ^ (N α - T.card) := by
  rw [setBernoulli_real_singleton p (Set.subset_univ _) (Set.toFinite _),
    Set.ncard_sdiff' (Set.subset_univ _)]
  simp [N, Nat.card_eq_fintype_card]

private theorem mix {α : Type*} [Fintype α] (p : unitInterval) (f : Set α → ℝ) :
    ∫ S, f S ∂setBer(Set.univ, p) =
      ∑ k ∈ range (N α + 1), mass (N α) p k * randExp k (fun T : Finset α => f (T : Set α)) := by
  classical
  rw [integral_fintype Integrable.of_finite, ← Fintype.finsetEquivSet.sum_comp,
    ← powerset_univ, sum_powerset, card_univ]
  refine sum_congr rfl fun k hk => ?_
  have hc : ((N α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (show k ≤ N α by simpa [Nat.lt_succ_iff] using hk)
  simp only [Fintype.finsetEquivSet_apply, smul_eq_mul, atom, randExp, mass]
  rw [show ∑ T ∈ (univ : Finset α).powersetCard k,
      (p : ℝ) ^ T.card * (1 - p : ℝ) ^ (N α - T.card) * f (T : Set α) =
      ((p : ℝ) ^ k * (1 - p : ℝ) ^ (N α - k)) *
        ∑ T ∈ (univ : Finset α).powersetCard k, f (T : Set α) by
    rw [mul_sum]; exact sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2]]
  change _ = _ * (_ / ((N α).choose k : ℝ))
  field_simp

end FracMinHash

open FracMinHash

/-- For independent retention with probability `0 ≤ p ≤ 1` on a finite type of cardinality `N`,
the probability that the random subset is nonempty is `1 - (1-p)^N`. This includes `N = 0`. -/
theorem setBernoulli_univ_real_nonempty {α : Type*} [Fintype α] (p : unitInterval) :
    (setBer((Set.univ : Set α), p)).real {S | S.Nonempty} =
      1 - (1 - (p : ℝ)) ^ Fintype.card α := by
  have he : {S : Set α | S.Nonempty} = ({∅} : Set (Set α))ᶜ := by
    ext; simp [Set.nonempty_iff_ne_empty]
  rw [he, measureReal_compl (measurableSet_singleton _)]
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

namespace FracMinHash

private theorem size_mass {α : Type*} [Fintype α] (p : unitInterval) (k : ℕ) :
    (setBer((Set.univ : Set α), p)).real {S | S.ncard = k} = mass (N α) p k := by
  have h := map_ncard_setBernoulli_real_singleton (Set.toFinite (Set.univ : Set α)) p k
  rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)] at h
  simpa [mass, N, Set.ncard_univ, Nat.card_eq_fintype_card, Set.preimage_singleton] using h

end FracMinHash

/-- For the Bernoulli random subset of a finite type of cardinality `N` with rate `0 ≤ p ≤ 1`,
let `T` be a fixed subset of size `k`. If size `k` has positive probability, the conditional
probability of exactly `T` given that size is `1 / choose(N,k)`. -/
theorem cond_ncard_setBernoulli_univ_real_singleton {α : Type*} [Fintype α]
    (p : unitInterval) (T : Finset α)
    (h : 0 < (setBer((Set.univ : Set α), p)).real {S | S.ncard = T.card}) :
    (cond (setBer(Set.univ, p)) {S : Set α | S.ncard = T.card}).real {(T : Set α)} =
      1 / ((Fintype.card α).choose T.card : ℝ) := by
  have hi : {S : Set α | S.ncard = T.card} ∩ {(T : Set α)} = {(T : Set α)} := by
    exact Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (by simp))
  rw [measureReal_def, cond_apply' (measurableSet_singleton _) _, hi, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, size_mass, atom]
  rw [size_mass, mass] at h
  unfold mass
  have ⟨hl, hq⟩ := mul_ne_zero_iff.mp h.ne'
  have ⟨hc, hp⟩ := mul_ne_zero_iff.mp hl
  change _ = 1 / ((N α).choose T.card : ℝ)
  field_simp [hc, hp, hq]

namespace FracMinHash

private noncomputable def mark {α : Type*} (B : Finset α) (i : α) : ℝ := by
  classical exact if i ∈ B then 1 else 0

private theorem ratio_finset {α : Type*} [Fintype α]
    (B T : Finset α) : ratio B T = sampleMean (mark B) T := by
  classical
  by_cases h : T = ∅
  · simp [h, ratio, sampleMean]
  · simp [ratio, h, sampleMean, mark, ← coe_inter]

private theorem mark_mean {α : Type*} [Fintype α]
    (B : Finset α) : popMean (mark B) = (B.card : ℝ) / N α := by
  classical simp [popMean, mark, N]

private theorem positive_sum (n : ℕ) (p : unitInterval) :
    ∑ j ∈ range n, mass n p (j + 1) = 1 - (1 - (p : ℝ)) ^ n := by
  have h := add_pow (p : ℝ) (1 - (p : ℝ)) n
  rw [show (p : ℝ) + (1 - p) = 1 by ring, one_pow, sum_range_succ'] at h
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [eq_sub_iff_add_eq]
  convert h.symm using 2
  exact sum_congr rfl fun j _ => by unfold mass; ring

/-- For a nonempty finite query with independent retention probability `0 ≤ p ≤ 1`, the
zero-on-empty ratio has mean `c * (1 - (1-p)^N)`, where `c` is true containment and `N`
is the query size. Both zero and full overlap are allowed.

Source: M. Rahman Hera, N. T. Pierce-Ward and D. Koslicki, *Genome Research* 33 (2023),
Theorem 1, https://doi.org/10.1101/gr.277651.123. -/
theorem integral_ratio {α : Type*} [Fintype α]
    (p : unitInterval) (B : Finset α) (_hN : 0 < Fintype.card α) :
    ∫ S, ratio B S ∂setBer(Set.univ, p) =
      (B.card : ℝ) / Fintype.card α * (1 - (1 - (p : ℝ)) ^ Fintype.card α) := by
  classical
  rw [mix, sum_range_succ']
  simp only [ratio_finset, randExp, powersetCard_zero, sum_singleton, sampleMean, sum_empty,
    card_empty, Nat.cast_zero, zero_div, mul_zero, add_zero]
  rw [← positive_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjN : j + 1 ≤ Fintype.card α := mem_range.mp hj
  have h := randExp_sampleMean (mark B) (Nat.succ_pos j) hjN
  rw [mark_mean] at h
  change mass _ _ _ * randExp _ (sampleMean _) = _
  rw [h, mul_comm]

/-- For a nonempty finite query of known size `N` and independent retention at rate `0 < p ≤ 1`,
divide the zero-on-empty ratio by the nonempty-sketch probability `1 - (1-p)^N`. -/
noncomputable def corrected {α : Type*} [Fintype α]
    (p : unitInterval) (_hp : 0 < (p : ℝ)) (B : Finset α)
    (_hN : 0 < Fintype.card α) (S : Set α) : ℝ :=
  ratio B S / (1 - (1 - (p : ℝ)) ^ Fintype.card α)

/-- For a nonempty finite query of known size and independent retention at rate `0 < p ≤ 1`,
the corrected ratio has mean equal to the fraction of query labels in `B`.

Source: M. Rahman Hera, N. T. Pierce-Ward and D. Koslicki, *Genome Research* 33 (2023),
Theorem 2, Eq. (4), https://doi.org/10.1101/gr.277651.123. -/
theorem integral_corrected {α : Type*} [Fintype α]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : Finset α)
    (hN : 0 < Fintype.card α) :
    ∫ S, corrected p hp B hN S ∂setBer(Set.univ, p) = (B.card : ℝ) / Fintype.card α := by
  have hq := pow_lt_one₀ (sub_nonneg.mpr p.2.2) (sub_lt_self 1 hp) hN.ne'
  unfold corrected
  rw [integral_div, integral_ratio p B hN, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hq.ne')]

/-- Recurrence for finite query sizes with independent retention probability `0 ≤ p ≤ 1`.
With `q = 1-p`, start at `H = 0` for size zero and update `H` to
`q H + (1-q^(n+1))/(n+1)` on adding a label to a query of size `n`. It evaluates the
unconditional mean reciprocal sketch size with an empty sketch contributing zero. -/
noncomputable def reciprocalSize (p : unitInterval) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - (p : ℝ)) * reciprocalSize p n + (1 - (1 - (p : ℝ)) ^ (n+1)) / (n+1)

private lemma mass_step (n j : ℕ) (p : unitInterval) (hj : j ≤ n) :
    mass (n+1) p (j+1) / (j+1) =
      (1 - (p : ℝ)) * (mass n p (j+1) / (j+1)) + mass (n+1) p (j+1) / (n+1) := by
  rcases eq_or_lt_of_le hj with rfl | hj
  · simp [mass]
  · have hc : ((n : ℝ) + 1) * n.choose j = ((n+1).choose (j+1) : ℝ) * (j+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    have hc' : ((n+1).choose (j+1) : ℝ) = (n.choose j : ℝ) + n.choose (j+1) := by
      exact_mod_cast Nat.choose_succ_succ n j
    simp only [mass, Nat.add_sub_add_right, show n-j = n-(j+1)+1 by omega, pow_succ]
    field_simp
    linear_combination (p : ℝ) ^ j * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (j + 1)) *
      (1 - (p : ℝ)) * (hc + ((n : ℝ)+1) * hc')

private lemma sum_mass_div (n : ℕ) (p : unitInterval) :
    ∑ j ∈ range n, mass n p (j+1) / (j+1) = reciprocalSize p n := by
  induction n with
  | zero => simp [reciprocalSize]
  | succ n ih =>
    simp_rw [sum_congr rfl (fun j (hj : j ∈ range (n+1)) => mass_step n j p
      (Nat.le_of_lt_succ (mem_range.mp hj)))]
    rw [sum_add_distrib, ← mul_sum, ← sum_div, positive_sum, sum_range_succ, ih]
    simp [mass, reciprocalSize]

/-- For a finite query with independent retention at rate `0 ≤ p ≤ 1`, the unconditional
expectation of `1/K` for positive sketch size `K`, scored zero at `K = 0`, is `reciprocalSize`
at the query size. -/
theorem integral_reciprocal_size {α : Type*} [Fintype α] (p : unitInterval) :
    ∫ S : Set α, (if S = ∅ then 0 else 1 / (S.ncard : ℝ)) ∂setBer(Set.univ, p) =
      reciprocalSize p (Fintype.card α) := by
  classical
  rw [mix, sum_range_succ']
  simp only [randExp, powersetCard_zero, sum_singleton, coe_empty, ite_true, zero_div, mul_zero,
    add_zero]
  rw [← sum_mass_div]
  refine sum_congr rfl fun j hj => ?_
  have hk : j+1 ≤ N α := mem_range.mp hj
  have hc : ((N α).choose (j+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
  have eqterm (T : Finset α) (hT : T ∈ univ.powersetCard (j+1)) :
      (if (T : Set α) = ∅ then 0 else 1 / ((T : Set α).ncard : ℝ)) = 1 / ((j:ℝ)+1) := by
    have he := (mem_powersetCard.mp hT).2
    have ht : T ≠ ∅ := by intro h; simp [h] at he
    simp [ht, he]
  rw [sum_congr rfl eqterm, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
  change _ * ((((N α).choose (j+1) : ℝ) * _) / ((N α).choose (j+1) : ℝ)) = _
  field_simp

private lemma mark_var {α : Type*} [Fintype α] (B : Finset α) (hN : 0 < N α) :
    popVar (mark B) = if N α = 1 then 0 else
      B.card * (1 - (B.card : ℝ) / N α) / ((N α : ℝ) - 1) := by
  classical
  rw [popVar, mark_mean]
  change (∑ i, (mark B i - (B.card : ℝ) / N α) ^ 2) / ((N α : ℝ) - 1) = _
  split_ifs with h
  · simp [h]
  · congr 1
    let c := (B.card : ℝ) / N α
    have point (i : α) : (mark B i - c) ^ 2 = (1 - 2*c) * mark B i + c^2 := by
      by_cases hi : i ∈ B <;> simp [mark, hi]; ring
    change ∑ i, (mark B i - c)^2 = _
    simp_rw [point]
    rw [sum_add_distrib, ← mul_sum]
    have hs : ∑ i, mark B i = (B.card : ℝ) := by simp [mark]
    rw [hs, sum_const, card_univ, nsmul_eq_mul]
    have hpos : (N α : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    change _ + (N α : ℝ) * c^2 = _
    dsimp [c]; field_simp; ring

private lemma fixed_second {α : Type*} [Fintype α]
    (B : Finset α) {k : ℕ} (hk : 0 < k) (hkN : k ≤ N α) :
    randExp k (fun T : Finset α => (ratio B T)^2) =
      popMean (mark B)^2 + (1/(k : ℝ) - 1/(N α : ℝ)) * popVar (mark B) := by
  classical
  let y := mark B
  let c := popMean y
  have hv := randExp_sq_sampleMean_sub_popMean y hk hkN
  have hm := randExp_sampleMean y hk hkN
  have hc : ((N α).choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hkN
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hn : (N α : ℝ) ≠ 0 := by exact_mod_cast (hk.trans_le hkN).ne'
  have hx (T : Finset α) : (sampleMean y T - c)^2 =
      (sampleMean y T)^2 - 2*c * sampleMean y T + c^2 := by ring
  change randExp k (fun T => (sampleMean y T - c)^2) = _ at hv
  rw [randExp] at hv hm
  simp_rw [hx] at hv
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_powersetCard, card_univ] at hv
  simp only [ratio_finset, randExp]
  change (∑ T ∈ (univ : Finset α).powersetCard k, (sampleMean y T)^2) /
    ((N α).choose k : ℝ) = c^2 + _
  change (∑ T ∈ (univ : Finset α).powersetCard k, sampleMean y T) /
    ((N α).choose k : ℝ) = c at hm
  rw [div_eq_iff hc] at hm
  rw [hm] at hv
  change (_ - _ + ((N α).choose k : ℝ) * c^2) / ((N α).choose k : ℝ) =
    (1-(k:ℝ)/(N α : ℝ))*popVar y/k at hv
  rw [div_eq_iff hc] at hv ⊢
  linear_combination hv + ((N α).choose k : ℝ) * popVar y *
    (by field_simp : (1-(k:ℝ)/(N α : ℝ))/k = 1/(k : ℝ)-1/(N α : ℝ))

private lemma second_aux {α : Type*} [Fintype α] (B : Finset α) (p : unitInterval) :
    ∫ S, (ratio B S)^2 ∂setBer(Set.univ, p) =
      popMean (mark B)^2 * (1 - (1-(p:ℝ))^(N α)) + popVar (mark B) *
        (reciprocalSize p (N α) - (1 - (1-(p:ℝ))^(N α)) / N α) := by
  classical
  rw [mix, sum_range_succ']
  have he : randExp 0 (fun T : Finset α => (ratio B T)^2) = 0 := by simp [randExp, ratio]
  rw [he, mul_zero, add_zero, ← positive_sum, ← sum_mass_div, sum_div, ← sum_sub_distrib,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [fixed_second B (Nat.succ_pos _) (mem_range.mp hj)]
  push_cast
  ring

/-- Exact second moment of the zero-on-empty ratio for a nonempty finite query with independent
retention at rate `0 ≤ p ≤ 1`. Here `z` is the nonempty-sketch probability, `c` is true
containment and `v` is the finite-population variance of the membership marks. For a query of
one label the within-size variation is zero, without dividing by `N-1`. -/
theorem integral_ratio_sq {α : Type*} [Fintype α]
    (p : unitInterval) (B : Finset α) (hN : 0 < Fintype.card α) :
    let n : ℝ := Fintype.card α
    let c := (B.card : ℝ) / n
    let z := 1 - (1 - (p : ℝ)) ^ Fintype.card α
    let v := if Fintype.card α = 1 then 0 else B.card * (1 - c) / (n - 1)
    ∫ S, (ratio B S)^2 ∂setBer(Set.univ, p) =
      c^2 * z + v * (reciprocalSize p (Fintype.card α) - z/n) := by
  simpa only [mark_mean, mark_var B hN] using second_aux B p

private lemma fiber_congr {α : Type*} [Fintype α] (k : ℕ) {f g : Finset α → ℝ}
    (h : ∀ T ∈ (univ : Finset α).powersetCard k, f T = g T) : randExp k f = randExp k g := by
  simp only [randExp, sum_congr rfl h]

private lemma fiber_scale {α : Type*} [Fintype α] (k : ℕ) (a : ℝ) (f : Finset α → ℝ) :
    randExp k (fun T => a * f T) = a * randExp k f := by
  simp only [randExp, ← mul_sum, mul_div_assoc]

private lemma fiber_center {α : Type*} [Fintype α]
    {k : ℕ} (hk : 0 < k) (hkN : k ≤ N α) (B : Finset α) :
    randExp k (fun T : Finset α => ratio B T - popMean (mark B)) = 0 := by
  classical
  have h := randExp_sampleMean (mark B) hk hkN
  have hc : ((N α).choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hkN
  simp only [ratio_finset, randExp, sum_sub_distrib, sum_const, nsmul_eq_mul, card_powersetCard,
    card_univ, sub_div, mul_div_cancel_left₀ _ hc]
  exact sub_eq_zero.mpr h

private noncomputable def residual {α : Type*} [Fintype α] (B : Finset α) (S : Set α) : ℝ :=
  S.ncard * (ratio B S - popMean (mark B))

private lemma residual_mean {α : Type*} [Fintype α] (B : Finset α) (p : unitInterval) :
    ∫ S, residual B S ∂setBer(Set.univ, p) = 0 := by
  classical
  rw [mix]; refine sum_eq_zero fun k hk => ?_
  have hf : randExp k (fun T : Finset α => residual B T) =
      randExp k (fun T : Finset α => k * (ratio B T - popMean (mark B))) :=
    fiber_congr k fun T hT => by
        simp [residual, (mem_powersetCard.mp hT).2]
  rw [hf, fiber_scale]
  cases k with
  | zero => simp
  | succ j => rw [fiber_center (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hk))]; ring

private lemma mixed_mass (n : ℕ) (p : unitInterval) :
    ∑ k ∈ range (n+1), mass n p k * (k : ℝ) * ((n : ℝ)-k) =
      n * ((n:ℝ)-1) * p * (1-(p:ℝ)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ]
      simp only [sub_self, mul_zero, add_zero]
      have point (j : ℕ) (hj : j ∈ range (n+1)) :
          mass (n+1+1) p (j+1) * (j+1 : ℕ) * ((n+1+1 : ℕ) - (j+1 : ℕ) : ℝ) =
          ((n:ℝ)+2)*((n:ℝ)+1)*(p:ℝ)*(1-p) * mass n p j := by
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        have c1 : ((n+1+1).choose (j+1) : ℝ) * (j+1) =
            ((n:ℝ)+1+1) * (n+1).choose j := by
          exact_mod_cast (Nat.add_one_mul_choose_eq (n+1) j).symm
        have c2 : ((n+1).choose j : ℝ) * ((n:ℝ)+1-j) = (n.choose j : ℝ) * (n+1) := by
          have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n j).symm
          push_cast [Nat.cast_sub (show j ≤ n+1 by omega)] at e
          exact e
        unfold mass
        rw [show n+1+1-(j+1) = (n-j)+1 by omega, pow_succ, pow_succ (1-(p:ℝ))]
        push_cast
        linear_combination (p:ℝ)^j * (p:ℝ) * (1-(p:ℝ))^(n-j) * (1-(p:ℝ)) *
          (((n:ℝ)+1-j) * c1 + ((n:ℝ)+2) * c2)
      rw [sum_congr rfl point, ← mul_sum]
      have ht := add_pow (p:ℝ) (1-(p:ℝ)) n
      rw [show (p:ℝ)+(1-p)=1 by ring, one_pow] at ht
      have hv : ∑ j ∈ range (n+1), mass n p j = 1 := by
        rw [ht]; exact sum_congr rfl fun j _ => by unfold mass; ring
      rw [hv]; push_cast; ring

private lemma residual_second {α : Type*} [Fintype α]
    (B : Finset α) (p : unitInterval) (hN : 0 < N α) :
    ∫ S, (residual B S)^2 ∂setBer(Set.univ, p) =
      (B.card : ℝ) * (1 - (B.card : ℝ) / N α) * p * (1 - (p : ℝ)) := by
  classical
  have hn : (N α : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have point (k : ℕ) (hk : k ∈ range (N α + 1)) :
      randExp k (fun T : Finset α => (residual B T)^2) =
        (k : ℝ) * ((N α : ℝ) - k) * (popVar (mark B) / N α) := by
    have hf : randExp k (fun T : Finset α => (residual B T)^2) =
        randExp k (fun T : Finset α => (k:ℝ)^2 * (sampleMean (mark B) T - popMean (mark B))^2) :=
      fiber_congr k fun T hT => by
        simp [residual, ratio_finset, (mem_powersetCard.mp hT).2, mul_pow]
    rw [hf, fiber_scale]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      rw [randExp_sq_sampleMean_sub_popMean _ (Nat.pos_of_ne_zero hk0)
        (Nat.le_of_lt_succ (mem_range.mp hk))]
      change _ * ((1 - (k:ℝ)/(N α : ℝ)) * _ / k) = _
      field_simp
  rw [mix]
  calc
    _ = (∑ k ∈ range (N α + 1), mass (N α) p k * k * ((N α : ℝ) - k)) *
        (popVar (mark B) / N α) := by
      rw [sum_mul]; exact sum_congr rfl fun k hk => by rw [point k hk]; ring
    _ = _ := by
      rw [mixed_mass, mark_var B hN]
      split_ifs with h
      · have hB : B.card ≤ N α := B.card_le_univ
        have : B.card = 0 ∨ B.card = 1 := by omega
        rcases this with hB | hB <;> simp [hB, h]
      · have hsub : (N α : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
        field_simp

/-- For a nonempty finite query of size `N` and independent retention probability `0 < p ≤ 1`,
the mean sketch size `p*N` is positive. The first-order affine approximation of `x/k` at the
mean marked count and mean sketch size is `c + (X-c*K)/(p*N)`, where `X` is the retained
marked count, `K` the retained query size and `c` true containment. This expands at the mean,
not at an empty observed sketch. At `p = 0` the mean is `(0,0)`: along `(t,t)` and `(0,t)`
for `t > 0`, the quotient is respectively one and zero. Scoring the empty sketch zero does
not make a Taylor expansion at the origin valid. -/
noncomputable def linearized {α : Type*} [Fintype α]
    (p : unitInterval) (_hp : 0 < (p : ℝ)) (B : Finset α)
    (_hN : 0 < Fintype.card α) (S : Set α) : ℝ :=
  let c := (B.card : ℝ) / Fintype.card α
  c + (((S ∩ (B : Set α)).ncard : ℝ) - c * S.ncard) / ((p : ℝ) * Fintype.card α)

/-- For a nonempty finite query of size `N` and independent retention at rate `0 < p ≤ 1`, the
mean sketch size `p*N` is positive. Along the line from the mean counts to the realized counts,
the derivative of `x/k` at the mean is `linearized` minus true containment. No derivative at
an empty realized sketch is required. -/
theorem hasDerivAt_ratio_line {α : Type*} [Fintype α]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : Finset α)
    (hN : 0 < Fintype.card α) (S : Set α) :
    let n : ℝ := Fintype.card α
    let a := (p : ℝ) * B.card
    let b := (p : ℝ) * n
    let x : ℝ := (S ∩ (B : Set α)).ncard
    let k : ℝ := S.ncard
    HasDerivAt (fun t : ℝ => (a + t*(x-a)) / (b + t*(k-b)))
      (linearized p hp B hN S - (B.card : ℝ)/n) 0 := by
  dsimp only
  let a := (p : ℝ) * B.card
  let b := (p : ℝ) * Fintype.card α
  let x : ℝ := (S ∩ (B : Set α)).ncard
  let k : ℝ := S.ncard
  have hb : b ≠ 0 := mul_ne_zero hp.ne' (by exact_mod_cast hN.ne')
  have hl (c d : ℝ) : HasDerivAt (fun t : ℝ => c + t*d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hd := (hl a (x-a)).fun_div (hl b (k-b)) (by simpa using hb)
  convert hd using 1
  simp only [zero_mul, add_zero, linearized, add_sub_cancel_left]
  dsimp [a, b, x, k]
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hp.ne']; ring

private lemma linearized_eq {α : Type*} [Fintype α]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : Finset α)
    (hN : 0 < N α) (S : Set α) :
    linearized p hp B hN S = popMean (mark B) + residual B S / ((p : ℝ) * N α) := by
  classical
  simp only [linearized, mark_mean, residual]
  congr 2
  by_cases hS : S = ∅
  · simp [hS]
  · have hs : (S.ncard : ℝ) ≠ 0 := by
      exact_mod_cast ((Set.ncard_pos (Set.toFinite S)).mpr (Set.nonempty_iff_ne_empty.mpr hS)).ne'
    rw [ratio, ite_eq_right_iff.mpr (by simp [hS]), ← Set.ncard_eq_toFinset_card' S]
    field_simp

/-- Source Theorem 3: for a nonempty finite query of size `N` with independent retention at
rate `0 < p ≤ 1`, the variance of the *linearization* is exactly `nm(1-p)/(pN³)`. Here `n`
and `m` count marked and unmarked query labels. This is not the exact variance of the ratio.

Source: M. Rahman Hera, N. T. Pierce-Ward and D. Koslicki, *Genome Research* 33 (2023),
Theorem 3, https://doi.org/10.1101/gr.277651.123. -/
theorem variance_linearized {α : Type*} [Fintype α]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : Finset α)
    (hN : 0 < Fintype.card α) :
    Var[linearized p hp B hN; setBer(Set.univ, p)] =
      B.card * ((Fintype.card α : ℝ) - B.card) * (1 - (p : ℝ)) /
        ((p : ℝ) * (Fintype.card α : ℝ)^3) := by
  classical
  have eqf := funext (linearized_eq p hp B hN)
  rw [eqf, variance_eq_integral (Measurable.of_discrete.aemeasurable)]
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, integral_div,
    residual_mean, zero_div, add_zero]
  simp only [probReal_univ, one_smul, add_sub_cancel_left, div_pow]
  rw [integral_div, residual_second B p hN]
  have hpos : (N α : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  change _ / ((p:ℝ)*N α)^2 = _ / ((p:ℝ)*(N α : ℝ)^3)
  field_simp [hp.ne']

/-- Source Corollary 1: for a nonempty finite query with independent retention at rate
`0 < p ≤ 1`, dividing the affine statistic by the nonempty-sketch probability `z` divides its
variance by `z²`. This is the variance of the corrected linearization, not of `corrected`.

Source: M. Rahman Hera, N. T. Pierce-Ward and D. Koslicki, *Genome Research* 33 (2023),
Corollary 1, https://doi.org/10.1101/gr.277651.123. -/
theorem variance_linearized_corrected {α : Type*} [Fintype α]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : Finset α)
    (hN : 0 < Fintype.card α) :
    Var[fun S => linearized p hp B hN S / (1-(1-(p:ℝ))^Fintype.card α); setBer(Set.univ, p)] =
      B.card * ((Fintype.card α : ℝ) - B.card) * (1 - (p : ℝ)) /
        ((p : ℝ) * (Fintype.card α : ℝ)^3 * (1-(1-(p:ℝ))^Fintype.card α)^2) := by
  simp only [div_eq_mul_inv, variance_mul_const, variance_linearized, mul_inv_rev, inv_pow]
  ring

/-- For a nonempty finite query of size `N` and independent retention at rate `0 ≤ p ≤ 1`, the
exact variance of the zero-on-empty ratio includes both within-size variation and the
between-empty-and-nonempty term `c² z (1-z)`, with true containment `c` and nonempty-sketch
probability `z`. The one-label case sets the within-size term to zero. -/
theorem variance_ratio {α : Type*} [Fintype α]
    (p : unitInterval) (B : Finset α) (hN : 0 < Fintype.card α) :
    let n : ℝ := Fintype.card α
    let c := (B.card : ℝ) / n
    let z := 1 - (1 - (p : ℝ)) ^ Fintype.card α
    let v := if Fintype.card α = 1 then 0 else B.card * (1 - c) / (n - 1)
    Var[ratio B; setBer(Set.univ, p)] =
      c^2*z*(1-z) + v * (reciprocalSize p (Fintype.card α) - z/n) := by
  classical
  dsimp only
  have hm : MemLp (ratio B) 2 (setBer(Set.univ, p)) :=
    eLpNorm_lt_top_of_finite Integrable.of_finite.aestronglyMeasurable
  rw [variance_eq_sub hm, integral_ratio p B hN]
  simp only [Pi.pow_apply, integral_ratio_sq p B hN]
  ring

/-- For a nonempty finite query of known size and independent retention at rate `0 < p ≤ 1`,
the variance of `corrected` is the actual zero-on-empty ratio variance divided by the square
of the nonempty-sketch probability. No linearization is used. -/
theorem variance_corrected {α : Type*} [Fintype α]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : Finset α)
    (hN : 0 < Fintype.card α) :
    Var[corrected p hp B hN; setBer(Set.univ, p)] =
      Var[ratio B; setBer(Set.univ, p)] / (1-(1-(p:ℝ))^Fintype.card α)^2 := by
  unfold corrected
  simp only [div_eq_mul_inv, variance_mul_const, inv_pow]

end FracMinHash

/-- On a finite ambient type, restrict a Bernoulli random subset with rate `0 ≤ p ≤ 1` to
a finset `A` by taking the preimage under subtype inclusion. The resulting law is the
Bernoulli set measure on the subtype at the same rate, also when `A` is empty. -/
theorem map_preimage_subtype_val_setBernoulli_univ {α : Type*} [Finite α]
    (p : unitInterval) (A : Finset α) :
    (setBer((Set.univ : Set α), p)).map (fun S => (Subtype.val : A → α) ⁻¹' S) =
      setBer((Set.univ : Set A), p) := by
  classical
  rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map Measurable.of_discrete
    Measurable.of_discrete]
  have h := Measure.infinitePi_map_restrict' (fun _ : α => bernoulliMeasure True False p)
    («I» := (A : Set α))
  simp only [Set.mem_univ]
  have hh := congrArg (Measure.map (fun t : (↥A → Prop) => {i | t i})) h
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at hh
  exact hh

namespace FracMinHash

/-- For finite sets `A` and `B` in any ambient type and any common mask `S`, the ratio on the
query labels divides the size of the intersection of the two sketches by the query sketch
size, scoring an empty query sketch zero. This is a pointwise identity, not a sampling law. -/
theorem ratio_query {α : Type*} (A B : Finset α) (S : Set α) :
    ratio (B.preimage (Subtype.val : A → α) Subtype.val_injective.injOn)
      ((Subtype.val : A → α) ⁻¹' S) =
      if (A : Set α) ∩ S = ∅ then 0 else
        ((((A : Set α) ∩ S) ∩ ((B : Set α) ∩ S)).ncard : ℝ) / ((A : Set α) ∩ S).ncard := by
  classical
  let U := (Subtype.val : A → α) ⁻¹' S
  have hI : (Subtype.val : A → α) '' U = (A : Set α) ∩ S := by ext; simp [U]; tauto
  have hJ : (Subtype.val : A → α) '' (U ∩ ((Subtype.val : A → α) ⁻¹' (B : Set α))) =
      ((A : Set α) ∩ S) ∩ ((B : Set α) ∩ S) := by ext; simp [U]; tauto
  have hE : U = ∅ ↔ (A : Set α) ∩ S = ∅ := by rw [← hI]; simp
  unfold ratio
  change (if U = ∅ then _ else _) = _
  simp only [hE]; split_ifs
  · rfl
  · congr 1
    · rw [← hJ, Set.ncard_image_of_injective _ Subtype.val_injective]
      simp [U]
    · exact_mod_cast (show U.toFinset.card = ((A : Set α) ∩ S).ncard by
        rw [← hI, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_eq_toFinset_card'])

/-- In a finite ambient type, sketch a nonempty finite query `A` and any finite reference `B`
with the same mask of independent retention probability `0 ≤ p ≤ 1`. The expected
zero-on-empty ratio is true containment times the nonempty-query-sketch probability.
No nonemptiness or proper-overlap assumption is needed for `B`.

Source: M. Rahman Hera, N. T. Pierce-Ward and D. Koslicki, *Genome Research* 33 (2023),
Theorem 1, https://doi.org/10.1101/gr.277651.123. -/
theorem integral_sketch_containment {α : Type*} [Finite α]
    [DecidableEq α] (p : unitInterval) (A B : Finset α)
    (hA : A.Nonempty) :
    ∫ S : Set α, (if (A : Set α) ∩ S = ∅ then 0 else
      ((((A : Set α) ∩ S) ∩ ((B : Set α) ∩ S)).ncard : ℝ) / ((A : Set α) ∩ S).ncard)
        ∂setBer(Set.univ, p) =
      ((A ∩ B).card : ℝ) / A.card * (1 - (1 - (p : ℝ)) ^ A.card) := by
  classical
  let M := B.preimage (Subtype.val : A → α) Subtype.val_injective.injOn
  have hmc : M.card = (A ∩ B).card := by
    have h : M.image Subtype.val = A ∩ B := by ext; simp [M]; tauto
    rw [← h, card_image_of_injective _ Subtype.val_injective]
  have hN : 0 < Fintype.card A := by simpa using hA.card_pos
  calc
    _ = ∫ S : Set α, ratio M (Subtype.val ⁻¹' S) ∂setBer(Set.univ, p) := by
      exact integral_congr_ae (.of_forall (fun S => (ratio_query A B S).symm))
    _ = ∫ S, ratio M S ∂setBer(Set.univ, p) := by
      rw [← map_preimage_subtype_val_setBernoulli_univ p A,
        integral_map Measurable.of_discrete.aemeasurable
        Integrable.of_finite.aestronglyMeasurable]
    _ = _ := by rw [integral_ratio _ _ hN, hmc, Fintype.card_coe]

end FracMinHash

/-- The pushforward of the Bernoulli set measure on a finite type of cardinality `N` by
`Set.ncard` is the binomial distribution with parameters `N` and `0 ≤ p ≤ 1`, including `N = 0`. -/
theorem map_ncard_setBernoulli_univ {α : Type*} [Fintype α] (p : unitInterval) :
    (setBer((Set.univ : Set α), p)).map Set.ncard = Bin(Fintype.card α, p) := by
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _),
    Set.preimage_singleton, size_mass, binomial_real_singleton]; rfl

/-- A Bernoulli random subset of a finite type of cardinality `N` at rate `0 ≤ p ≤ 1` has
expected cardinality `p*N`, including when the ambient type is empty. -/
theorem integral_ncard_setBernoulli_univ {α : Type*} [Fintype α] (p : unitInterval) :
    (∫ S : Set α, (S.ncard : ℝ) ∂setBer(Set.univ, p)) = (p : ℝ) * Fintype.card α := by
  apply integral_of_hasLaw_binomial (n := Fintype.card α) (p := p)
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [← map_ncard_setBernoulli_univ (α := α) p,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

/-- For a Bernoulli random subset of a finite ambient type with rate `0 ≤ p ≤ 1`, the
expected cardinality of its intersection with a fixed finset `B` is `p*|B|`, including `B = ∅`. -/
theorem integral_ncard_inter_finset_setBernoulli_univ {α : Type*} [Finite α]
    (p : unitInterval) (B : Finset α) :
    (∫ S : Set α, ((S ∩ (B : Set α)).ncard : ℝ) ∂setBer(Set.univ, p)) = (p : ℝ) * B.card := by
  classical
  have he (S : Set α) : (S ∩ (B : Set α)).ncard = ((Subtype.val : B → α) ⁻¹' S).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext; simp
  simp_rw [he]
  have h := integral_ncard_setBernoulli_univ (α := B) p
  rw [← map_preimage_subtype_val_setBernoulli_univ p B,
    integral_map Measurable.of_discrete.aemeasurable
    Integrable.of_finite.aestronglyMeasurable, Fintype.card_coe] at h
  exact h

end ProbabilityTheory
