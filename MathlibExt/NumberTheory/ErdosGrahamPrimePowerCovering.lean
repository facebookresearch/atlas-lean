/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NotCoveringOfNonintersecting
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.CardIntervalMod
import MathlibExt.NumberTheory.ExactlyOneDivisorDensity

/-!
# Prime-power coprime-disjoint congruence sets

For prime `p` and `k ≥ 1`, the congruences modulo the nontrivial divisors of `p ^ k` can
be chosen disjoint. Every coprime-disjoint assignment has disjoint classes, and the limiting
proportion covered in `[1, N]` is the sum of the reciprocals of these divisors.

## References

* Sarosh Adenwalla, *A Question of Erdős and Graham on Covering Systems*, INTEGERS 26
  (2026), Article A52, pp. 1–10, Proposition 4.1 (p. 7) and Lemma 2.1.
  https://math.colgate.edu/~integers/aa52/aa52.pdf
* The limit proof uses `ExactlyOneDivisorDensity.tendsto_count_below_pos_div` for a single
  residue class before summing over the disjoint classes.
-/

namespace MathlibExt.NumberTheory.ErdosGrahamCoveringWanted

open Filter
open scoped Topology

-- Any two nontrivial divisors of a prime power have a common prime factor.
private theorem prime_dvd_of_nontrivial_divisor {p k d : ℕ} (hp : p.Prime)
    (hd : d ∈ (p ^ k).divisors) (hd₁ : 1 < d) : p ∣ d := by
  obtain ⟨i, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp hd
  have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd₁
  simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ i from hi)

private theorem lower_power_not_congruent {p i j : ℕ} (hp : p.Prime) (hi : 0 < i)
    (hij : i < j) {x : ℤ} (hx : x ≡ (p : ℤ) ^ (i - 1) [ZMOD (p : ℤ) ^ i])
    (hy : x ≡ (p : ℤ) ^ (j - 1) [ZMOD (p : ℤ) ^ j]) : False := by
  have hz : (p : ℤ) ^ (j - 1) ≡ 0 [ZMOD (p : ℤ) ^ i] :=
    Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  have h := hx.symm.trans ((hy.of_dvd (pow_dvd_pow _ hij.le)).trans hz)
  have hd : p ^ i ∣ p ^ (i - 1) := by exact_mod_cast Int.modEq_zero_iff_dvd.mp h
  exact (pow_lt_pow_right₀ hp.one_lt (by omega : i - 1 < i)).not_ge
    (Nat.le_of_dvd (pow_pos hp.pos _) hd)

private theorem prime_power_nonintersecting (p k : ℕ) (hp : p.Prime) :
    IsNonIntersecting (p ^ k) := by
  let a : ℕ → ℤ := fun d => ((d / p : ℕ) : ℤ)
  have hres (i : ℕ) (hi : 0 < i) : a (p ^ i) = (p : ℤ) ^ (i - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    change (((p ^ (j + 1) / p : ℕ) : ℤ)) = (p : ℤ) ^ j
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.cast_pow]
  refine isNonIntersecting_of_disjoint a ?_
  intro d e hd he hd₁ he₁ hne x hx hy
  obtain ⟨i, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp hd
  obtain ⟨j, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp he
  have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd₁
  have hj : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he₁
  rw [hres i hi, Nat.cast_pow] at hx
  rw [hres j hj, Nat.cast_pow] at hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact lower_power_not_congruent hp hi h hx hy
  · exact hne rfl
  · exact lower_power_not_congruent hp hj h hy hx

private theorem tendsto_card_filter_Icc_modEq_div_atTop {d : ℕ} (hd : 0 < d) (z : ℤ) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun x : ℕ =>
      (x : ℤ) ≡ z [ZMOD (d : ℤ)]).card : ℝ) / N) atTop (𝓝 (1 / (d : ℝ))) := by
  let P : ℕ → Prop := fun x => (x : ℤ) ≡ z [ZMOD (d : ℤ)]
  have hP (x : ℕ) : P (x % d) ↔ P x := by
    have hm := Int.natCast_modEq_iff.mpr (Nat.mod_modEq x d)
    exact ⟨hm.symm.trans, hm.trans⟩
  have h := ExactlyOneDivisorDensity.tendsto_count_below_pos_div hd hP
  let r := (z % (d : ℤ)).toNat
  have hr : (r : ℤ) ≡ z [ZMOD (d : ℤ)] := by
    dsimp only [r]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd.ne'))]
    exact Int.mod_modEq _ _
  have hcard : ((Finset.range d).filter P).card = 1 := by
    have hfilter : (Finset.range d).filter P = (Finset.range d).filter (· ≡ r [MOD d]) :=
      Finset.filter_congr fun x _ =>
        ⟨fun hx => Int.natCast_modEq_iff.mp (hx.trans hr.symm),
          fun hx => (Int.natCast_modEq_iff.mpr hx).trans hr⟩
    rw [hfilter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card d hd]
    simp [Nat.div_self hd]
  rw [hcard, Nat.cast_one] at h
  have hscale : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h₂ := h₁.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at h₂
    apply h₂.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self (by exact_mod_cast hN.ne')]
  have hprod := (h.comp (tendsto_add_atTop_nat 1)).mul hscale
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hset : ((Finset.range (N + 1)).filter fun x => 0 < x ∧ P x) = (Finset.Icc 1 N).filter P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, h₁, hP⟩
      exact ⟨⟨h₁, by omega⟩, hP⟩
    · rintro ⟨⟨h₁, hx⟩, hP⟩
      exact ⟨by omega, h₁, hP⟩
  dsimp only [Function.comp_apply]
  rw [hset]
  dsimp only [P]
  field_simp

private theorem sum_inv_prime_pow (p k : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ k).divisors.filter (1 < ·), (1 : ℝ) / d =
      ((p : ℝ) ^ k - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) := by
  have hpow (i : ℕ) : (1 < p ^ i) ↔ 0 < i := by
    cases i with
    | zero => simp
    | succ i => simp [one_lt_pow₀ hp.one_lt]
  rw [Nat.divisors_prime_pow hp, Finset.filter_map, Finset.sum_map]
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk, Nat.cast_pow, hpow]
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp₁ : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  have heq : (∑ i ∈ (Finset.range (k + 1)).filter (0 < ·), 1 / (p : ℝ) ^ i) =
      ∑ j ∈ Finset.range k, (p : ℝ) ^ j / (p : ℝ) ^ k := by
    apply Finset.sum_bij (fun i _ => k - i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro i hi j hj h
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨k - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [show (p : ℝ) ^ k = (p : ℝ) ^ (k - i) * (p : ℝ) ^ i by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      field_simp
  rw [heq, ← Finset.sum_div, geom_sum_eq hp₁]
  field_simp

/-- **Proposition 4.1**: `p ^ k` (`p` prime, `k ≥ 1`)
is non-intersecting, and every CD congruence set of
`p ^ k` covers the integers with density
`(p ^ k - 1) / (p ^ k (p - 1))`.

Source: Sarosh Adenwalla, "A Question of Erdős and
Graham on Covering Systems", INTEGERS 26 (2026),
Article A52, Proposition 4.1 (`integers-2026-A52-prop-4-1`). -/
public theorem isNonIntersecting_prime_pow_and_density (p k : ℕ) (hp : p.Prime)
    (hk : 1 ≤ k) :
    IsNonIntersecting (p ^ k) ∧ ∀ a : ℕ → ℤ, IsCDCongruenceSetOf (p ^ k) a →
      Filter.Tendsto
        (fun N : ℕ => ((((Finset.Icc 1 N).filter fun x : ℕ =>
          ∃ d ∈ (p ^ k).divisors, 1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)]).card : ℕ) : ℝ) / N)
        Filter.atTop
        (nhds (((p : ℝ) ^ k - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)))) := by
  classical
  refine ⟨?_, fun a ha => ?_⟩
  · rcases eq_or_lt_of_le hk with heq | _
    · rw [← heq, pow_one]
      exact isNonIntersecting_of_prime hp
    · exact prime_power_nonintersecting p k hp
  · let D := (p ^ k).divisors.filter (1 < ·)
    let S (N d : ℕ) := (Finset.Icc 1 N).filter fun x : ℕ => (x : ℤ) ≡ a d [ZMOD (d : ℤ)]
    have hd (d : ℕ) (h : d ∈ D) : d ∈ (p ^ k).divisors ∧ 1 < d := Finset.mem_filter.mp h
    have hdisj (N : ℕ) : (D : Set ℕ).PairwiseDisjoint (S N) := by
      intro d hdD e heD hne
      obtain ⟨hd', h₁⟩ := hd d hdD
      obtain ⟨he', h₂⟩ := hd e heD
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hpg := Nat.dvd_gcd (prime_dvd_of_nontrivial_divisor hp hd' h₁)
        (prime_dvd_of_nontrivial_divisor hp he' h₂)
      have hcop : ¬ Nat.Coprime d e := fun hc =>
        hp.not_dvd_one (Nat.coprime_iff_gcd_eq_one.mp hc ▸ hpg)
      exact ha.not_modEq_of_not_coprime hd' he' h₁ h₂ hne hcop
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hset (N : ℕ) : ((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ d ∈ (p ^ k).divisors, 1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)]) = D.biUnion (S N) := by
      ext x
      simp only [D, S, Finset.mem_filter, Finset.mem_biUnion]
      aesop
    rw [← sum_inv_prime_pow p k hp]
    have hlim : Tendsto (fun N : ℕ => ∑ d ∈ D, ((S N d).card : ℝ) / N) atTop
        (𝓝 (∑ d ∈ D, (1 : ℝ) / d)) :=
      tendsto_finsetSum D fun d hdD =>
        tendsto_card_filter_Icc_modEq_div_atTop (lt_trans Nat.zero_lt_one (hd d hdD).2) (a d)
    convert hlim using 1
    funext N
    rw [hset N, Finset.card_biUnion (hdisj N), Nat.cast_sum, Finset.sum_div]

end MathlibExt.NumberTheory.ErdosGrahamCoveringWanted
