/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FermatPsp
public import MathlibExt.NumberTheory.StrongPseudoprime
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.TFAE
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.ZMod.UnitsCyclic
import MathlibExt.NumberTheory.FermatPseudoprimeBaseCount
import MathlibExt.NumberTheory.StrongPseudoprimeBaseCount


/-!
# Pseudoprime bases and Fermat numbers

The subgroup criterion for strong pseudoprime bases of an odd composite.

Source: Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
Article A23, Theorem 4.
-/

namespace MetaMathlibExt

private theorem valuation_one_iff_mod_four {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) :
    (p - 1).factorization 2 = 1 ↔ p % 4 = 3 := by
  have hp0 : p - 1 ≠ 0 := by omega
  have he : 2 ∣ p - 1 := by have := Nat.odd_iff.mp ho; omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd hp0 he
  have htwo : 4 ∣ p - 1 ↔ 2 ≤ (p - 1).factorization 2 := by
    simpa using Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hp0
  rw [Nat.dvd_iff_mod_eq_zero] at htwo
  have := Nat.odd_iff.mp ho
  omega

private theorem least_valuation_one_iff {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  have hne := (Nat.nonempty_primeFactors.mpr hn).to_set.image
    (fun p => (p - 1).factorization 2)
  obtain ⟨q, hq, hqv⟩ := Nat.sInf_mem hne
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  constructor
  · intro hv
    exact ⟨q, hqp, Nat.dvd_of_mem_primeFactors hq,
      (valuation_one_iff_mod_four hqp.two_le hqo).mp (hqv.trans hv)⟩
  · rintro ⟨p, hp, hd, hm⟩
    have hpv := (valuation_one_iff_mod_four hp.two_le (ho.of_dvd_nat hd)).mpr hm
    have hple := Nat.sInf_le (s := (fun p => (p - 1).factorization 2) ''
      (n.primeFactors : Set ℕ)) ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, rfl⟩
    have hqpos := Nat.prime_two.factorization_pos_of_dvd
      (by have := hqp.one_lt; omega : q - 1 ≠ 0)
      (by have := Nat.odd_iff.mp hqo; omega : 2 ∣ q - 1)
    dsimp only at hple hqv
    omega

private theorem odd_part_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordCompl[2] (a.gcd b) = (ordCompl[2] a).gcd (ordCompl[2] b) := by
  have hag := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  have hao := (Nat.ordCompl_pos 2 ha).ne'
  have hbo := (Nat.ordCompl_pos 2 hb).ne'
  apply Nat.eq_of_factorization_eq (Nat.ordCompl_pos 2 hag).ne'
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hao)).ne'
  intro p
  rw [Nat.factorization_ordCompl, Nat.factorization_gcd ha hb,
    Nat.factorization_gcd hao hbo, Nat.factorization_ordCompl, Nat.factorization_ordCompl]
  by_cases hp : p = 2 <;> simp [hp]

private theorem geometric_divisor {r v t : ℕ} (hr : 0 < r) (hv : 0 < v)
    (h : (1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i) ∣ 2 ^ t) : v = 1 ∨ r = 1 := by
  by_contra hbad
  have hr2 : 2 ≤ r := by omega
  have hv2 : 2 ≤ v := by omega
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ v)
  have hwpos : 0 < w := by omega
  let q := 2 ^ r
  let s := ∑ i ∈ Finset.range w, q ^ i
  have hs : 0 < s := by
    apply lt_of_lt_of_le (by decide : 0 < 1)
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (q ^ i))
      (by simpa using hwpos : 0 ∈ Finset.range w)
  have hsum : 1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i = 2 + q * s := by
    rw [hw, Nat.add_comm 1 w, Finset.sum_range_succ']
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    change 1 + (q * s + 1) = 2 + q * s
    omega
  rw [hsum] at h
  have hq4 : 4 ∣ q := by
    exact pow_dvd_pow 2 hr2
  have hm : (2 + q * s) % 4 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, (Nat.dvd_iff_mod_eq_zero.mp hq4)]
    norm_num
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hj1 : j = 1 := by
    by_contra hj1
    have hj2 : 2 ≤ j := by
      by_cases hj0 : j = 0
      · simp [hj0] at hj
        omega
      · omega
    have hj4 : 4 ∣ 2 ^ j := pow_dvd_pow 2 hj2
    rw [hj, Nat.dvd_iff_mod_eq_zero.mp hj4] at hm
    contradiction
  have hqpos : 0 < q := Nat.two_pow_pos r
  rw [hj1] at hj
  norm_num at hj
  have := Nat.mul_pos hqpos hs
  omega

private theorem count_divisor_criterion {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime)
    (ho : Odd n)
    (h : {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard) :
    sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ∨
      n.primeFactors.card = 1 := by
  classical
  let r := n.primeFactors.card
  let v := sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ))
  let A := 1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i
  let P := ∏ p ∈ n.primeFactors, (ordCompl[2] (n - 1)).gcd (ordCompl[2] (p - 1))
  let t := ∑ p ∈ n.primeFactors, ((n - 1).gcd (p - 1)).factorization 2
  have hr : 0 < r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hv : 0 < v := by
    obtain ⟨p, hp, he⟩ := Nat.sInf_mem ((Nat.nonempty_primeFactors.mpr hn).to_set.image
      (fun p => (p - 1).factorization 2))
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hpos := Nat.prime_two.factorization_pos_of_dvd
      (by have := hpp.one_lt; omega : p - 1 ≠ 0)
      (by have := Nat.odd_iff.mp hpo; omega : 2 ∣ p - 1)
    change 0 < sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ))
    rw [← he]
    exact hpos
  have hP : 0 < P := Finset.prod_pos fun p _ =>
    Nat.gcd_pos_of_pos_left _ (Nat.ordCompl_pos 2 (by omega : n - 1 ≠ 0))
  have hratio : (A : ℚ) = 1 + (2 ^ (v * r) - 1) / (2 ^ r - 1) := by
    dsimp only [A]
    push_cast
    rw [geom_sum_eq (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hr.ne').ne',
      ← pow_mul, mul_comm r v]
  have hstrong : {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard = A * P := by
    have he := card_strongPseudoprime_bases hn hc ho
    change (_ : ℚ) = (1 + (2 ^ (v * r) - 1) / (2 ^ r - 1)) * _ at he
    rw [← hratio, ← Nat.cast_prod] at he
    exact_mod_cast he
  have hfermat : {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard = 2 ^ t * P := by
    rw [card_fermatPsp_bases_eq_prod_gcd hn hc]
    calc
      _ = ∏ p ∈ n.primeFactors,
          2 ^ ((n - 1).gcd (p - 1)).factorization 2 *
            (ordCompl[2] (n - 1)).gcd (ordCompl[2] (p - 1)) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp1 : p - 1 ≠ 0 := by have := (Nat.prime_of_mem_primeFactors hp).one_lt; omega
        rw [← odd_part_gcd (by omega : n - 1 ≠ 0) hp1]
        exact (Nat.ordProj_mul_ordCompl_eq_self ((n - 1).gcd (p - 1)) 2).symm
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact geometric_divisor hr hv ((Nat.mul_dvd_mul_iff_right hP).mp
    (by simpa only [hstrong, hfermat] using h))

private theorem strong_fermat_power {n : ℕ} {b : ZMod n} (h : IsStrongPseudoprime n b) :
    b ^ (n - 1) = 1 := by
  obtain ⟨_, _, _, k, d, hkd, _, hb⟩ := h
  rw [hkd]
  rcases hb with hb | ⟨i, hi, hb⟩
  · rw [mul_comm, pow_mul, hb, one_pow]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
    rw [hj, pow_add, pow_succ, show 2 ^ i * 2 * 2 ^ j * d = (2 ^ i * d) * 2 * 2 ^ j by ring,
      pow_mul, pow_mul, hb, neg_one_sq, one_pow]

private theorem subgroup_representatives {n : ℕ} (hn : 1 < n) (H : Subgroup (ZMod n)ˣ) :
    Nat.card H = {b : ℕ | 1 ≤ b ∧ b < n ∧ ∃ u ∈ H, (u : ZMod n) = b}.ncard := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  change (H : Set (ZMod n)ˣ).ncard = _
  apply Set.ncard_congr (fun (u : (ZMod n)ˣ) _ => (u : ZMod n).val)
  · intro u hu
    have hpos := (ZMod.val_eq_zero (u : ZMod n)).not.mpr u.ne_zero
    exact ⟨by omega, ZMod.val_lt _, u, hu, (ZMod.natCast_zmod_val _).symm⟩
  · intro u w _ _ he
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun b : ℕ => (b : ZMod n)) he
  · rintro b ⟨_, hb, u, hu, he⟩
    exact ⟨u, hu, by rw [he, ZMod.val_natCast_of_lt hb]⟩

private theorem subgroup_count_divides {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime)
    (H : Subgroup (ZMod n)ˣ)
    (hH : ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n)) :
    {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard := by
  have : NeZero n := ⟨by omega⟩
  let K := (powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker
  have hs : {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard = Nat.card H := by
    rw [subgroup_representatives hn H]
    congr 1
    ext b
    constructor
    · rintro ⟨hb, hbn, hsp⟩
      have hu := IsUnit.of_pow_eq_one (strong_fermat_power hsp) (by omega : n - 1 ≠ 0)
      refine ⟨hb, hbn, hu.unit, (hH _).mpr ?_, hu.unit_spec⟩
      simpa only [hu.unit_spec] using hsp
    · rintro ⟨hb, hbn, u, hu, he⟩
      exact ⟨hb, hbn, he ▸ (hH u).mp hu⟩
  have hf : {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard = Nat.card K := by
    rw [subgroup_representatives hn K]
    congr 1
    ext b
    constructor
    · rintro ⟨hb, hbn, hfp⟩
      have hpow := (Nat.probablePrime_iff_zmod_one n (by omega : b ≠ 0)).mp hfp.1
      have hu := IsUnit.of_pow_eq_one hpow (by omega : n - 1 ≠ 0)
      refine ⟨hb, hbn, hu.unit, ?_, hu.unit_spec⟩
      change hu.unit ^ (n - 1) = 1
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] using hpow
    · rintro ⟨hb, hbn, u, hu, he⟩
      change u ^ (n - 1) = 1 at hu
      refine ⟨hb, hbn, ?_, hc, hn⟩
      rw [Nat.probablePrime_iff_zmod_one n (by omega : b ≠ 0), ← he]
      exact congrArg Units.val hu
  rw [hs, hf]
  apply Subgroup.card_dvd_of_le
  intro u hu
  change u ^ (n - 1) = 1
  exact Units.ext (strong_fermat_power ((hH u).mp hu))

private theorem bases_subgroup_of_not_square {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime)
    (ho : Odd n) (hns : ¬IsSquare (-1 : ZMod n)) :
    ∃ H : Subgroup (ZMod n)ˣ,
      ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n) := by
  obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  have hk : 0 < k := by
    have he := Nat.Odd.sub_odd ho odd_one
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkd
    exact (Nat.not_even_iff_odd.mpr hd) (hkd ▸ he)
  have hdcanon : ordCompl[2] (n - 1) = d := by
    rw [hkd, Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hd.not_two_dvd_nat]
  let H : Subgroup (ZMod n)ˣ :=
    { carrier := {u | u ^ d = 1 ∨ u ^ d = -1}
      one_mem' := Or.inl (one_pow d)
      mul_mem' := by
        intro a b ha hb
        change (a * b) ^ d = 1 ∨ (a * b) ^ d = -1
        rw [mul_pow]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
      inv_mem' := by
        intro a ha
        change a⁻¹ ^ d = 1 ∨ a⁻¹ ^ d = -1
        rw [inv_pow]
        rcases ha with ha | ha <;> simp [ha] }
  refine ⟨H, fun u => ?_⟩
  change (u ^ d = 1 ∨ u ^ d = -1) ↔ _
  constructor
  · intro hu
    refine ⟨hn, hc, ho, k, d, hkd, hd, ?_⟩
    rcases hu with hu | hu
    · exact Or.inl (congrArg Units.val hu)
    · refine Or.inr ⟨0, hk, ?_⟩
      simpa only [pow_zero, one_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        using congrArg Units.val hu
  · rintro ⟨_, _, _, k', d', hkd', hd', hu⟩
    have hdd : d' = d := by
      rw [hkd', Nat.ordCompl_pow_mul_of_not_dvd k' Nat.prime_two hd'.not_two_dvd_nat]
        at hdcanon
      exact hdcanon
    rcases hu with hu | ⟨i, _, hu⟩
    · exact Or.inl (Units.ext (hdd ▸ hu))
    · cases i with
      | zero =>
        apply Or.inr
        apply Units.ext
        simpa only [pow_zero, one_mul, hdd, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          using hu
      | succ i =>
        exfalso
        apply hns
        refine ⟨(u : ZMod n) ^ (2 ^ i * d'), ?_⟩
        rw [← pow_two, ← pow_mul, show 2 ^ i * d' * 2 = 2 ^ (i + 1) * d' by ring]
        exact hu.symm

private theorem cyclic_involution_eq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {a b : G} (ha : a ^ 2 = 1) (ha1 : a ≠ 1) (hb : b ^ 2 = 1) (hb1 : b ≠ 1) : a = b := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hoa : orderOf a = 2 := orderOf_eq_prime ha ha1
  have hob : orderOf b = 2 := orderOf_eq_prime hb hb1
  have hc : ({x : G | orderOf x = 2} : Finset G).card ≤ 1 := by
    rw [IsCyclic.card_orderOf_eq_totient (hoa ▸ orderOf_dvd_card (x := a))]
    decide
  exact Finset.card_le_one.mp hc a (by simpa using hoa) b (by simpa using hob)

private theorem bases_subgroup_of_cyclic {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime)
    (ho : Odd n) [IsCyclic (ZMod n)ˣ] :
    ∃ H : Subgroup (ZMod n)ˣ,
      ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (2 < n) := ⟨by have := Nat.odd_iff.mp ho; omega⟩
  have hneg : (-1 : (ZMod n)ˣ) ≠ 1 := fun h =>
    ZMod.neg_one_ne_one (congrArg Units.val h)
  have htest (y : (ZMod n)ˣ) (k : ℕ) (h : y ^ 2 ^ k = 1) :
      y = 1 ∨ ∃ i < k, y ^ 2 ^ i = -1 := by
    induction k with
    | zero => exact Or.inl (by simpa using h)
    | succ k ih =>
      have hsq : (y ^ 2 ^ k) ^ 2 = 1 := by rwa [pow_succ, pow_mul] at h
      rcases eq_or_ne (y ^ 2 ^ k) 1 with he | he
      · rcases ih he with hy | ⟨i, hi, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨i, hi.trans (Nat.lt_succ_self k), hy⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, cyclic_involution_eq hsq he neg_one_sq hneg⟩
  let H := (powMonoidHom (n - 1) : (ZMod n)ˣ →* (ZMod n)ˣ).ker
  refine ⟨H, fun u => ?_⟩
  change u ^ (n - 1) = 1 ↔ _
  constructor
  · intro hu
    obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
    have hy : (u ^ d) ^ 2 ^ k = 1 := by rw [← pow_mul, mul_comm d, ← hkd]; exact hu
    refine ⟨hn, hc, ho, k, d, hkd, hd, ?_⟩
    rcases htest (u ^ d) k hy with h | ⟨i, hi, he⟩
    · exact Or.inl (congrArg Units.val h)
    · refine Or.inr ⟨i, hi, ?_⟩
      simpa only [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm d,
        Units.val_neg, Units.val_one] using congrArg Units.val he
  · intro h
    exact Units.ext (strong_fermat_power h)

/-- **When the strong pseudoprime bases form a subgroup.** Let $n > 1$ be an odd number that is
not prime, let $r$ be the number of distinct prime factors of $n$, and let $v$ be the least
exponent of $2$ in $p - 1$ over the prime factors $p$ of $n$. Then the following are equivalent:
(a) there is a subgroup of the unit group $(\mathbb{Z}/n\mathbb{Z})^\times$ whose elements are
exactly the units $u$ such that $n$ is a strong pseudoprime to the base $u$; (b) the number of
$b$ with $1 \le b < n$ such that $n$ is a strong pseudoprime to the base $b$ divides the number
of $b$ with $1 \le b < n$ such that $n$ is a Fermat pseudoprime to the base $b$, that is,
$n \mid b^{n-1} - 1$; (c) $v = 1$ or $r = 1$; (d) some prime $p \equiv 3 \pmod 4$ divides $n$,
or $n$ is a prime power.

Source: Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
Article A23, Theorem 4 (`integers-2024-A23-thm-4`). -/
public theorem strongPseudoprime_bases_subgroup_tfae {n : ℕ} (hn : 1 < n)
    (hcomp : ¬n.Prime) (hodd : Odd n) :
    let r := n.primeFactors.card
    let v := sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ))
    [∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n),
      {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
        {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard,
      v = 1 ∨ r = 1,
      (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3) ∨ IsPrimePow n].TFAE
    := by
  dsimp only
  tfae_have 1 → 2 := by
    rintro ⟨H, hH⟩
    exact subgroup_count_divides hn hcomp H hH
  tfae_have 2 → 3 := by
    exact count_divisor_criterion hn hcomp hodd
  tfae_have 3 ↔ 4 := by
    exact or_congr (least_valuation_one_iff hn hodd) isPrimePow_iff_card_primeFactors_eq_one.symm
  tfae_have 4 → 1 := by
    rintro (⟨p, hp, hd, hm⟩ | hpow)
    · apply bases_subgroup_of_not_square hn hcomp hodd
      intro hs
      exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
        (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩) hs hm
    · obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpow
      have hpd : p ∣ n := by rw [← hpk]; exact dvd_pow_self p hk.ne'
      have hp2 : p ≠ 2 := (hodd.of_dvd_nat hpd).ne_two_of_dvd_nat (dvd_refl p)
      have : IsCyclic (ZMod n)ˣ := by
        rw [← hpk]
        exact ZMod.isCyclic_units_of_prime_pow p hp hp2 k
      exact bases_subgroup_of_cyclic hn hcomp hodd
  tfae_finish


end MetaMathlibExt
