/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomic
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesEqSubOneOfNotIsLargeZsigmondyPrime
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimeMul
import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicMemIcc
import MathlibExt.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicProduct

/-!
# A size criterion for a large Zsigmondy prime

For distinct coprime positive integers `a`, `b` and `n ≥ 3`,
`MetaMathlibExt.exists_isLargeZsigmondyPrime_of_lt` produces a large Zsigmondy prime
when every prime factor `q` of `n` satisfies `(n + 1) * q < Φₙ(a, b)`.

The private helper `MetaMathlibExt.exists_large_ordered` proves that a large Zsigmondy
prime exists under `0 < b < a`, `a.Coprime b`, `3 ≤ n` and the size hypothesis
`(n + 1) * q < Φₙ(a, b)` for every prime factor `q` of `n`. Its proof is by contradiction:
if there were no large prime, every prime factor of `Φₙ(a, b)` would be `n + 1` or the
greatest prime factor `q` of `n`, with valuation at most one. Thus
`|Φₙ(a, b)| ∣ (n + 1) * q`, so `Φₙ(a, b) ≤ (n + 1) * q`, contradicting the hypothesis.
The private helper `MetaMathlibExt.cyclotomic_natAbs_swap` proves
`|Φₙ(a, b)| = |Φₙ(b, a)|` when `b < a` and `0 < n`, using the product formula.
Together with positivity of the ordered cyclotomic value, this equality transfers the
size hypothesis in the case `a < b` to the ordered helper.

## Main results

* `MetaMathlibExt.exists_isLargeZsigmondyPrime_of_lt`

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 7.
-/

namespace MetaMathlibExt

private theorem cyclotomic_natAbs_swap {a b : ℕ} (hba : b < a) {n : ℕ} (hn : 0 < n) :
    (homogenizedCyclotomic n (a : ℤ) (b : ℤ)).natAbs =
      (homogenizedCyclotomic n (b : ℤ) (a : ℤ)).natAbs := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmem := n.mem_divisors_self hn.ne'
    have heq : (∏ d ∈ n.divisors, homogenizedCyclotomic d (a : ℤ) (b : ℤ)).natAbs =
        (∏ d ∈ n.divisors, homogenizedCyclotomic d (b : ℤ) (a : ℤ)).natAbs := by
      rw [prod_divisors_homogenizedCyclotomic hn, prod_divisors_homogenizedCyclotomic hn]
      rw [← neg_sub ((a : ℤ) ^ n) ((b : ℤ) ^ n), Int.natAbs_neg]
    simp only [Int.natAbs_prod] at heq
    rw [← Finset.prod_erase_mul _ _ hmem, ← Finset.prod_erase_mul _ _ hmem] at heq
    have hproper : (∏ d ∈ n.divisors.erase n,
        (homogenizedCyclotomic d (a : ℤ) (b : ℤ)).natAbs) =
        ∏ d ∈ n.divisors.erase n, (homogenizedCyclotomic d (b : ℤ) (a : ℤ)).natAbs := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hdn, hd⟩ := Finset.mem_erase.mp hd
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) hdn)
        (Nat.pos_of_mem_divisors hd)
    rw [← hproper] at heq
    apply mul_left_cancel₀ _ heq
    apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    have hfull : (∏ d ∈ n.divisors,
        (homogenizedCyclotomic d (a : ℤ) (b : ℤ)).natAbs) ≠ 0 := by
      rw [← Int.natAbs_prod, prod_divisors_homogenizedCyclotomic hn, Int.natAbs_ne_zero]
      apply sub_ne_zero.mpr
      have hpow : (b : ℤ) ^ n < (a : ℤ) ^ n := by
        exact_mod_cast (Nat.pow_lt_pow_left hba hn.ne')
      exact hpow.ne'
    exact Finset.prod_ne_zero_iff.mp hfull d (Finset.mem_of_mem_erase hd)

private theorem exists_large_ordered {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 3 ≤ n)
    (hlt : ∀ q ∈ n.primeFactors, ((n + 1) * q : ℤ) < homogenizedCyclotomic n a b) :
    ∃ p, IsLargeZsigmondyPrime a b n p := by
  classical
  by_contra hno
  have hno : ∀ p, ¬ IsLargeZsigmondyPrime a b n p := by simpa using hno
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  let q := n.maxPrimeFac
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
  have hqn : q ∈ n.primeFactors := hq.mem_primeFactors Nat.maxPrimeFac_dvd hn0.ne'
  let c := homogenizedCyclotomic n (a : ℤ) (b : ℤ)
  have hcpos : 0 < c := lt_trans
    (by exact_mod_cast (Nat.mul_pos (by omega : 0 < n + 1) hq.pos)) (hlt q hqn)
  have hcne : c ≠ 0 := hcpos.ne'
  have hcd : c ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
    rw [← prod_divisors_homogenizedCyclotomic hn0]
    exact Finset.dvd_prod_of_mem _ (n.mem_divisors_self hn0.ne')
  have hclass : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ c →
      (p = n + 1 ∨ p = q) ∧ padicValInt p c ≤ 1 := by
    intro p hp hpc
    have : Fact p.Prime := ⟨hp⟩
    have hpd := hpc.trans hcd
    have hex : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k :=
      ⟨n, hn0, hpd⟩
    have hk := (Nat.find_spec hex).1
    have hpk := (Nat.find_spec hex).2
    have hkmin : ∀ m, 0 < m → m < Nat.find hex →
        ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m := by
      intro m hm hmk hpm
      exact Nat.find_min hex hmk ⟨hm, hpm⟩
    rcases prime_dvd_homogenizedCyclotomic_cases hb hba hcop hn2 hp hpc hk hpk hkmin with
      htwo | hprim | hother
    · obtain ⟨rfl, β, hβ, hnβ⟩ := htwo
      have hβ2 : 2 ≤ β := by
        by_contra hh
        have : β = 1 := by omega
        simp [this] at hnβ
        omega
      have hqeq : q = 2 := by
        have hqd : q ∣ 2 ^ β := hnβ ▸ Nat.maxPrimeFac_dvd
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
      have hnat : 2 ∣ a ^ n - b ^ n := by
        have heq : ((a ^ n - b ^ n : ℕ) : ℤ) = (a : ℤ) ^ n - (b : ℤ) ^ n := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hba.le n), Nat.cast_pow, Nat.cast_pow]
        exact Int.natCast_dvd_natCast.mp (heq.symm ▸ hpd)
      have habpow := hcop.pow n n
      have hna : ¬ 2 ∣ a := by
        intro ha2
        have ha2pow := dvd_pow ha2 hn0.ne'
        have hb2pow : 2 ∣ b ^ n := by
          exact (Nat.dvd_sub_iff_right (Nat.pow_le_pow_left hba.le n) ha2pow).mp hnat
        exact Nat.prime_two.not_dvd_one (habpow ▸ Nat.dvd_gcd ha2pow hb2pow)
      have hnb : ¬ 2 ∣ b := by
        intro hb2
        have hb2pow := dvd_pow hb2 hn0.ne'
        have ha2pow : 2 ∣ a ^ n := by
          exact (Nat.dvd_sub_iff_left (Nat.pow_le_pow_left hba.le n) hb2pow).mp hnat
        exact Nat.prime_two.not_dvd_one (habpow ▸ Nat.dvd_gcd ha2pow hb2pow)
      have haodd := Nat.not_even_iff_odd.mp (fun he => hna (even_iff_two_dvd.mp he))
      have hbodd := Nat.not_even_iff_odd.mp (fun he => hnb (even_iff_two_dvd.mp he))
      have hval := (padicValInt_two_homogenizedCyclotomic hb hba haodd hbodd hn0).2.2.1
        ⟨β, hβ2, hnβ⟩
      exact ⟨Or.inr hqeq.symm, hval.le⟩
    · obtain ⟨_, _, hprim⟩ := hprim
      have heq := eq_sub_one_of_not_isLargeZsigmondyPrime hb hba hcop hn2 hprim (hno p)
      have hp2 := hp.two_le
      refine ⟨Or.inl (by omega), ?_⟩
      by_contra hv
      have hsquare : (p : ℤ) ^ 2 ∣ c := (padicValInt_dvd_iff 2 c).mpr (Or.inr (by omega))
      exact hno p ⟨hprim, Or.inl (hsquare.trans hcd)⟩
    · obtain ⟨hpn, hmax, _, _, hval⟩ := hother
      have hpq : p ≤ q := Nat.le_maxPrimeFac hn0.ne' hp (Nat.dvd_of_mem_primeFactors hpn)
      exact ⟨Or.inr (le_antisymm hpq (hmax q hqn)), hval.le⟩
  have hdiv : c.natAbs ∣ (n + 1) * q := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hpk
    have : Fact p.Prime := ⟨hp⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hpc : (p : ℤ) ∣ c := by
      exact (Int.natCast_dvd.mpr ((dvd_pow_self p hk.ne').trans hpk))
    obtain ⟨hcases, hval⟩ := hclass p hp hpc
    have hkval : k ≤ padicValInt p c := by
      have hpkint : (p : ℤ) ^ k ∣ c := by
        exact_mod_cast (Int.natCast_dvd.mpr hpk)
      exact ((padicValInt_dvd_iff k c).mp hpkint).resolve_left hcne
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one]
    rcases hcases with rfl | rfl
    · exact dvd_mul_right (n + 1) q
    · exact dvd_mul_left q (n + 1)
  have hcle := Nat.le_of_dvd (Nat.mul_pos (by omega) hq.pos) hdiv
  have hcleint : (c.natAbs : ℤ) ≤ ((n + 1) * q : ℤ) := by exact_mod_cast hcle
  have hcabs : c ≤ (c.natAbs : ℤ) := Int.le_natAbs
  have hcleint : c ≤ ((n + 1) * q : ℤ) := hcabs.trans hcleint
  exact (not_lt_of_ge hcleint) (hlt q hqn)

/-- **A size criterion for a large Zsigmondy prime.** Let $a$ and $b$ be distinct coprime
positive integers and let $n \ge 3$. If $(n + 1) q < \Phi_n(a, b)$ for every prime factor $q$ of
$n$, where $\Phi_n(a, b)$ is the homogenized cyclotomic value, then there is a large Zsigmondy
prime for $(a, b, n)$.

Equivalently, the hypothesis asks that $n + 1$ times the greatest prime factor of $n$ be less
than $\Phi_n(a, b)$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 7. -/
public theorem exists_isLargeZsigmondyPrime_of_lt {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hcop : a.Coprime b) (hn : 3 ≤ n)
    (hlt : ∀ q ∈ n.primeFactors, ((n + 1) * q : ℤ) < homogenizedCyclotomic n a b) :
    ∃ p, IsLargeZsigmondyPrime a b n p
    := by
  classical
  rcases lt_or_gt_of_ne hab with hba | hba
  · have hn0 : 0 < n := by omega
    have hmem := homogenizedCyclotomic_mem_Icc ha hba hn0
    have hbase : (0 : ℤ) < (b : ℤ) - (a : ℤ) := by
      have hcast : (a : ℤ) < (b : ℤ) := by exact_mod_cast hba
      omega
    have hpos : 0 < homogenizedCyclotomic n (b : ℤ) (a : ℤ) :=
      lt_of_lt_of_le (pow_pos hbase _) hmem.1
    have hle : homogenizedCyclotomic n (a : ℤ) (b : ℤ) ≤
        homogenizedCyclotomic n (b : ℤ) (a : ℤ) := by
      calc
        homogenizedCyclotomic n (a : ℤ) (b : ℤ) ≤
            ((homogenizedCyclotomic n (a : ℤ) (b : ℤ)).natAbs : ℤ) := Int.le_natAbs
        _ = ((homogenizedCyclotomic n (b : ℤ) (a : ℤ)).natAbs : ℤ) := by
          rw [cyclotomic_natAbs_swap hba hn0]
        _ = homogenizedCyclotomic n (b : ℤ) (a : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_pos hpos]
    obtain ⟨p, hprim, hlarge⟩ := exists_large_ordered ha hba hcop.symm hn
      (fun q hq => (hlt q hq).trans_le hle)
    refine ⟨p, ⟨⟨hprim.prime, hprim.one_le, hprim.two_le, ?_, ?_⟩, ?_⟩⟩
    · exact dvd_sub_comm.mp hprim.dvd
    · intro m hm hmn hd
      exact hprim.not_dvd_of_lt hm hmn (dvd_sub_comm.mp hd)
    · rcases hlarge with hd | hp
      · exact Or.inl (dvd_sub_comm.mp hd)
      · exact Or.inr hp
  · exact exists_large_ordered hb hba hcop hn hlt


end MetaMathlibExt
