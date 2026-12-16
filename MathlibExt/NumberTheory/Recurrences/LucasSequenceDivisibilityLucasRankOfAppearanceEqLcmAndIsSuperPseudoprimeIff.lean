/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Units
import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift

/-!
# Rank of appearance and super Lucas pseudoprimes

For a nondegenerate Lucas pair and an odd composite `N > 1` coprime to `Q * D`,
assume each prime factor has a rank plateau ending at exponent `m p`, with
`N.factorization p ≤ m p`. The rank of `N` equals the LCM of the prime ranks, and
`N` is a super Lucas pseudoprime exactly when each prime factor equals its Jacobi
symbol modulo that LCM. The proof uses recurrence periodicity, a quadratic algebra
in prime characteristic, and multiplicativity of the Jacobi symbol over divisors.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.16.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Super pseudoprime.** Let $P, Q$ be integers with $Q \neq 0$, let $D = P^2 - 4Q$, and let $S$
be a property of natural numbers. A natural number $N$ is a super pseudoprime of type $S$ with
parameters $(P, Q)$ when $N$ is odd, $N > 1$, $N$ is not prime, $\gcd(N, QD) = 1$, and every
divisor $d > 1$ of $N$ is prime or has property $S$.

Taking for $S$ the property of being a Lucas, strong Lucas or Frobenius pseudoprime with
parameters $(P, Q)$ gives the super Lucas, super strong Lucas and super Frobenius pseudoprimes.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, generalising Definition 3.13, which defines the Lucas case
and says the strong Lucas and Frobenius cases are defined similarly. -/
public def IsSuperPseudoprime (L : LucasSequenceParams) (S : ℕ → Prop) (N : ℕ) : Prop :=
  Odd N ∧ 1 < N ∧ ¬ N.Prime ∧ Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1 ∧
    ∀ d : ℕ, d ∣ N → 1 < d → d.Prime ∨ S d

private theorem rank_periodic (L : LucasSequenceParams) (n : ℕ)
    (hQ : IsCoprime (n : ℤ) L.q) (hr : 0 < lucasRankOfAppearance L n) :
    Function.Periodic (fun i => (n : ℤ) ∣ lucasU L i) (lucasRankOfAppearance L n) := by
  let r := lucasRankOfAppearance L n
  have hUr : (n : ℤ) ∣ lucasU L r :=
    (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hr)).2
  have hQunit : IsUnit (L.q : ZMod n) := (ZMod.isUnit_intCast_iff_isCoprime _ _).2 hQ
  have hunit : IsUnit (lucasU L (r + 1) : ZMod n) := by
    have hzero : (lucasU L r : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hUr
    have hc := congrArg (fun z : ℤ => (z : ZMod n)) (lucasU_cassini L r)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, hzero, zero_mul, sub_zero] at hc
    rw [← isUnit_pow_succ_iff (n := 1), hc]
    exact hQunit.pow r
  intro i
  have hs := (ZMod.intCast_eq_intCast_iff _ _ n).2
    (lucas_recurrence_add_modEq_of_dvd_lucasU L (lucasU L) (lucasU_add_two L)
      r n hUr (Int.isCoprime_iff_gcd_eq_one.mp hQ) i)
  simp only [Int.cast_mul] at hs
  apply propext
  change (n : ℤ) ∣ lucasU L (i + r) ↔ (n : ℤ) ∣ lucasU L i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hs, hunit.mul_right_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem rank_dvd_iff (L : LucasSequenceParams) (n : ℕ)
    (hQ : IsCoprime (n : ℤ) L.q) (hr : 0 < lucasRankOfAppearance L n) (i : ℕ) :
    lucasRankOfAppearance L n ∣ i ↔ (n : ℤ) ∣ lucasU L i := by
  have hperiod := rank_periodic L n hQ hr
  constructor
  · intro hi
    have hmod := hperiod.map_mod_nat i
    rw [Nat.mod_eq_zero_of_dvd hi] at hmod
    exact hmod ▸ (by simp [lucasU])
  · intro hi
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hrem : (n : ℤ) ∣ lucasU L (i % lucasRankOfAppearance L n) :=
      (hperiod.map_mod_nat _).symm ▸ hi
    exact (Nat.not_le_of_lt (Nat.mod_lt _ hr))
      (lucasRankOfAppearance_le_of_dvd L (Nat.pos_of_ne_zero hne) hrem)

private theorem prime_rank_pos_of_plateau (L : LucasSequenceParams) (p e : ℕ)
    (hnext : lucasRankOfAppearance L (p ^ (e + 1)) ≠ lucasRankOfAppearance L p) :
    0 < lucasRankOfAppearance L p := by
  by_contra h
  have hz : lucasRankOfAppearance L p = 0 := by omega
  have hpos : 0 < lucasRankOfAppearance L (p ^ (e + 1)) := by omega
  obtain ⟨r, hr, hd⟩ := Nat.nonempty_of_pos_sInf hpos
  have hp : (p : ℤ) ∣ (p ^ (e + 1) : ℕ) := by
    exact_mod_cast dvd_pow_self p (Nat.succ_ne_zero e)
  have hbase := (lucasRankOfAppearance_spec L ⟨r, hr, hp.trans hd⟩).1
  omega

private theorem prime_power_rank_eq_of_plateau (L : LucasSequenceParams) (p e k : ℕ)
    (hbase : 0 < lucasRankOfAppearance L p)
    (hplateau : lucasRankOfAppearance L (p ^ e) = lucasRankOfAppearance L p)
    (hk : 0 < k) (hke : k ≤ e) :
    lucasRankOfAppearance L (p ^ k) = lucasRankOfAppearance L p := by
  have he : 0 < lucasRankOfAppearance L (p ^ e) := by omega
  have htop := (Nat.sInf_mem (Nat.nonempty_of_pos_sInf he)).2
  have hdiv : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p hke
  have hmiddle := lucasRankOfAppearance_spec L
    ⟨lucasRankOfAppearance L (p ^ e), he, hdiv.trans htop⟩
  apply le_antisymm
  · simpa only [hplateau] using lucasRankOfAppearance_le_of_dvd L he (hdiv.trans htop)
  · have hp : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p hk.ne'
    exact lucasRankOfAppearance_le_of_dvd L hmiddle.1 (hp.trans hmiddle.2)

private theorem rank_eq_lcm_of_plateaus (L : LucasSequenceParams) (N : ℕ)
    (hN : N ≠ 0) (hQ : IsCoprime (N : ℤ) L.q) (m : ℕ → ℕ)
    (hm : ∀ p ∈ N.primeFactors,
      lucasRankOfAppearance L (p ^ m p) = lucasRankOfAppearance L p ∧
        lucasRankOfAppearance L (p ^ (m p + 1)) ≠ lucasRankOfAppearance L p ∧
          N.factorization p ≤ m p) :
    lucasRankOfAppearance L N = N.primeFactors.lcm (lucasRankOfAppearance L) := by
  have hpos (p : ℕ) (hp : p ∈ N.primeFactors) : 0 < lucasRankOfAppearance L p :=
    prime_rank_pos_of_plateau L p (m p) (hm p hp).2.1
  have hH : 0 < N.primeFactors.lcm (lucasRankOfAppearance L) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p hp => (hpos p hp).ne')
  have hUH : (N : ℤ) ∣ lucasU L (N.primeFactors.lcm (lucasRankOfAppearance L)) := by
    rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    have hpN : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p hk).trans hpk, hN⟩
    have heq := prime_power_rank_eq_of_plateau L p (m p) k (hpos p hpN)
      (hm p hpN).1 (Nat.pos_of_ne_zero hk)
      (((hp.pow_dvd_iff_le_factorization hN).mp hpk).trans (hm p hpN).2.2)
    have hQk : IsCoprime ((p ^ k : ℕ) : ℤ) L.q :=
      hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpk)
    have hposk : 0 < lucasRankOfAppearance L (p ^ k) := by rw [heq]; exact hpos p hpN
    rw [← Int.natCast_dvd, ← rank_dvd_iff L (p ^ k) hQk hposk, heq]
    exact Finset.dvd_lcm hpN
  have hspec := lucasRankOfAppearance_spec L
    ⟨N.primeFactors.lcm (lucasRankOfAppearance L), hH, hUH⟩
  apply le_antisymm
  · exact lucasRankOfAppearance_le_of_dvd L hH hUH
  · apply Nat.le_of_dvd hspec.1
    apply Finset.lcm_dvd
    intro p hp
    have hpN : (p : ℤ) ∣ (N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.mem_primeFactors.mp hp).2.1
    exact (rank_dvd_iff L p (hQ.of_isCoprime_of_dvd_left hpN) (hpos p hp) _).mpr
      (hpN.trans hspec.2)


private theorem quadratic_lucas_power (L : LucasSequenceParams) (p n : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) (-L.q) L.p) ^ (n + 1) =
      ⟨-L.q * (lucasU L n : ZMod p), (lucasU L (n + 1) : ZMod p)⟩ := by
  induction n with
  | zero => simp [lucasU_zero, lucasU_one, QuadraticAlgebra.omega]
  | succ n ih =>
    rw [pow_succ', ih, QuadraticAlgebra.omega_mul_mk]
    ext
    · simp
    · simp only [lucasU_add_two, Int.cast_sub, Int.cast_mul]
      ring

private theorem prime_lucas_congruences (L : LucasSequenceParams) (p : ℕ)
    (hp : p.Prime) (hodd : Odd p) :
    (lucasU L p : ZMod p) = (jacobiSym (L.p ^ 2 - 4 * L.q) p : ZMod p) ∧
      2 * (-L.q : ZMod p) * (lucasU L (p - 1) : ZMod p) - L.p =
        -(jacobiSym (L.p ^ 2 - 4 * L.q) p : ZMod p) * L.p := by
  let : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-L.q) L.p
  let : CharP A p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod p) (a := -L.q) (b := L.p)) p
  let w : A := QuadraticAlgebra.omega
  let t : A := 2 * w - L.p
  have ht2 : t ^ 2 = (L.p ^ 2 - 4 * L.q : ℤ) := by
    ext <;> simp [A, t, w, QuadraticAlgebra.omega, pow_two,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> ring
  have hpform : p = 2 * (p / 2) + 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have ht : t ^ p = (jacobiSym (L.p ^ 2 - 4 * L.q) p : A) * t := by
    calc
      t ^ p = (t ^ 2) ^ (p / 2) * t := by
        calc
          t ^ p = t ^ (2 * (p / 2) + 1) := congrArg (t ^ ·) hpform
          _ = (t ^ 2) ^ (p / 2) * t := by rw [pow_succ, pow_mul]
      _ = (jacobiSym (L.p ^ 2 - 4 * L.q) p : A) * t := by
        rw [ht2, ← QuadraticAlgebra.C_intCast, ← QuadraticAlgebra.C_pow,
          ← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym,
          QuadraticAlgebra.C_intCast]
  have hCpow (z : ℤ) : (z : A) ^ p = z := by
    rw [← QuadraticAlgebra.C_intCast, ← QuadraticAlgebra.C_pow, ZMod.pow_card]
  have htwoPow : (2 : A) ^ p = 2 := by simpa only [Int.cast_ofNat] using hCpow 2
  have hf : 2 * w ^ p - L.p =
      (jacobiSym (L.p ^ 2 - 4 * L.q) p : A) * (2 * w - L.p) := by
    simpa only [t, sub_pow_char, mul_pow, hCpow, htwoPow] using ht
  have hpow : w ^ p =
      ⟨-L.q * (lucasU L (p - 1) : ZMod p), (lucasU L p : ZMod p)⟩ := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using quadratic_lucas_power L p (p - 1)
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact CharP.cast_ne_zero_of_ne_of_prime (ZMod p) (p := p) Nat.prime_two (by
      intro hp2
      exact (by decide : ¬ Odd (2 : ℕ)) (hp2 ▸ hodd))
  constructor
  · have hi := congrArg QuadraticAlgebra.im hf
    rw [hpow] at hi
    simp [A, w, QuadraticAlgebra.omega,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at hi
    apply mul_left_cancel₀ htwo
    simpa only [mul_comm] using hi
  · have hr := congrArg QuadraticAlgebra.re hf
    rw [hpow] at hr
    simpa [A, w, QuadraticAlgebra.omega, mul_assoc, neg_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] using hr


private theorem index_cast (L : LucasSequenceParams) (n : ℕ) (hn : 1 < n)
    (hD : IsCoprime (n : ℤ) (L.p ^ 2 - 4 * L.q)) :
    (lucasPseudoprimeIndex L n : ℤ) = (n : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) n := by
  apply Int.toNat_of_nonneg
  rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hD.symm) with hj | hj
  · rw [hj]; omega
  · rw [hj]; omega

private theorem prime_dvd_lucas_index (L : LucasSequenceParams) (p : ℕ)
    (hp : p.Prime) (hodd : Odd p)
    (hcop : IsCoprime (p : ℤ) (L.q * (L.p ^ 2 - 4 * L.q))) :
    (p : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hu, hv⟩ := prime_lucas_congruences L p hp hodd
  have htwo : (2 : ZMod p) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime (ZMod p) (p := p) Nat.prime_two (by
      intro hp2
      exact (by decide : ¬ Odd (2 : ℕ)) (hp2 ▸ hodd))
  have hq : (L.q : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_intCast_iff_isCoprime _ _).mpr hcop.of_mul_right_left).ne_zero
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases jacobiSym.eq_one_or_neg_one
    (Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_right_right.symm) with hj | hj
  · have hidx : lucasPseudoprimeIndex L p = p - 1 := by
      simp only [lucasPseudoprimeIndex, hj]
      omega
    rw [hidx]
    simp only [hj, Int.cast_one, neg_one_mul, sub_eq_neg_self] at hv
    have hz : 2 * (-L.q : ZMod p) * (lucasU L (p - 1) : ZMod p) = 0 := by
      linear_combination hv
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero htwo (neg_ne_zero.mpr hq))
  · have hidx : lucasPseudoprimeIndex L p = p + 1 := by
      simp only [lucasPseudoprimeIndex, hj]
      omega
    have hrec : (lucasU L (p + 1) : ZMod p) =
        L.p * (lucasU L p : ZMod p) - L.q * (lucasU L (p - 1) : ZMod p) := by
      simpa only [Nat.sub_add_cancel hp.one_lt.le,
        show p - 1 + 2 = p + 1 by have h := hp.one_lt; omega,
        Int.cast_sub, Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod p))
          (lucasU_add_two L (p - 1))
    simp only [hj, Int.cast_neg, Int.cast_one, neg_neg, one_mul] at hu hv
    rw [hidx, hrec, hu]
    apply mul_left_cancel₀ htwo
    linear_combination hv

private theorem modEq_of_index_dvd (L : LucasSequenceParams) (n d : ℕ)
    (hd : 1 < d) (hD : IsCoprime (d : ℤ) (L.p ^ 2 - 4 * L.q))
    (hQ : IsCoprime (n : ℤ) L.q) (hr : 0 < lucasRankOfAppearance L n)
    (hU : (n : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L d)) :
    (d : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) d [ZMOD (lucasRankOfAppearance L n : ℤ)] := by
  have hdiv := (rank_dvd_iff L n hQ hr _).mpr hU
  have hz := Int.natCast_dvd_natCast.mpr hdiv
  rw [index_cast L d hd hD] at hz
  exact Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using dvd_neg.mpr hz)


private theorem modEq_of_prime_congruences (D : ℤ) (d : ℕ) (hd : d ≠ 0) (H : ℤ)
    (h : ∀ p ∈ d.primeFactors, (p : ℤ) ≡ jacobiSym D p [ZMOD H]) :
    (d : ℤ) ≡ jacobiSym D d [ZMOD H] := by
  have hprod := Int.ModEq.listProd_map (l := d.primeFactorsList) (fun p hp =>
    h p (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactorsList hd).mp hp |>.1,
      (Nat.mem_primeFactorsList hd).mp hp |>.2, hd⟩))
  have hn (p : ℕ) (hp : p ∈ d.primeFactorsList) : p ≠ 0 :=
    (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  simpa only [← Nat.cast_list_prod, ← jacobiSym.list_prod_right hn,
    Nat.prod_primeFactorsList hd] using hprod

private theorem super_divisor_modEq (L : LucasSequenceParams) (N q d : ℕ)
    (h : IsSuperPseudoprime L (IsLucasPseudoprime L) N)
    (hr : 0 < lucasRankOfAppearance L q)
    (hdN : d ∣ N) (hd : 1 < d) (hqd : q ∣ d) :
    (d : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) d
      [ZMOD (lucasRankOfAppearance L q : ℤ)] := by
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr h.2.2.2.1
  have hdZ : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdN
  have hdcop := hcop.of_isCoprime_of_dvd_left hdZ
  have hqZ : (q : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hqd
  have hQ := hdcop.of_mul_right_left.of_isCoprime_of_dvd_left hqZ
  apply modEq_of_index_dvd L q d hd hdcop.of_mul_right_right hQ hr
  rcases h.2.2.2.2 d hdN hd with hp | hc
  · exact hqZ.trans (prime_dvd_lucas_index L d hp (h.1.of_dvd_nat hdN) hdcop)
  · exact hqZ.trans hc.2.2.2.2


/-- **Rank of appearance and super Lucas pseudoprimes.** Let $P, Q$ be integers with $Q \neq 0$
such that the pair $(P, Q)$ is nondegenerate, let $D = P^2 - 4Q$, and write $\rho(m)$ for the rank
of appearance of $m$ in the Lucas sequence $U(P, Q)$. Let $N > 1$ be an odd number that is not
prime, with $\gcd(N, QD) = 1$, and for each prime $p \mid N$ let $k_p$ be the exponent of $p$ in
$N$ and let $m_p \ge k_p$ satisfy $\rho(p^{m_p}) = \rho(p)$ and $\rho(p^{m_p + 1}) \neq \rho(p)$.
Let $h$ be the least common multiple of the $\rho(p)$ over the primes $p \mid N$. Then
$\rho(N) = h$, and $N$ is a super Lucas pseudoprime with parameters $(P, Q)$ if and only if
$p \equiv (D/p) \pmod h$ for every prime $p \mid N$, where $(D/p)$ is the Jacobi symbol.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.16 (`integers-2025-A107-thm-3-16`). -/
public theorem lucasRankOfAppearance_eq_lcm_and_isSuperPseudoprime_iff
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (N : ℕ) (hNodd : Odd N)
    (hN1 : 1 < N)
    (hNc : ¬ N.Prime) (hcop : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1) (m : ℕ → ℕ)
    (hm : ∀ p ∈ N.primeFactors,
      lucasRankOfAppearance L (p ^ m p) = lucasRankOfAppearance L p ∧
        lucasRankOfAppearance L (p ^ (m p + 1)) ≠ lucasRankOfAppearance L p ∧
          N.factorization p ≤ m p) :
    lucasRankOfAppearance L N = N.primeFactors.lcm (lucasRankOfAppearance L) ∧
    (IsSuperPseudoprime L (IsLucasPseudoprime L) N ↔ ∀ p ∈ N.primeFactors,
      (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p
        [ZMOD ((N.primeFactors.lcm (lucasRankOfAppearance L) : ℕ) : ℤ)])
    := by
  have _ := hL
  have hN0 : N ≠ 0 := by omega
  have hcopZ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hQ := hcopZ.of_mul_right_left
  have hRank := rank_eq_lcm_of_plateaus L N hN0 hQ m hm
  have hpos (p : ℕ) (hp : p ∈ N.primeFactors) : 0 < lucasRankOfAppearance L p :=
    prime_rank_pos_of_plateau L p (m p) (hm p hp).2.1
  have hrN : 0 < lucasRankOfAppearance L N := by
    rw [hRank]
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p hp => (hpos p hp).ne')
  refine ⟨hRank, ?_⟩
  constructor
  · intro hsuper p hp
    rw [Int.modEq_iff_dvd, Int.natCast_dvd, Finset.lcm_dvd_iff]
    intro q hq
    obtain ⟨hpprime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hqprime, hqN, _⟩ := Nat.mem_primeFactors.mp hq
    have hpZ : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hpN
    have hpcop := hcopZ.of_isCoprime_of_dvd_left hpZ
    have hqp :
        (p : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) p
          [ZMOD (lucasRankOfAppearance L q : ℤ)] := by
      by_cases hqdiv : q ∣ N / p
      · have hdiv : N / p ∣ N := Nat.div_dvd_of_dvd hpN
        have hdivZ : ((N / p : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
        have hdivpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpN) hpprime.pos
        have hdiv1 : 1 < N / p := hqprime.one_lt.trans_le (Nat.le_of_dvd hdivpos hqdiv)
        have hNm := super_divisor_modEq L N q N hsuper (hpos q hq) (dvd_refl N) hN1 hqN
        have hdm := super_divisor_modEq L N q (N / p) hsuper (hpos q hq) hdiv hdiv1 hqdiv
        have hfactor := Nat.div_mul_cancel hpN
        rw [← hfactor, Nat.cast_mul,
          jacobiSym.mul_right' _ hdivpos.ne' hpprime.ne_zero] at hNm
        have hcancel := (hdm.mul_right (p : ℤ)).symm.trans hNm
        rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp
          (hcopZ.of_mul_right_right.of_isCoprime_of_dvd_left hdivZ).symm) with hj | hj
        · simpa only [hj, one_mul] using hcancel
        · simpa only [hj, neg_one_mul, neg_neg] using hcancel.neg
      · have hmul : q ∣ N / p * p := (Nat.div_mul_cancel hpN).symm ▸ hqN
        have hqp : q ∣ p := (hqprime.dvd_mul.mp hmul).resolve_left hqdiv
        have heq := (Nat.prime_dvd_prime_iff_eq hqprime hpprime).mp hqp
        subst q
        exact modEq_of_index_dvd L p p hpprime.one_lt hpcop.of_mul_right_right
          hpcop.of_mul_right_left (hpos p hp)
          (prime_dvd_lucas_index L p hpprime (hNodd.of_dvd_nat hpN) hpcop)
    exact Int.natCast_dvd.mp hqp.dvd
  · intro hcong
    refine ⟨hNodd, hN1, hNc, hcop, ?_⟩
    intro d hdN hd1
    by_cases hdprime : d.Prime
    · exact Or.inl hdprime
    · have hd0 : d ≠ 0 := by omega
      have hdZ : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdN
      have hdcop := hcopZ.of_isCoprime_of_dvd_left hdZ
      refine Or.inr ⟨hNodd.of_dvd_nat hdN, hd1, hdprime,
        Int.isCoprime_iff_gcd_eq_one.mp hdcop, ?_⟩
      have hdcong := modEq_of_prime_congruences (L.p ^ 2 - 4 * L.q) d hd0
        ((N.primeFactors.lcm (lucasRankOfAppearance L) : ℕ) : ℤ) (fun p hp =>
          hcong p (Nat.mem_primeFactors.mpr
            ⟨(Nat.mem_primeFactors.mp hp).1, ((Nat.mem_primeFactors.mp hp).2.1).trans hdN, hN0⟩))
      have hidx : ((N.primeFactors.lcm (lucasRankOfAppearance L) : ℕ) : ℤ) ∣
          (lucasPseudoprimeIndex L d : ℤ) := by
        rw [index_cast L d hd1 hdcop.of_mul_right_right]
        simpa only [neg_sub] using dvd_neg.mpr hdcong.dvd
      apply hdZ.trans
      apply (rank_dvd_iff L N hQ hrN _).mp
      rw [hRank]
      exact Int.natCast_dvd_natCast.mp hidx


end

end MetaMathlibExt
