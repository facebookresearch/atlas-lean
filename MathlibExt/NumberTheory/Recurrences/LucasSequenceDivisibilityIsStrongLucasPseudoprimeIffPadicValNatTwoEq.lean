/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-!
# Strong Lucas pseudoprimes via the $2$-adic valuation of ranks

For a nondegenerate Lucas pair $(P, Q)$ with discriminant $D = P^2 - 4Q$ and a Lucas pseudoprime
$N$ with $\gcd(N, PQD) = 1$, the theorem `isStrongLucasPseudoprime_iff_padicValNat_two_eq` shows
that the rank of appearance of the exact power $p^k$ of each prime $p \mid N$ equals the rank
$\rho(p)$ of $p$, and that $N$ is a strong Lucas pseudoprime exactly when the $2$-adic valuations
$\nu_2(\rho(p))$ agree for all primes $p \mid N$.

The proof first shows that $m \mid U_n$ if and only if $\rho(m) \mid n$ whenever $m$ is coprime
to $Q$ and divides some $U_r$ with $r > 0$, by periodicity of $U$ modulo $m$. From the identity
$U_{j+k} = U_{k+1} U_j + U_k (U_{j+1} - P U_j)$ it follows that $U_{ar} = U_r S$ with
$S \equiv a U_{r+1}^{a-1} \pmod p$ when $p \mid U_r$; since $p$ does not divide
$N - (D/N)$, this gives $\rho(p^k) = \rho(p)$. Then $p^k \mid V_n$ if and only if
$\rho(p) \mid 2n$ and $\rho(p) \nmid n$, by $U_{2n} = U_n V_n$ and
$V_n^2 = D U_n^2 + 4Q^n$, and the characterization follows prime by prime from
$N - (D/N) = 2^s d$ with $d$ odd. The proof uses neither the nondegeneracy of $(P, Q)$ nor the
coprimality of $N$ and $P$.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.14.
-/

namespace MetaMathlibExt

/-- The shift identity $U_{j+k} = U_{k+1} U_j + U_k (U_{j+1} - P U_j)$. -/
private theorem lucasU_add_eq (L : LucasSequenceParams) (k j : ℕ) :
    lucasU L (j + k) =
      lucasU L (k + 1) * lucasU L j + lucasU L k * (lucasU L (j + 1) - L.p * lucasU L j) := by
  induction k generalizing j with
  | zero => simp [lucasU]
  | succ k ih =>
    rw [show j + (k + 1) = j + 1 + k by omega, ih (j + 1), lucasU_add_two L j,
      lucasU_add_two L k]
    ring

/-- If $m$ is coprime to $Q$ and divides some $U_r$ with $r > 0$, then $m \mid U_n$ exactly when
the rank of appearance of $m$ divides $n$. -/
private theorem dvd_lucasU_iff_rank_dvd (L : LucasSequenceParams) {m : ℕ}
    (hQ : IsCoprime (m : ℤ) L.q) (h : ∃ r, 0 < r ∧ (m : ℤ) ∣ lucasU L r) (n : ℕ) :
    (m : ℤ) ∣ lucasU L n ↔ lucasRankOfAppearance L m ∣ n := by
  obtain ⟨hr, hUr⟩ := lucasRankOfAppearance_spec L h
  set r := lucasRankOfAppearance L m
  have hQunit : IsUnit (L.q : ZMod m) := (ZMod.isUnit_intCast_iff_isCoprime _ _).2 hQ
  have hunit : IsUnit (lucasU L (r + 1) : ZMod m) := by
    have hzero : (lucasU L r : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hUr
    have hc := congrArg (fun z : ℤ => (z : ZMod m)) (lucasU_cassini L r)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, hzero, zero_mul, sub_zero] at hc
    rw [← isUnit_pow_succ_iff (n := 1), hc]
    exact hQunit.pow r
  have hperiod : Function.Periodic (fun i => (m : ℤ) ∣ lucasU L i) r := by
    intro i
    have hs := (ZMod.intCast_eq_intCast_iff _ _ m).2
      (lucas_recurrence_add_modEq_of_dvd_lucasU L (lucasU L) (lucasU_add_two L)
        r m hUr (Int.isCoprime_iff_gcd_eq_one.mp hQ) i)
    simp only [Int.cast_mul] at hs
    apply propext
    change (m : ℤ) ∣ lucasU L (i + r) ↔ (m : ℤ) ∣ lucasU L i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hs, hunit.mul_right_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmod : (m : ℤ) ∣ lucasU L n ↔ (m : ℤ) ∣ lucasU L (n % r) :=
    iff_of_eq (hperiod.map_mod_nat n).symm
  rw [hmod, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hdvd
    by_contra hne
    exact Nat.not_le_of_lt (Nat.mod_lt _ hr)
      (lucasRankOfAppearance_le_of_dvd L (Nat.pos_of_ne_zero hne) hdvd)
  · intro h0
    rw [h0]
    simp [lucasU]

/-- If a prime $p \nmid Q$ divides $U_r$ and $p \nmid a$, then every power of $p$ dividing
$U_{ar}$ divides $U_r$. -/
private theorem pow_dvd_lucasU_of_pow_dvd_lucasU_mul (L : LucasSequenceParams) {p : ℕ}
    (hp : p.Prime) (hpQ : IsCoprime (p : ℤ) L.q) {r : ℕ} (hpr : (p : ℤ) ∣ lucasU L r)
    {a k : ℕ} (hpa : ¬ p ∣ a) (hk : (p : ℤ) ^ k ∣ lucasU L (a * r)) :
    (p : ℤ) ^ k ∣ lucasU L r := by
  have := Fact.mk hp
  have hzero : (lucasU L r : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hpr
  have hshift (j : ℕ) : (lucasU L (j + r) : ZMod p) = lucasU L (r + 1) * lucasU L j := by
    rw [lucasU_add_eq L r j]
    push_cast
    rw [hzero]
    ring
  have hone (b : ℕ) : (lucasU L (b * r + 1) : ZMod p) = (lucasU L (r + 1) : ZMod p) ^ b := by
    induction b with
    | zero => simp [lucasU]
    | succ b ih =>
      rw [show (b + 1) * r + 1 = (b * r + 1) + r by ring, hshift, ih]
      ring
  have hfac (b : ℕ) : ∃ S : ℤ, lucasU L ((b + 1) * r) = lucasU L r * S ∧
      (S : ZMod p) = ((b + 1 : ℕ) : ZMod p) * (lucasU L (r + 1) : ZMod p) ^ b := by
    induction b with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ b ih =>
      obtain ⟨S, hS, hSp⟩ := ih
      refine ⟨lucasU L (r + 1) * S + lucasU L ((b + 1) * r + 1) - L.p * lucasU L r * S, ?_, ?_⟩
      · rw [show (b + 1 + 1) * r = (b + 1) * r + r by ring, lucasU_add_eq L r ((b + 1) * r), hS]
        ring
      · push_cast
        rw [hSp, hone (b + 1), hzero]
        push_cast
        ring
  have hunit : (lucasU L (r + 1) : ZMod p) ≠ 0 := by
    intro h0
    have hc : (lucasU L (r + 1) : ZMod p) ^ 2 - (lucasU L r : ZMod p) * lucasU L (r + 2) =
        (L.q : ZMod p) ^ r := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) (lucasU_cassini L r)
    rw [h0, hzero] at hc
    have hq0 : (L.q : ZMod p) ^ r = 0 := by rw [← hc]; ring
    exact (((ZMod.isUnit_intCast_iff_isCoprime _ _).2 hpQ).pow r).ne_zero hq0
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hpa (dvd_zero p))
  obtain ⟨S, hS, hSp⟩ := hfac b
  have hSnd : ¬ (p : ℤ) ∣ S := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hSp]
    refine mul_ne_zero ?_ (pow_ne_zero _ hunit)
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hcop : IsCoprime ((p : ℤ) ^ k) S :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).2 hSnd).pow_left
  rw [hS] at hk
  exact hcop.dvd_of_dvd_mul_right hk

/-- A nonzero natural number $N$ divides an integer $x$ exactly when the exact power of each prime
factor of $N$ divides $x$. -/
private theorem natCast_dvd_iff_forall_primeFactors {N : ℕ} (hN : N ≠ 0) (x : ℤ) :
    (N : ℤ) ∣ x ↔ ∀ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℤ) ∣ x := by
  refine ⟨fun h p _ => (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd N p)).trans h, fun h => ?_⟩
  have hprod : (N : ℤ) = ∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℤ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  rw [hprod]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) h
  exact Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq))

/-- If $r \mid 2^s d$ with $d$ odd, then $r \mid 2^a d$ exactly when $\nu_2(r) \le a$. -/
private theorem dvd_two_pow_mul_iff {r s d : ℕ} (hd : Odd d) (hr : r ∣ 2 ^ s * d) (a : ℕ) :
    r ∣ 2 ^ a * d ↔ padicValNat 2 r ≤ a := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Nat.mul_ne_zero (pow_ne_zero s two_ne_zero) hd.pos.ne') (zero_dvd_iff.mp hr)
  constructor
  · intro h
    have h2 : 2 ^ padicValNat 2 r ∣ r := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hr0).2 le_rfl
    have h2a : 2 ^ padicValNat 2 r ∣ 2 ^ a :=
      (hd.coprime_two_right.symm.pow_left _).dvd_of_dvd_mul_right (h2.trans h)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2a
  · intro h
    have ho : ¬ 2 ∣ Nat.divMaxPow r 2 := Nat.not_dvd_divMaxPow (by norm_num) hr0
    have hod : Nat.divMaxPow r 2 ∣ d := by
      have hcop : Nat.Coprime (Nat.divMaxPow r 2) (2 ^ s) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ho).symm.pow_right s
      refine hcop.dvd_of_dvd_mul_left ?_
      exact (Dvd.intro _ (Nat.divMaxPow_mul_pow_padicValNat 2 r)).trans hr
    rw [← Nat.divMaxPow_mul_pow_padicValNat 2 r, mul_comm]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 h) hod

/-- Let $p$ be an odd prime coprime to $Q$, let $k \ge 1$, and let $M > 0$ with $p \nmid M$ and
$p^k \mid U_M$. Then $\rho(p^k) = \rho(p)$, $p^k \mid U_n$ exactly when $\rho(p) \mid n$, and
$p^k \mid V_n$ exactly when $\rho(p) \mid 2n$ and $\rho(p) \nmid n$. -/
private theorem prime_pow_dvd_lucas_iff (L : LucasSequenceParams) {p k M : ℕ} (hp : p.Prime)
    (hpodd : Odd p) (hpQ : IsCoprime (p : ℤ) L.q) (hk : k ≠ 0) (hM : 0 < M) (hpM : ¬ p ∣ M)
    (hUM : ((p ^ k : ℕ) : ℤ) ∣ lucasU L M) :
    lucasRankOfAppearance L (p ^ k) = lucasRankOfAppearance L p ∧
      (∀ n, ((p ^ k : ℕ) : ℤ) ∣ lucasU L n ↔ lucasRankOfAppearance L p ∣ n) ∧
      (∀ n, ((p ^ k : ℕ) : ℤ) ∣ lucasV L n ↔
        lucasRankOfAppearance L p ∣ 2 * n ∧ ¬ lucasRankOfAppearance L p ∣ n) := by
  have hpk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact dvd_pow_self _ hk
  have hpkQ : IsCoprime ((p ^ k : ℕ) : ℤ) L.q := by
    rw [Nat.cast_pow]
    exact hpQ.pow_left
  have hAk := dvd_lucasU_iff_rank_dvd L hpkQ ⟨M, hM, hUM⟩
  have hA1 := dvd_lucasU_iff_rank_dvd L hpQ ⟨M, hM, hpk.trans hUM⟩
  set R := lucasRankOfAppearance L (p ^ k)
  set r := lucasRankOfAppearance L p
  have hRM : R ∣ M := (hAk M).1 hUM
  have hrR : r ∣ R := (hA1 R).1 (hpk.trans ((hAk R).2 dvd_rfl))
  obtain ⟨a, ha⟩ := hrR
  have hpa : ¬ p ∣ a := fun h => hpM (h.trans ((Dvd.intro_left r ha.symm).trans hRM))
  have hRr : R = r := by
    refine Nat.dvd_antisymm ((hAk r).1 ?_) ⟨a, ha⟩
    have h := (hAk R).2 dvd_rfl
    rw [ha, mul_comm, Nat.cast_pow] at h
    rw [Nat.cast_pow]
    exact pow_dvd_lucasU_of_pow_dvd_lucasU_mul L hp hpQ ((hA1 r).2 dvd_rfl) hpa h
  have hU (n : ℕ) : ((p ^ k : ℕ) : ℤ) ∣ lucasU L n ↔ r ∣ n := by rw [hAk n, hRr]
  refine ⟨hRr, hU, fun n => ⟨fun h => ⟨?_, fun hrn => ?_⟩, fun ⟨h2, hn⟩ => ?_⟩⟩
  · rw [← hU, lucasU_two_mul_eq_lucasU_mul_lucasV]
    exact dvd_mul_of_dvd_right h _
  · have hUn : (p : ℤ) ∣ lucasU L n := (hA1 n).2 hrn
    have hVn : (p : ℤ) ∣ lucasV L n := hpk.trans h
    have h4 : (p : ℤ) ∣ 2 ^ 2 * L.q ^ n := by
      have hsq : 2 ^ 2 * L.q ^ n =
          lucasV L n ^ 2 - (L.p ^ 2 - 4 * L.q) * lucasU L n ^ 2 := by
        linear_combination -(lucasV_sq_eq L n)
      rw [hsq]
      exact dvd_sub (dvd_pow hVn two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hUn two_ne_zero) _)
    have hcop : IsCoprime (p : ℤ) (2 ^ 2 * L.q ^ n) :=
      ((show Odd (p : ℤ) by exact_mod_cast hpodd).isCoprime_two.pow_right).mul_right hpQ.pow_right
    have hunit := hcop.isUnit_of_dvd' dvd_rfl h4
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hunit
    exact hp.one_lt.ne' hunit
  · have hnd : ¬ (p : ℤ) ∣ lucasU L n := fun h => hn ((hA1 n).1 h)
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (lucasU L n) := by
      rw [Nat.cast_pow]
      exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).2 hnd).pow_left
    have h2n := (hU (2 * n)).2 h2
    rw [lucasU_two_mul_eq_lucasU_mul_lucasV] at h2n
    exact hcop.dvd_of_dvd_mul_left h2n

-- The proof uses neither the nondegeneracy of `(P, Q)` nor the coprimality of `N` and `P`; both
-- hypotheses are kept from the source's statement.
/-- **Strong Lucas pseudoprimes via the $2$-adic valuation of ranks.** Let $P, Q$ be integers
such that the Lucas pair $(P, Q)$ is nondegenerate, let $D = P^2 - 4Q$, and let $\rho(m)$ be the
rank of appearance of $m$ in the Lucas sequence $U(P, Q)$. Let $N$ be a Lucas pseudoprime with
parameters $P, Q$ such that $\gcd(N, PQD) = 1$. Then $\rho(p^k) = \rho(p)$ for every prime $p$
dividing $N$, where $p^k$ is the exact power of $p$ dividing $N$; and $N$ is a strong Lucas
pseudoprime with parameters $P, Q$ if and only if the $2$-adic valuations $\nu_2(\rho(p))$ are
equal for all primes $p$ dividing $N$.

The source prints $\rho(p_i^{k_i}) = p_i$, which is false: for $(P, Q) = (1, -1)$ and
$N = 323 = 17 \cdot 19$ one has $\rho(17) = 9$ and $\rho(19) = 18$. The statement uses
$\rho(p_i)$, as in Theorems 3.16 and 3.17.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.14 (`integers-2025-A107-thm-3-14`). -/
public theorem isStrongLucasPseudoprime_iff_padicValNat_two_eq
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (N : ℕ)
    (hN : IsLucasPseudoprime L N)
    (hgcd : Int.gcd N (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1) :
    (∀ p ∈ N.primeFactors,
      lucasRankOfAppearance L (p ^ N.factorization p) = lucasRankOfAppearance L p) ∧
    (IsStrongLucasPseudoprime L N ↔ ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      padicValNat 2 (lucasRankOfAppearance L p) = padicValNat 2 (lucasRankOfAppearance L q)) := by
  have _ := hL
  obtain ⟨hNodd, hN1, hNprime, hQD, hU⟩ := hN
  have hN0 : N ≠ 0 := by omega
  have hNQ : IsCoprime (N : ℤ) L.q :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).of_mul_right_left.of_mul_right_right
  have hD : Int.gcd (L.p ^ 2 - 4 * L.q) N = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hQD).of_mul_right_right.symm
  set M := lucasPseudoprimeIndex L N with hMdef
  have hj := jacobiSym.eq_one_or_neg_one hD
  have hMZ : (M : ℤ) = N - jacobiSym (L.p ^ 2 - 4 * L.q) N := by
    rw [hMdef, lucasPseudoprimeIndex]
    exact Int.toNat_of_nonneg (by rcases hj with h | h <;> rw [h] <;> omega)
  have hMpos : 0 < M := by
    have : (0 : ℤ) < M := by rcases hj with h | h <;> rw [hMZ, h] <;> omega
    exact_mod_cast this
  -- Each prime factor of `N` is odd, prime to `Q`, and does not divide `M = N - (D/N)`.
  have hfacts (p : ℕ) (hp : p ∈ N.primeFactors) :
      lucasRankOfAppearance L (p ^ N.factorization p) = lucasRankOfAppearance L p ∧
        (∀ n, ((p ^ N.factorization p : ℕ) : ℤ) ∣ lucasU L n ↔
          lucasRankOfAppearance L p ∣ n) ∧
        (∀ n, ((p ^ N.factorization p : ℕ) : ℤ) ∣ lucasV L n ↔
          lucasRankOfAppearance L p ∣ 2 * n ∧ ¬ lucasRankOfAppearance L p ∣ n) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN := Nat.dvd_of_mem_primeFactors hp
    have hpNZ : (p : ℤ) ∣ N := Int.natCast_dvd_natCast.mpr hpN
    refine prime_pow_dvd_lucas_iff L hpp (hNodd.of_dvd_nat hpN)
      (hNQ.of_isCoprime_of_dvd_left hpNZ) (hpp.factorization_pos_of_dvd hN0 hpN).ne' hMpos
      (fun hpM => ?_) ((Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd N p)).trans hU)
    have hpj : (p : ℤ) ∣ jacobiSym (L.p ^ 2 - 4 * L.q) N := by
      have h := dvd_sub hpNZ (Int.natCast_dvd_natCast.mpr hpM)
      rwa [hMZ, sub_sub_cancel] at h
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hj with h | h <;> rw [h] at hpj
      · exact hpj
      · exact dvd_neg.mp hpj
    exact hpp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp1))
  have hrM (p : ℕ) (hp : p ∈ N.primeFactors) : lucasRankOfAppearance L p ∣ M :=
    ((hfacts p hp).2.1 M).1 ((Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd N p)).trans hU)
  refine ⟨fun p hp => (hfacts p hp).1, ⟨?_, fun hall => ?_⟩⟩
  · rintro ⟨-, -, -, -, s, d, hd, hMsd, hcase⟩
    rw [← hMdef] at hMsd
    -- All the valuations equal one value `e`.
    suffices h : ∃ e, ∀ p ∈ N.primeFactors, padicValNat 2 (lucasRankOfAppearance L p) = e by
      obtain ⟨e, he⟩ := h
      intro p hp q hq
      rw [he p hp, he q hq]
    rcases hcase with hUd | ⟨t, -, hVt⟩
    · refine ⟨0, fun p hp => ?_⟩
      have h := ((hfacts p hp).2.1 d).1 ((natCast_dvd_iff_forall_primeFactors hN0 _).1 hUd p hp)
      rw [← one_mul d, ← pow_zero 2] at h
      exact Nat.le_zero.mp ((dvd_two_pow_mul_iff hd (hMsd ▸ hrM p hp) 0).1 h)
    · refine ⟨t + 1, fun p hp => ?_⟩
      obtain ⟨h2, hn⟩ :=
        ((hfacts p hp).2.2 _).1 ((natCast_dvd_iff_forall_primeFactors hN0 _).1 hVt p hp)
      rw [show 2 * (2 ^ t * d) = 2 ^ (t + 1) * d by ring] at h2
      have hle := (dvd_two_pow_mul_iff hd (hMsd ▸ hrM p hp) (t + 1)).1 h2
      have hnle := (dvd_two_pow_mul_iff hd (hMsd ▸ hrM p hp) t).not.1 hn
      omega
  · refine ⟨hNodd, hN1, hNprime, hQD, ?_⟩
    obtain ⟨s, d, hd, hMsd⟩ := Nat.exists_eq_two_pow_mul_odd hMpos.ne'
    obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hN1
    have hdiv (p : ℕ) (hp : p ∈ N.primeFactors) : lucasRankOfAppearance L p ∣ 2 ^ s * d :=
      hMsd ▸ hrM p hp
    have hes : padicValNat 2 (lucasRankOfAppearance L p₀) ≤ s :=
      (dvd_two_pow_mul_iff hd (hdiv p₀ hp₀) s).1 (hdiv p₀ hp₀)
    refine ⟨s, d, hd, hMsd, ?_⟩
    rcases Nat.eq_zero_or_pos (padicValNat 2 (lucasRankOfAppearance L p₀)) with he | he
    · refine Or.inl ((natCast_dvd_iff_forall_primeFactors hN0 _).2 fun p hp => ?_)
      refine ((hfacts p hp).2.1 d).2 ?_
      have h := (dvd_two_pow_mul_iff hd (hdiv p hp) 0).2 (by rw [hall p hp p₀ hp₀, he])
      rwa [pow_zero, one_mul] at h
    · refine Or.inr ⟨padicValNat 2 (lucasRankOfAppearance L p₀) - 1, by omega,
        (natCast_dvd_iff_forall_primeFactors hN0 _).2 fun p hp => ?_⟩
      refine ((hfacts p hp).2.2 _).2 ⟨?_, ?_⟩
      · rw [show 2 * (2 ^ (padicValNat 2 (lucasRankOfAppearance L p₀) - 1) * d) =
            2 ^ (padicValNat 2 (lucasRankOfAppearance L p₀) - 1 + 1) * d by ring]
        exact (dvd_two_pow_mul_iff hd (hdiv p hp) _).2 (by rw [hall p hp p₀ hp₀]; omega)
      · rw [dvd_two_pow_mul_iff hd (hdiv p hp), hall p hp p₀ hp₀]
        omega

end MetaMathlibExt
