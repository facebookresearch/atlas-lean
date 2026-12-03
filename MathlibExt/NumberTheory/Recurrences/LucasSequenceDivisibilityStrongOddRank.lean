/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift

/-! # Lucas pseudoprimes of odd rank

For a nondegenerate Lucas pair $(P, Q)$ with $Q \ne 0$, an odd composite Lucas pseudoprime $N$
with $\gcd(N, Q(P^2 - 4Q)) = 1$ and odd rank of appearance is a strong Lucas pseudoprime.
The proof uses Cassini's identity and the shift congruence to show directly that $N$ divides
$U_d$ at the odd part $d$ of the Lucas pseudoprime index. The statement retains the source's
nondegeneracy hypothesis; the direct proof does not need it.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, pp. 1–32. Section 2 (rank of appearance),
  Proposition 2.3 (ii) (Cassini's identity, p. 3), Lemma 2.5 (shift congruence, pp. 4–5),
  Definition 3.10 (pp. 7–8), and Corollary 3.15 (p. 8).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Rank of appearance in a Lucas sequence.** Let $U = U(P, Q)$ be the Lucas sequence with
integer parameters $P$ and $Q \ne 0$. The rank of appearance $\rho(m)$ of a natural number $m$ in
$U$ is the least positive integer $r$ with $m \mid U_r$; when no positive $r$ has $m \mid U_r$,
$\rho(m) = 0$.

When $m \ge 1$ and $\gcd(m, Q) = 1$, such an $r$ always exists (the source defines $\rho(m)$ only
in this case); it can also exist when $\gcd(m, Q) \ne 1$. For $m = 0$ it need not exist even when
$\gcd(0, Q) = |Q| = 1$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Section 2. -/
public noncomputable def lucasRankOfAppearance (L : LucasSequenceParams) (m : ℕ) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ (m : ℤ) ∣ lucasU L r}

/-- **Rank of appearance is at most any positive index of divisibility.** Let $P, Q$ be integers
with $Q \neq 0$, let $U = U(P, Q)$ be the Lucas sequence, and write $\rho(m)$ for the rank of
appearance of a natural number $m$ in $U$. If $r > 0$ and $m \mid U_r$, then $\rho(m) \le r$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Section 2 (definition of `ρ` as a least index). -/
public theorem lucasRankOfAppearance_le_of_dvd (L : LucasSequenceParams) {m r : ℕ}
    (hr : 0 < r) (hm : (m : ℤ) ∣ lucasU L r) : lucasRankOfAppearance L m ≤ r :=
  Nat.sInf_le ⟨hr, hm⟩

/-- **The rank of appearance in a Lucas sequence is attained.** Let $U = U(P, Q)$ be a Lucas
sequence and $m$ a natural number. If $m \mid U_r$ for some positive integer $r$, then the rank of
appearance $\rho(m)$ of $m$ in $U$ is positive and $m \mid U_{\rho(m)}$.

Together with the bound $\rho(m) \le r$ for every positive $r$ with $m \mid U_r$, this makes
$\rho(m)$ the least such index.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Section 2 (definition of `ρ` as a least index). -/
public theorem lucasRankOfAppearance_spec (L : LucasSequenceParams) {m : ℕ}
    (h : ∃ r, 0 < r ∧ (m : ℤ) ∣ lucasU L r) :
    0 < lucasRankOfAppearance L m ∧ (m : ℤ) ∣ lucasU L (lucasRankOfAppearance L m) :=
  Nat.sInf_mem (s := .ofPred _) h

/-- **Rank of appearance of $1$.** For all integers $P, Q$ with $Q \neq 0$, the rank of
appearance of $1$ in the Lucas sequence $U(P, Q)$ is $1$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Section 2 (definition of `ρ`). -/
public theorem lucasRankOfAppearance_one (L : LucasSequenceParams) :
    lucasRankOfAppearance L 1 = 1 := by
  have hmem : (1 : ℕ) ∈ {r : ℕ | 0 < r ∧ ((1 : ℕ) : ℤ) ∣ lucasU L r} :=
    ⟨Nat.one_pos, by simp⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

/-- **Strong Lucas pseudoprimes.** Let $P, Q$ be integers with $Q \neq 0$, let $U_n$ and $V_n$ be
the Lucas sequences of $(P, Q)$ and let $D = P^2 - 4Q$. A natural number $N$ is a strong Lucas
pseudoprime with parameters $P, Q$ if $N$ is odd and composite, $\gcd(N, QD) = 1$, and, writing
$N - (D/N) = 2^s d$ with $d$ odd, where $(D/N)$ is the Jacobi symbol, either $N \mid U_d$ or
$N \mid V_{2^r d}$ for some $r$ with $0 \le r < s$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Definition 3.10. -/
public def IsStrongLucasPseudoprime (L : LucasSequenceParams) (N : ℕ) : Prop :=
  Odd N ∧ 1 < N ∧ ¬ N.Prime ∧ Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1 ∧
    ∃ s d : ℕ, Odd d ∧ lucasPseudoprimeIndex L N = 2 ^ s * d ∧
      ((N : ℤ) ∣ lucasU L d ∨ ∃ r < s, (N : ℤ) ∣ lucasV L (2 ^ r * d))

/-- **$9$ is a strong Lucas pseudoprime for $(P, Q) = (1, 5)$.** The number $9$ is a strong
Lucas pseudoprime with parameters $P = 1$ and $Q = 5$.

Here $D = P^2 - 4Q = -19$, the Jacobi symbol $(D/9)$ is $1$, $9 - (D/9) = 8 = 2^3 \cdot 1$, and
$9$ divides $V_2 = -9$, where $V_n$ is the companion Lucas sequence of $(1, 5)$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Definition 3.10 (example). -/
public theorem isStrongLucasPseudoprime_one_five_nine :
    IsStrongLucasPseudoprime ⟨1, 5, by decide⟩ 9 := by
  have hj : jacobiSym ((1 : ℤ) ^ 2 - 4 * 5) 9 = 1 := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, 3, 1, odd_one, ?_,
    Or.inr ⟨1, by norm_num, by decide⟩⟩
  simp only [lucasPseudoprimeIndex, hj]
  decide

/-- **Lucas pseudoprimes of odd rank are strong.** Let $P, Q$ be integers such that the Lucas
pair $(P, Q)$ is nondegenerate, and let $\rho(N)$ be the rank of appearance of $N$ in the Lucas
sequence $U(P, Q)$. If $N$ is a Lucas pseudoprime with parameters $P, Q$ and $\rho(N)$ is odd,
then $N$ is a strong Lucas pseudoprime with parameters $P, Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Corollary 3.15 (`integers-2025-A107-cor-3-15`). -/
public theorem isStrongLucasPseudoprime_of_odd_lucasRankOfAppearance
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (N : ℕ)
    (hN : IsLucasPseudoprime L N)
    (hodd : Odd (lucasRankOfAppearance L N)) : IsStrongLucasPseudoprime L N := by
  have _ := hL
  obtain ⟨hNodd, hNgt, hNprime, hQD, hU⟩ := hN
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hQD
  have hQ := hcop.of_mul_right_left
  have hD := Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_right_right.symm
  have hidx : 0 < lucasPseudoprimeIndex L N := by
    rcases jacobiSym.eq_one_or_neg_one hD with hj | hj <;>
      simp only [lucasPseudoprimeIndex, hj] <;> omega
  let r := lucasRankOfAppearance L N
  have ⟨hr, hUr⟩ : 0 < r ∧ (N : ℤ) ∣ lucasU L r :=
    lucasRankOfAppearance_spec L ⟨_, hidx, hU⟩
  have hQunit : IsUnit (L.q : ZMod N) := (ZMod.isUnit_intCast_iff_isCoprime _ _).2 hQ
  -- Cassini makes the multiplier in the shift congruence a unit, even for composite N.
  have hunit : IsUnit (lucasU L (r + 1) : ZMod N) := by
    have hzero : (lucasU L r : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hUr
    have hc := congrArg (fun z : ℤ => (z : ZMod N)) (lucasU_cassini L r)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, hzero, zero_mul, sub_zero] at hc
    rw [← isUnit_pow_succ_iff (n := 1), hc]
    exact hQunit.pow r
  have hperiod : Function.Periodic (fun i => (N : ℤ) ∣ lucasU L i) r := by
    intro i
    have hs := (ZMod.intCast_eq_intCast_iff _ _ N).2
      (lucas_recurrence_add_modEq_of_dvd_lucasU L (lucasU L) (lucasU_add_two L)
        r N hUr (Int.isCoprime_iff_gcd_eq_one.mp hQ) i)
    simp only [Int.cast_mul] at hs
    apply propext
    change (N : ℤ) ∣ lucasU L (i + r) ↔ (N : ℤ) ∣ lucasU L i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hs, hunit.mul_right_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- A positive remainder would give a smaller positive zero than the rank.
  have hdvd : r ∣ lucasPseudoprimeIndex L N := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hne
    have hrem : (N : ℤ) ∣ lucasU L (lucasPseudoprimeIndex L N % r) :=
      (hperiod.map_mod_nat _).symm ▸ hU
    exact (Nat.not_le_of_lt (Nat.mod_lt _ hr))
      (lucasRankOfAppearance_le_of_dvd L (Nat.pos_of_ne_zero hne) hrem)
  obtain ⟨s, d, hd, hsd⟩ := Nat.exists_eq_two_pow_mul_odd hidx.ne'
  rw [hsd] at hdvd
  have hrd : r ∣ d := (hodd.coprime_two_right.pow_right s).dvd_of_dvd_mul_left hdvd
  refine ⟨hNodd, hNgt, hNprime, hQD, s, d, hd, hsd, Or.inl ?_⟩
  have hmod := hperiod.map_mod_nat d
  rw [Nat.mod_eq_zero_of_dvd hrd] at hmod
  exact hmod ▸ (show (N : ℤ) ∣ lucasU L 0 by simp [lucasU])

end

end MetaMathlibExt
