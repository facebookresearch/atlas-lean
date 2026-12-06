/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsStrongLucasPseudoprimeIffPadicValNatTwoEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for strong Lucas pseudoprimes via the $2$-adic valuation of ranks

For $(P, Q) = (1, -4)$, with $D = 17$, the theorem is applied to two Lucas pseudoprimes with a
square factor:

* $63 = 3^2 \cdot 7$, with $\rho(3) = 4$ and $\rho(7) = 8$: the rank of $9$ is $4$, and since
  $\nu_2(4) = 2 \ne 3 = \nu_2(8)$, $63$ is not a strong Lucas pseudoprime;
* $1127 = 7^2 \cdot 23$, with $\rho(7) = 8$ and $\rho(23) = 24$: the rank of $49$ is $8$, and since
  $\nu_2(8) = \nu_2(24) = 3$, $1127$ is a strong Lucas pseudoprime.
-/

namespace MathlibExtTest.NumberTheory.Recurrences

namespace LucasSequenceDivisibilityIsStrongLucasPseudoprimeIffPadicValNatTwoEq

open MetaMathlibExt

/-- A pair with $P \ne 0$, $Q \ne 0$ and $P^2 - 4Q > 0$ is nondegenerate: if $\alpha / \beta$ has
absolute value $1$, then $\alpha$ has real part $P / 2$, which forces $P^2 - 4Q \le 0$. -/
private theorem isNondegenerateLucasPair_of_discr_pos {P Q : ℤ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hD : 0 < P ^ 2 - 4 * Q) : IsNondegenerateLucasPair P Q := by
  refine ⟨hQ, fun α β hsum hprod hfin => ?_⟩
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hβ : β ≠ 0 := by
    rintro rfl
    exact hQ (by exact_mod_cast (mul_zero α ▸ hprod).symm)
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)] at hnorm
  have hsq : Complex.normSq α = Complex.normSq β := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]
  have hb : β = P - α := by rw [← hsum]; ring
  rw [hb] at hsq hprod
  have hre := congrArg Complex.re hprod
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re] at hsq hre
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hD' : (0 : ℝ) < (P : ℝ) ^ 2 - 4 * Q := by exact_mod_cast hD
  have h2 : (P : ℝ) - 2 * α.re = 0 := by
    have h : (P : ℝ) * (P - 2 * α.re) = 0 := by linear_combination -hsq
    exact (mul_eq_zero.mp h).resolve_left hP'
  nlinarith [sq_nonneg α.im]

/-- The rank of appearance of `m` is `n` when `m` divides `U_n` and no `U_r` with `0 < r < n`. -/
private theorem lucasRankOfAppearance_eq (L : LucasSequenceParams) {m n : ℕ} (hn : 0 < n)
    (hm : (m : ℤ) ∣ lucasU L n) (hlt : ∀ r < n, 0 < r → ¬ (m : ℤ) ∣ lucasU L r) :
    lucasRankOfAppearance L m = n := by
  obtain ⟨hpos, hdvd⟩ := lucasRankOfAppearance_spec L ⟨n, hn, hm⟩
  refine le_antisymm (lucasRankOfAppearance_le_of_dvd L hn hm) ?_
  by_contra h
  exact hlt _ (by omega) hpos hdvd

/-- The Lucas sequence parameters $(P, Q) = (1, -4)$, with discriminant $D = 17$. -/
private def params : LucasSequenceParams := ⟨1, -4, by decide⟩

private theorem params_nondegenerate : IsNondegenerateLucasPair params.p params.q :=
  isNondegenerateLucasPair_of_discr_pos (by decide) (by decide) (by decide)

private theorem lucasPseudoprimeIndex_params (N : ℕ) (h : jacobiSym 17 N = -1) :
    lucasPseudoprimeIndex params N = N + 1 := by
  have hD : params.p ^ 2 - 4 * params.q = 17 := by decide
  simp only [lucasPseudoprimeIndex, hD, h]
  omega

private theorem rank_three : lucasRankOfAppearance params 3 = 4 :=
  lucasRankOfAppearance_eq params (by decide) (by decide) (by decide)

private theorem rank_seven : lucasRankOfAppearance params 7 = 8 :=
  lucasRankOfAppearance_eq params (by decide) (by decide) (by decide)

private theorem rank_twentyThree : lucasRankOfAppearance params 23 = 24 :=
  lucasRankOfAppearance_eq params (by decide) (by decide) (by decide)

private theorem isLucasPseudoprime_63 : IsLucasPseudoprime params 63 := by
  refine ⟨by decide, by norm_num, by norm_num, by decide, ?_⟩
  rw [lucasPseudoprimeIndex_params 63 (by norm_num)]
  decide +kernel

private theorem isLucasPseudoprime_1127 : IsLucasPseudoprime params 1127 := by
  refine ⟨by decide, by norm_num, by norm_num, by decide, ?_⟩
  rw [lucasPseudoprimeIndex_params 1127 (by norm_num)]
  decide +kernel

private theorem gcd_63 : Int.gcd 63 (params.p * params.q * (params.p ^ 2 - 4 * params.q)) = 1 := by
  decide

private theorem gcd_1127 :
    Int.gcd 1127 (params.p * params.q * (params.p ^ 2 - 4 * params.q)) = 1 := by
  decide

/-- The rank of appearance of $9 = 3^2$, the exact power of $3$ dividing $63$, is
$\rho(3) = 4$. -/
public theorem lucasRankOfAppearance_nine :
    lucasRankOfAppearance ⟨1, -4, by decide⟩ 9 = 4 := by
  change lucasRankOfAppearance params 9 = 4
  have h := (isStrongLucasPseudoprime_iff_padicValNat_two_eq params params_nondegenerate 63
    isLucasPseudoprime_63 gcd_63).1 3 (by simp [Nat.mem_primeFactors]; norm_num)
  have hf : Nat.factorization 63 3 = 2 := by
    rw [Nat.factorization_def _ (by norm_num)]
    exact multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  rwa [hf, rank_three] at h

/-- $63 = 3^2 \cdot 7$ is a Lucas pseudoprime for $(1, -4)$ that is not a strong Lucas
pseudoprime, since $\nu_2(\rho(3)) = \nu_2(4) = 2$ and $\nu_2(\rho(7)) = \nu_2(8) = 3$. -/
public theorem not_isStrongLucasPseudoprime_sixtyThree :
    ¬ IsStrongLucasPseudoprime ⟨1, -4, by decide⟩ 63 := by
  change ¬ IsStrongLucasPseudoprime params 63
  rw [(isStrongLucasPseudoprime_iff_padicValNat_two_eq params params_nondegenerate 63
    isLucasPseudoprime_63 gcd_63).2]
  intro h
  have h37 := h 3 (by simp [Nat.mem_primeFactors]; norm_num) 7
    (by simp [Nat.mem_primeFactors]; norm_num)
  rw [rank_three, rank_seven, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_eq_of_dvd_of_not_dvd (k := 2) (by norm_num) (by norm_num),
    multiplicity_eq_of_dvd_of_not_dvd (k := 3) (by norm_num) (by norm_num)] at h37
  omega

/-- The rank of appearance of $49 = 7^2$, the exact power of $7$ dividing $1127$, is
$\rho(7) = 8$. -/
public theorem lucasRankOfAppearance_fortyNine :
    lucasRankOfAppearance ⟨1, -4, by decide⟩ 49 = 8 := by
  change lucasRankOfAppearance params 49 = 8
  have h := (isStrongLucasPseudoprime_iff_padicValNat_two_eq params params_nondegenerate 1127
    isLucasPseudoprime_1127 gcd_1127).1 7 (by simp [Nat.mem_primeFactors]; norm_num)
  have hf : Nat.factorization 1127 7 = 2 := by
    rw [Nat.factorization_def _ (by norm_num)]
    exact multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  rwa [hf, rank_seven] at h

/-- $1127 = 7^2 \cdot 23$ is a strong Lucas pseudoprime for $(1, -4)$, since
$\nu_2(\rho(7)) = \nu_2(8) = 3 = \nu_2(24) = \nu_2(\rho(23))$. -/
public theorem isStrongLucasPseudoprime_eleven_twentySeven :
    IsStrongLucasPseudoprime ⟨1, -4, by decide⟩ 1127 := by
  change IsStrongLucasPseudoprime params 1127
  rw [(isStrongLucasPseudoprime_iff_padicValNat_two_eq params params_nondegenerate 1127
    isLucasPseudoprime_1127 gcd_1127).2]
  have hv (p : ℕ) (hp : p ∈ Nat.primeFactors 1127) :
      padicValNat 2 (lucasRankOfAppearance params p) = 3 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 7 ^ 2 * 23 := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp (hpp.dvd_of_dvd_pow h), rank_seven,
        Nat.padicValNat_def]
      exact multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp h, rank_twentyThree,
        Nat.padicValNat_def]
      exact multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  intro p hp q hq
  rw [hv p hp, hv q hq]

end LucasSequenceDivisibilityIsStrongLucasPseudoprimeIffPadicValNatTwoEq

end MathlibExtTest.NumberTheory.Recurrences
