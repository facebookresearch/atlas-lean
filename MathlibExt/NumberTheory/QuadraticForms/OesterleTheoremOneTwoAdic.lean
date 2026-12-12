/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleProductTable

/-!
# Oesterlé's 2-adic consequences of Théorème 1

Oesterlé's Théorème 1 gives a constant $C > 0$ with $\vartheta(d) \log d \le C\, h(-d)$ for every
fundamental discriminant $-d < 0$, where
$\vartheta(d) = \prod_{p \in P(d)} \left(1 - \lfloor 2\sqrt p \rfloor / (p + 1)\right)$ and
$P(d)$ is the set of primes dividing $d$ other than the largest one. By genus theory $P(d)$ has at
most $v_2(h(-d))$ elements, so a bound on $v_2(h(-d))$ bounds $\vartheta(d)$ below
(`MetaMathlibExt.OesterleTwoAdic.tableBound_le_prod_factor`), and Théorème 1 becomes a bound for
$\log d$ by a multiple of $h(-d)$.

This file takes Théorème 1's inequality at one discriminant $D$, with any real constant $C$, as a
hypothesis and proves:

- `MetaMathlibExt.OesterleTwoAdic.log_le_of_padicValNat_le`: $v_2(h(D)) \le k$ gives
  $\log |D| \le C\, h(D) / \mathrm{tableBound}(k)$;
- `MetaMathlibExt.oesterle_log_le_of_class_number_mod`: Oesterlé's four implications for
  $h(D)$ odd, $\equiv 2 \bmod 4$, $\equiv 4 \bmod 8$ and $\equiv 8 \bmod 16$;
- `MetaMathlibExt.oesterle_log_le_six_mul_sq`: Fowler's bound $\log |D| \le 6\, C\, h(D)^2$.

The product is written out as in `MetaMathlibExt.oesterle_product_lower_bound`.
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

namespace OesterleTwoAdic

/-- **Théorème 1 and a bound on the 2-adic valuation of the class number.** Let $D < 0$ be a
fundamental discriminant and $C$ a real number with
$$\vartheta(|D|) \log |D| \le C\, h(D), \qquad
  \vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$
where $P(|D|)$ is the set of primes dividing $|D|$ other than the largest one and $h(D)$ is the
Gauss class number (Oesterlé's Théorème 1 at $D$). If $v_2(h(D)) \le k$, then
$$\log |D| \le \mathrm{tableBound}(k)^{-1}\, C\, h(D).$$
Here $P(|D|)$ is `D.natAbs.primeFactors` with its largest element erased and $v_2(h(D))$ is
`padicValNat 2 (gaussClassNumber D)`.

The proof: $P(|D|)$ has at most $v_2(h(D)) \le k$ elements by genus theory
(`MetaMathlibExt.card_primeFactors_sub_one_le_padicValNat_gaussClassNumber`), so
$\vartheta(|D|) \ge \mathrm{tableBound}(k) > 0$ (`tableBound_le_prod_factor`), and
$\log |D| \ge 0$.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and the deduction on
pp. 310–311. -/
theorem log_le_of_padicValNat_le {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {C : ℝ}
    (hC : (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D)
    {k : ℕ} (hk : padicValNat 2 (gaussClassNumber D) ≤ k) :
    Real.log D.natAbs ≤ (tableBound k)⁻¹ * C * gaussClassNumber D := by
  set P := D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id) with hPdef
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hcard : P.card ≤ D.natAbs.primeFactors.card - 1 := by
    rcases D.natAbs.primeFactors.eq_empty_or_nonempty with h | h
    · simp [hPdef, h]
    · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ h id
      simp only [id] at heq
      rw [hPdef, heq, Finset.card_erase_of_mem hi]
  have hPk : P.card ≤ k :=
    (hcard.trans (card_primeFactors_sub_one_le_padicValNat_gaussClassNumber hD)).trans hk
  have htab := tableBound_le_prod_factor P hPprime hPk
  have hpos := tableBound_pos k
  have hlog : 0 ≤ Real.log D.natAbs := Real.log_natCast_nonneg _
  have h1 : tableBound k * Real.log D.natAbs ≤ C * gaussClassNumber D :=
    (mul_le_mul_of_nonneg_right htab hlog).trans hC
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hpos]
  linarith

/-- **Oesterlé's 2-adic consequences, in general.** Let $D < 0$ be a fundamental discriminant and
$C$ a real number with $\vartheta(|D|) \log |D| \le C\, h(D)$ (Oesterlé's Théorème 1 at $D$, as in
`log_le_of_padicValNat_le`). If $h(D) \equiv 2^k \pmod{2^{k+1}}$, that is $v_2(h(D)) = k$, then
$$\log |D| \le \mathrm{tableBound}(k)^{-1}\, C\, h(D).$$
For $k = 0, 1, 2, 3$ the constants are $1, 4, 12, 36$
(`MetaMathlibExt.oesterle_log_le_of_class_number_mod`), and $6 \cdot 2^k$ for $k \ge 4$.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, which lists the cases
$k \le 3$ and ends with « etc... ». -/
theorem log_le_of_mod_two_pow {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {C : ℝ}
    (hC : (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D)
    {k : ℕ} (hk : gaussClassNumber D % 2 ^ (k + 1) = 2 ^ k) :
    Real.log D.natAbs ≤ (tableBound k)⁻¹ * C * gaussClassNumber D := by
  apply log_le_of_padicValNat_le hD hC
  by_contra hlt
  have hdvd : 2 ^ (k + 1) ∣ gaussClassNumber D := by
    have hv : 2 ^ padicValNat 2 (gaussClassNumber D) ∣ gaussClassNumber D := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    exact (pow_dvd_pow 2 (not_le.1 hlt)).trans hv
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hk
  exact pow_ne_zero k two_ne_zero hk.symm

end OesterleTwoAdic

open OesterleTwoAdic in
/-- **Oesterlé's 2-adic consequences of Théorème 1.** Let $D < 0$ be a fundamental discriminant,
let $P(|D|)$ be the set of primes dividing $|D|$ other than the largest one, let $h(D)$ be the
Gauss class number, and let $C$ be a real number with
$$\vartheta(|D|) \log |D| \le C\, h(D), \qquad
  \vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)$$
(Oesterlé's Théorème 1 at $D$). Then, with the same constant $C$,
- $h(D)$ odd $\Rightarrow \log |D| \le C\, h(D)$;
- $h(D) \equiv 2 \pmod 4 \Rightarrow \log |D| \le 4C\, h(D)$;
- $h(D) \equiv 4 \pmod 8 \Rightarrow \log |D| \le 12C\, h(D)$;
- $h(D) \equiv 8 \pmod{16} \Rightarrow \log |D| \le 36C\, h(D)$.

The proof: by genus theory $P(|D|)$ has at most $v_2(h(D))$ elements, and the factors of
$\vartheta$ are $\tfrac13, \tfrac14, \tfrac13, \tfrac38$ at $p = 2, 3, 5, 7$ and at least
$\tfrac12$ at every other prime (`OesterleTwoAdic.log_le_of_mod_two_pow`).

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and the four
implications on pp. 310–311. -/
theorem oesterle_log_le_of_class_number_mod {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {C : ℝ}
    (hC : (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D) :
    (gaussClassNumber D % 2 = 1 → Real.log D.natAbs ≤ C * gaussClassNumber D) ∧
      (gaussClassNumber D % 4 = 2 → Real.log D.natAbs ≤ 4 * C * gaussClassNumber D) ∧
      (gaussClassNumber D % 8 = 4 → Real.log D.natAbs ≤ 12 * C * gaussClassNumber D) ∧
      (gaussClassNumber D % 16 = 8 → Real.log D.natAbs ≤ 36 * C * gaussClassNumber D) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := log_le_of_mod_two_pow hD hC (k := 0) (by norm_num [h])
    rwa [show (tableBound 0)⁻¹ = 1 by norm_num [tableBound], one_mul] at this
  · have := log_le_of_mod_two_pow hD hC (k := 1) (by norm_num [h])
    rwa [show (tableBound 1)⁻¹ = 4 by norm_num [tableBound]] at this
  · have := log_le_of_mod_two_pow hD hC (k := 2) (by norm_num [h])
    rwa [show (tableBound 2)⁻¹ = 12 by norm_num [tableBound]] at this
  · have := log_le_of_mod_two_pow hD hC (k := 3) (by norm_num [h])
    rwa [show (tableBound 3)⁻¹ = 36 by norm_num [tableBound]] at this

/-- **Fowler's square bound from Théorème 1.** Let $D < 0$ be a fundamental discriminant and $C$ a
real number with
$$\vartheta(|D|) \log |D| \le C\, h(D), \qquad
  \vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$
where $P(|D|)$ is the set of primes dividing $|D|$ other than the largest one and $h(D)$ is the
Gauss class number (Oesterlé's Théorème 1 at $D$). Then
$$\log |D| \le 6\, C\, h(D)^2.$$
With Oesterlé's admissible constant $C = 7000$ this is Fowler's $h(D)^2 \ge \log |D| / 42000$.

The proof: $\vartheta(|D|) \ge \tfrac16\, 2^{-v_2(h(D))}$
(`MetaMathlibExt.oesterle_product_lower_bound`) and $2^{v_2(h(D))} \le h(D)$ when $h(D) \ne 0$;
when $h(D) = 0$ the hypothesis forces $\log |D| = 0$.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint
arXiv:2405.06456v2, Proposition 2.6 and its proof, pp. 8–9, whose argument runs with any
constant in place of $7000$. -/
theorem oesterle_log_le_six_mul_sq {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {C : ℝ}
    (hC : (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D) :
    Real.log D.natAbs ≤ 6 * C * (gaussClassNumber D : ℝ) ^ 2 := by
  have hprod := oesterle_product_lower_bound hD
  have hlog : 0 ≤ Real.log D.natAbs := Real.log_natCast_nonneg _
  have hθpos := lt_of_lt_of_le
    (by positivity : (0 : ℝ) < 1 / 6 * (1 / 2) ^ padicValNat 2 (gaussClassNumber D)) hprod
  have hCh : 0 ≤ C * gaussClassNumber D := le_trans (mul_nonneg hθpos.le hlog) hC
  rcases Nat.eq_zero_or_pos (gaussClassNumber D) with h0 | hpos
  · have hC0 : C * (gaussClassNumber D : ℝ) = 0 := by rw [h0]; simp
    have hlog0 : Real.log D.natAbs ≤ 0 := by
      by_contra hc
      have := mul_pos hθpos (not_le.1 hc)
      linarith
    have hR : 6 * C * (gaussClassNumber D : ℝ) ^ 2 = 0 := by rw [h0]; simp
    rw [hR]
    exact hlog0
  · set v := padicValNat 2 (gaussClassNumber D) with hv
    have hv2 : 2 ^ v ∣ gaussClassNumber D := by
      rw [hv, Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    have h2v : (2 : ℝ) ^ v ≤ gaussClassNumber D := by
      exact_mod_cast Nat.le_of_dvd hpos hv2
    have h1 : 1 / 6 * (1 / 2) ^ v * Real.log D.natAbs ≤ C * gaussClassNumber D :=
      (mul_le_mul_of_nonneg_right hprod hlog).trans hC
    have hhalf : (1 / 2 : ℝ) ^ v * 2 ^ v = 1 := by
      rw [← mul_pow]
      norm_num
    have e : (1 / 6 : ℝ) * (1 / 2) ^ v * (6 * 2 ^ v) = 1 := by
      calc (1 / 6 : ℝ) * (1 / 2) ^ v * (6 * 2 ^ v) = ((1 / 2) ^ v * 2 ^ v) * (1 / 6 * 6) := by
            ring
        _ = 1 := by rw [hhalf]; norm_num
    calc Real.log D.natAbs
        = ((1 / 6 : ℝ) * (1 / 2) ^ v * (6 * 2 ^ v)) * Real.log D.natAbs := by rw [e, one_mul]
      _ = (1 / 6 * (1 / 2) ^ v * Real.log D.natAbs) * (6 * 2 ^ v) := by ring
      _ ≤ (C * gaussClassNumber D) * (6 * 2 ^ v) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (6 * 2 ^ v) * (C * gaussClassNumber D) := by ring
      _ ≤ (6 * gaussClassNumber D) * (C * gaussClassNumber D) :=
          mul_le_mul_of_nonneg_right (by linarith) hCh
      _ = 6 * C * (gaussClassNumber D : ℝ) ^ 2 := by ring

end MetaMathlibExt
