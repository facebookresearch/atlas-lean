/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.NumberTheory.FermatPsp
public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.StrongPseudoprime
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.SumTwoSquares
import MathlibExt.NumberTheory.FermatNumbersModPrime
import MathlibExt.NumberTheory.FermatPseudoprimeBaseCount
import MathlibExt.NumberTheory.PrimeCounting.LandauRamanujan
import MathlibExt.NumberTheory.StrongPseudoprimeBaseCount

/-!
# Density of the exceptions to the strong pseudoprime subgroup criteria

If an odd composite `n` has a prime divisor congruent to `3` modulo `4`, its strong
pseudoprime bases form a subgroup of `(ZMod n)ˣ`: they are the preimage of the two global
signs under the power map with exponent the odd part of `n - 1`. Thus any exceptional
odd composite is a sum of two squares, and Landau's asymptotic gives density zero.
For such an odd composite with a prime divisor congruent to `3` modulo `4`, the least
2-adic valuation of `p - 1` over its prime divisors `p` is `1`. The two base-count
formulas then give divisibility of the Fermat base count by the strong base count.
The same density bound therefore applies to the union of the four exceptional sets.
The paper uses the group of Fermat pseudoprime bases as the ambient group. Since all
strong pseudoprime bases are Fermat pseudoprime bases, this is equivalent to asking
whether they form a subgroup of the full unit group.

## References

* Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
  Article A23, Theorems 2–4 and Corollaries 2–3, pp. 3–4.
* Louis Monier, *Evaluation and comparison of two efficient probabilistic primality testing
  algorithms*, Theoretical Computer Science 12 (1980), pp. 97–108, Proposition 1.
  The count is `card_strongPseudoprime_bases`.
* Robert Baillie and Samuel S. Wagstaff, Jr., *Lucas pseudoprimes*, Mathematics of
  Computation 35 (1980), pp. 1391–1417, Theorem 1. The count, also obtained by Monier,
  is `card_fermatPsp_bases_eq_prod_gcd`.
* E. Landau, *Über die Einteilung der positiven ganzen Zahlen in vier Klassen nach der
  Mindestzahl der zu ihrer additiven Zusammensetzung erforderlichen Quadrate*,
  Archiv der Mathematik und Physik (3) 13 (1908), pp. 305–312. The counting asymptotic is
  `landau_ramanujan_asymptotic` in `MathlibExt.NumberTheory.PrimeCounting.LandauRamanujan`.
-/

open Filter Set Topology

namespace MetaMathlibExt

private theorem subgroup_of_primeFactor_mod_four_eq_three {n p : ℕ}
    (hn : 1 < n) (hcomp : ¬n.Prime) (hodd : Odd n) (hp : p ∈ n.primeFactors) (hp4 : p % 4 = 3) :
    ∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n) := by
  obtain ⟨k, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hnd
    have := Nat.odd_iff.mp hodd
    have := Nat.odd_iff.mp hd
    omega
  have hnsq : ¬IsSquare (-1 : ZMod n) := fun hs =>
    (Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hs) hp4
  let signs := Subgroup.zpowers (-1 : (ZMod n)ˣ)
  refine ⟨signs.comap (powMonoidHom d), fun u => ?_⟩
  have hsigns (v : (ZMod n)ˣ) : v ∈ signs ↔ (v : ZMod n) = 1 ∨ (v : ZMod n) = -1 := by
    change v ∈ Subgroup.zpowers (-1 : (ZMod n)ˣ) ↔ _
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨j, rfl⟩
      rw [neg_one_zpow_eq_ite]
      split <;> simp [Units.val_neg]
    · rintro (hv | hv)
      · exact ⟨0, Units.ext (by simpa using hv.symm)⟩
      · exact ⟨1, Units.ext (by simpa [Units.val_neg] using hv.symm)⟩
  rw [Subgroup.mem_comap, hsigns]
  change (u : ZMod n) ^ d = 1 ∨ (u : ZMod n) ^ d = -1 ↔ _
  rw [isStrongPseudoprime_iff]
  constructor
  · rintro (h | h)
    · exact ⟨hn, hcomp, hodd, k, d, hnd, hd, Or.inl h⟩
    · exact ⟨hn, hcomp, hodd, k, d, hnd, hd, Or.inr ⟨0, hk, by simpa using h⟩⟩
  · rintro ⟨_, _, _, k', d', hnd', hd', hu⟩
    have hd_eq := ((Nat.two_pow_mul_odd_inj hd' hd).mp (hnd'.symm.trans hnd)).2
    subst d'
    rcases hu with h | ⟨i, _, hi⟩
    · exact Or.inl h
    cases i with
    | zero => exact Or.inr (by simpa using hi)
    | succ i =>
      exfalso
      apply hnsq
      refine ⟨(u : ZMod n) ^ (2 ^ i * d), ?_⟩
      rw [← sq, ← pow_mul, show (2 ^ i * d) * 2 = 2 ^ (i + 1) * d by rw [pow_succ]; ac_rfl]
      exact hi.symm

-- The same Landau–Ramanujan bound controls every subset of the sums of two squares.
private theorem hasDensity_zero_of_subset_sums_sq {S : Set ℕ}
    (hS : S ⊆ {m : ℕ | ∃ a b : ℕ, m = a ^ 2 + b ^ 2}) : S.HasDensity 0 := by
  let count (x : ℝ) := ({m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.ncard : ℝ)
  obtain ⟨c, _, hc⟩ := landau_ramanujan_asymptotic
  have hsmall : Tendsto (fun x : ℝ => c * x / Real.sqrt (Real.log x) / x) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change c / Real.sqrt (Real.log x) = c * x / Real.sqrt (Real.log x) / x
    rw [div_div, mul_div_mul_right _ _ hx.ne']
  have hratio : Asymptotics.IsEquivalent atTop (fun x : ℝ => count x / x)
      (fun x : ℝ => c * x / Real.sqrt (Real.log x) / x) :=
    hc.div (Asymptotics.IsEquivalent.refl (u := fun x : ℝ => x))
  have hcount : Tendsto (fun x : ℝ => count x / x) atTop (𝓝 0) := hratio.symm.tendsto_nhds hsmall
  rw [Set.hasDensity_nat_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hcount.comp (tendsto_natCast_atTop_atTop (R := ℝ))) (fun _ => by positivity) fun N => ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply ncard_le_ncard
  · intro m hm
    exact ⟨by exact_mod_cast (mem_Iio.mp hm.2).le, hS hm.1⟩
  · refine (finite_Iic ⌊(N : ℝ)⌋₊).subset fun m hm => ?_
    exact Nat.le_floor hm.1

/-- **Strong pseudoprime bases almost always form a subgroup.** The set of odd composite natural
numbers $n$ for which the units $b$ of $\mathbb{Z}/n\mathbb{Z}$ such that $n$ is a strong
pseudoprime to the base $b$ do not form a subgroup of the unit group has natural density $0$.

Source: Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
Article A23, Corollary 2 (`integers-2024-A23-cor-2`). -/
public theorem hasDensity_zero_strongPseudoprime_bases_not_subgroup :
    Set.HasDensity {n : ℕ | 1 < n ∧ ¬n.Prime ∧ Odd n ∧
      ¬∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ,
        u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n)} 0 := by
  apply hasDensity_zero_of_subset_sums_sq
  intro n hn
  obtain ⟨hn, hcomp, hodd, hsub⟩ := hn
  exact Nat.eq_sq_add_sq_iff.mpr fun p hp hp4 =>
    (hsub (subgroup_of_primeFactor_mod_four_eq_three hn hcomp hodd hp hp4)).elim

private theorem least_two_factorization_eq_one {n q : ℕ} (hodd : Odd n)
    (hq : q ∈ n.primeFactors) (hq4 : q % 4 = 3) :
    sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 := by
  have hq0 : q - 1 ≠ 0 := by omega
  have hval : (q - 1).factorization 2 = 1 := by
    apply le_antisymm
    · by_contra! h
      have hdvd := (Nat.prime_two.pow_dvd_iff_le_factorization hq0).mpr
        (show 2 ≤ (q - 1).factorization 2 by omega)
      norm_num at hdvd
      omega
    · apply (Nat.prime_two.dvd_iff_one_le_factorization hq0).mp
      omega
  have hmem : 1 ∈ (fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ) :=
    ⟨q, hq, hval⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨1, hmem⟩
  rintro _ ⟨p, hp, rfl⟩
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hodd)
    (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp))
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by have := hpprime.one_lt; omega)).mp
    (even_iff_two_dvd.mp (hpprime.even_sub_one hne))

private theorem strong_base_count_dvd_of_least_two_factorization_eq_one {n : ℕ}
    (hn : 1 < n) (hcomp : ¬n.Prime) (hodd : Odd n)
    (hv : sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1) :
    {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard := by
  let g (p : ℕ) := (ordCompl[2] (n - 1)).gcd (ordCompl[2] (p - 1))
  let f (p : ℕ) := (n - 1).gcd (p - 1)
  have hr : 0 < n.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hden : (2 : ℚ) ^ n.primeFactors.card - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) hr.ne').ne'
  have hcard := card_strongPseudoprime_bases hn hcomp hodd
  dsimp only at hcard
  rw [hv, one_mul, div_self hden] at hcard
  have hcount : {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard =
      2 * ∏ p ∈ n.primeFactors, g p := by
    exact_mod_cast hcard
  rw [hcount, card_fermatPsp_bases_eq_prod_gcd hn hcomp]
  have hg : ∀ p, g p ∣ f p := fun p =>
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.ordCompl_dvd _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.ordCompl_dvd _ _))
  have hcop (p : ℕ) : Nat.Coprime 2 (g p) :=
    (Nat.coprime_ordCompl Nat.prime_two (by omega : n - 1 ≠ 0)).of_dvd_right
      (Nat.gcd_dvd_left _ _)
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpne : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hodd)
    (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp))
  have htwo : 2 ∣ f p := Nat.dvd_gcd (by have := Nat.odd_iff.mp hodd; omega)
    (even_iff_two_dvd.mp (hpprime.even_sub_one hpne))
  have hodd_prod : Nat.Coprime 2 (∏ p ∈ n.primeFactors, g p) :=
    Nat.coprime_prod_right_iff.mpr fun p _ => hcop p
  exact hodd_prod.mul_dvd_of_dvd_of_dvd
    (htwo.trans (Finset.dvd_prod_of_mem f hp))
    (Finset.prod_dvd_prod_of_dvd g f fun q _ => hg q)

/-- **The subgroup criteria for strong pseudoprime bases hold almost always.** For an odd
composite natural number $n$, let $r$ be the number of distinct prime divisors of $n$, let $v$ be
the least of the $2$-adic valuations of $p - 1$ over the prime divisors $p$ of $n$, and consider
the conditions: (a) the units $b$ of $\mathbb{Z}/n\mathbb{Z}$ such that $n$ is a strong
pseudoprime to the base $b$ form a subgroup of the unit group; (b) the number of integers $b$
with $1 \le b < n$ to which $n$ is a strong pseudoprime divides the number of integers $b$ with
$1 \le b < n$ to which $n$ is a Fermat pseudoprime; (c) $v = 1$ or $r = 1$; (d) some prime
$p \equiv 3 \pmod 4$ divides $n$, or $n$ is a prime power. Then the set of odd composite natural
numbers $n$ for which at least one of (a)–(d) fails has natural density $0$.

Source: Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
Article A23, Corollary 3 (`integers-2024-A23-cor-3`). -/
public theorem hasDensity_zero_strongPseudoprime_bases_conditions_fail :
    Set.HasDensity {n : ℕ | 1 < n ∧ ¬n.Prime ∧ Odd n ∧
      ¬((∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n)) ∧
        {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
          {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard ∧
        (sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ∨
          n.primeFactors.card = 1) ∧
        ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3) ∨ IsPrimePow n))} 0 := by
  apply hasDensity_zero_of_subset_sums_sq
  rintro n ⟨hn, hcomp, hodd, hfail⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hq4
  have hv := least_two_factorization_eq_one hodd hq hq4
  exact (hfail ⟨subgroup_of_primeFactor_mod_four_eq_three hn hcomp hodd hq hq4,
    strong_base_count_dvd_of_least_two_factorization_eq_one hn hcomp hodd hv, Or.inl hv,
    Or.inl ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hq4⟩⟩).elim

end MetaMathlibExt
