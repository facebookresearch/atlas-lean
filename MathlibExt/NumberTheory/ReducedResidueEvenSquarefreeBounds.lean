/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReducedResidueLongestAP
import MathlibExt.NumberTheory.ReducedResidueCenteredAPWitness

/-!
# Longest progressions of absolute least residues for even squarefree moduli

For an even squarefree modulus with at least three distinct prime factors, this file bounds
`g(n)`, the length of the longest progression in the absolute least reduced residues. If `p`
is the largest prime factor and `d = n / p`, the lower bound uses the progression of difference
`d` starting at `-n / 2 + 2 * p + d`. The squarefree fixed-difference bound gives the upper
bound `p - 1`, attained when `d ≥ 2 * p`.

## References

* Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
  Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
  pp. 1–19, Theorem 1, equation (3), p. 4 (proof on p. 10, Case 2), and Lemma 1(ii), pp. 3–4.
  https://math.colgate.edu/~integers/aa6/aa6.pdf
* P. Pongsriiam, *Longest arithmetic progressions in reduced residue systems*, Journal of
  Number Theory 183 (2018), pp. 309–325, Lemma 2.1, credited as a precursor to the
  fixed-difference bound in Article A6.
-/

namespace MetaMathlibExt

public section

/-- **Longest progressions of absolute least residues: even squarefree, three or more primes.**
Let $n$ be an even squarefree natural number with at least three prime factors, let $P$ be its
largest prime factor and $d = n / P$, and let $g(n)$ be the length of the longest arithmetic
progression in the absolute least reduced residue system modulo $n$. Then
$\lfloor P - 2P/d \rfloor \le g(n) \le P - 1$, and if $d \ge 2P$ then $g(n) = P - 1$.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
Theorem 1 (`integers-2026-A6-thm-1`). -/
public theorem absLeastAPLength_even_squarefree_bounds {n : ℕ} (heven : Even n)
    (hsq : Squarefree n) (h3 : 3 ≤ n.primeFactors.card) :
    (⌊((n.primeFactors.sup id : ℕ) : ℚ) -
        2 * (n.primeFactors.sup id : ℕ) / ((n / n.primeFactors.sup id : ℕ) : ℚ)⌋ ≤
        (absLeastAPLength n : ℤ) ∧
      absLeastAPLength n ≤ n.primeFactors.sup id - 1) ∧
    (2 * n.primeFactors.sup id ≤ n / n.primeFactors.sup id →
      absLeastAPLength n = n.primeFactors.sup id - 1) := by
  let p := n.primeFactors.sup id
  let d := n / p
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hn := Nat.nonempty_primeFactors.mp hne
  have hpmem : p ∈ n.primeFactors := by
    simpa only [p, Finset.max'_eq_sup', Finset.sup'_eq_sup] using
      Finset.max'_mem n.primeFactors hne
  have hp := Nat.prime_of_mem_primeFactors hpmem
  have hpn := Nat.dvd_of_mem_primeFactors hpmem
  have hp2 : p ≠ 2 := by
    intro heq
    have hsub : n.primeFactors ⊆ {2} := by
      intro q hq
      have hle : q ≤ p := Finset.le_sup (f := id) hq
      have hge := (Nat.prime_of_mem_primeFactors hq).two_le
      exact Finset.mem_singleton.mpr (by omega)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  have hdp : d * p = n := Nat.div_mul_cancel hpn
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hsqd := Nat.squarefree_iff_prime_squarefree.mp hsq
  have hpd : ¬ p ∣ d := by
    intro h
    exact hsqd p hp (hdp ▸ Nat.mul_dvd_mul_right h p)
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp heven
  have htodd : ¬ 2 ∣ t := fun ht2 => hsqd 2 Nat.prime_two (ht ▸ Nat.mul_dvd_mul_left 2 ht2)
  have hd2 : 2 ∣ d := by
    have h : 2 ∣ d * p := hdp.symm ▸ even_iff_two_dvd.mp heven
    exact (Nat.prime_two.dvd_mul.mp h).resolve_right fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  let k := ⌊(p : ℚ) - 2 * p / d⌋
  change (k ≤ (absLeastAPLength n : ℤ) ∧ absLeastAPLength n ≤ p - 1) ∧
    (2 * p ≤ d → absLeastAPLength n = p - 1)
  have hceil : ⌈(n : ℚ) / 2⌉ = (t : ℤ) := by
    rw [ht]
    simp [mul_comm (2 : ℚ)]
  have hupper : absLeastAPLength n ≤ p - 1 := by
    by_contra! h
    have hle : p ≤ absLeastAPLength n := by omega
    obtain ⟨b, e, he, hap⟩ := (le_absLeastAPLength_iff hp.pos).mp hle
    have hw : p ≤ longestAPLengthWithDiff (-⌈(n : ℚ) / 2⌉) n e := by
      unfold longestAPLengthWithDiff
      refine le_csSup ⟨n, fun _ ⟨_, h⟩ => apLength_le he h⟩ ⟨b, fun i hi => ?_⟩
      simpa only [reducedResidueWindow, Finset.mem_filter, Finset.mem_Icc, and_assoc] using
        hap ⟨i, hi⟩
    have hbound : p ≤ p - 1 :=
      hw.trans (longestAPLengthWithDiff_le_gpf_sub_one_of_squarefree _ hn he hsq)
    exact (Nat.not_le_of_lt (Nat.sub_one_lt hp.ne_zero)) hbound
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hklt : k < (p : ℤ) := by
    apply Int.floor_lt.mpr
    exact sub_lt_self _ (div_pos (mul_pos (by norm_num) hpq) hdq)
  have hk : (k : ℚ) * d ≤ (n : ℚ) - 2 * p := by
    have hle := Int.floor_le ((p : ℚ) - 2 * p / d)
    have hdp' : (d : ℚ) * p = n := by exact_mod_cast hdp
    calc
      (k : ℚ) * d ≤ ((p : ℚ) - 2 * p / d) * d :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (n : ℚ) - 2 * p := by
        rw [sub_mul, div_mul_cancel₀ _ (by positivity : (d : ℚ) ≠ 0), mul_comm (p : ℚ), hdp']
  have hlower : k ≤ (absLeastAPLength n : ℤ) := by
    by_cases hk0 : 0 < k
    · suffices hs : k.toNat ≤ absLeastAPLength n by omega
      apply (le_absLeastAPLength_iff (by omega : 0 < k.toNat)).mpr
      rw [hceil]
      refine ⟨-(t : ℤ) + 2 * p + d, d, hd, fun j => ?_⟩
      let i := (j : ℕ)
      have hi : i < k.toNat := j.isLt
      have hi' : (i : ℤ) + 1 ≤ k := by omega
      have himul : ((i : ℤ) + 1) * d ≤ (n : ℤ) - 2 * p := by
        have hk' : k * (d : ℤ) ≤ (n : ℤ) - 2 * p := by exact_mod_cast hk
        exact (mul_le_mul_of_nonneg_right hi' (by positivity)).trans hk'
      change -(t : ℤ) + 1 ≤ -(t : ℤ) + 2 * p + d + i * d ∧
        -(t : ℤ) + 2 * p + d + i * d ≤ -(t : ℤ) + n ∧
        Int.gcd (-(t : ℤ) + 2 * p + d + i * d) n = 1
      rw [show -(t : ℤ) + 2 * p + d + i * d = -(t : ℤ) + 2 * p + (i + 1) * d by ring]
      let a : ℤ := -(t : ℤ) + 2 * p + (i + 1) * d
      change -(t : ℤ) + 1 ≤ a ∧ a ≤ -(t : ℤ) + n ∧ Int.gcd a n = 1
      refine ⟨?_, ?_, ?_⟩
      · have hpos : (0 : ℤ) < ((i : ℤ) + 1) * d := by positivity
        dsimp [a]
        omega
      · dsimp [a]
        omega
      · by_contra h
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd h
        have hqa : (q : ℤ) ∣ a :=
          (Int.natCast_dvd_natCast.mpr hqg).trans (Int.gcd_dvd_left ..)
        have hqn : q ∣ n := Int.natCast_dvd_natCast.mp
          ((Int.natCast_dvd_natCast.mpr hqg).trans (Int.gcd_dvd_right ..))
        have hq2 : q ≠ 2 := by
          rintro rfl
          have hterm : (2 : ℤ) ∣ (i + 1) * (d : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd2) _
          have htwo : (2 : ℤ) ∣ 2 * (p : ℤ) := dvd_mul_right _ _
          have hneg : (2 : ℤ) ∣ -(t : ℤ) := by
            simpa [a, sub_eq_add_neg, add_assoc] using dvd_sub hqa (dvd_add htwo hterm)
          exact htodd (Int.natCast_dvd_natCast.mp (dvd_neg.mp hneg))
        have ha : 2 * a = 4 * p + 2 * (i + 1) * d - (n : ℤ) := by
          have ht' : (n : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
          rw [ht']
          dsimp [a]
          ring
        have hsum : (q : ℤ) ∣ 4 * (p : ℤ) + 2 * (i + 1) * d := by
          have h := dvd_add (dvd_mul_of_dvd_right hqa 2) (Int.natCast_dvd_natCast.mpr hqn)
          rwa [ha, sub_add_cancel] at h
        -- Modulo a prime dividing d, the doubled term reduces to 4p.
        rw [← hdp] at hqn
        rcases hq.dvd_mul.mp hqn with hqd | hqp
        · have hqterm : (q : ℤ) ∣ 2 * (i + 1) * (d : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqd) _
          have hq4p : (q : ℤ) ∣ 4 * (p : ℤ) := by
            simpa only [add_sub_cancel_right] using dvd_sub hsum hqterm
          have hq4p' : q ∣ 4 * p := by exact_mod_cast hq4p
          rcases hq.dvd_mul.mp hq4p' with hq4 | hqp
          · have hqtwo := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4)
            exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqtwo)
          · exact hpd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hqd)
        · have hq4p : (q : ℤ) ∣ 4 * (p : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqp) _
          have hqterm : (q : ℤ) ∣ 2 * (i + 1) * (d : ℤ) := by
            simpa only [add_sub_cancel_left] using dvd_sub hsum hq4p
          have hqdvd : q ∣ 2 * (i + 1) * d := by exact_mod_cast hqterm
          have hqeq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          have hqnd : ¬ q ∣ d := fun hdvd => hpd (hqeq ▸ hdvd)
          rcases hq.dvd_mul.mp ((hq.dvd_mul.mp hqdvd).resolve_right hqnd) with hqtwo | hqi
          · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqtwo)
          · have hle := Nat.le_of_dvd (Nat.succ_pos i) hqi
            omega
    · omega
  refine ⟨⟨hlower, hupper⟩, fun hlarge => le_antisymm hupper ?_⟩
  have hlarge' : 2 * (p : ℚ) ≤ d := by exact_mod_cast hlarge
  have hdiv : 2 * (p : ℚ) / d ≤ 1 := (div_le_one hdq).mpr hlarge'
  have hf : (p : ℤ) - 1 ≤ k := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  omega

end

end MetaMathlibExt
