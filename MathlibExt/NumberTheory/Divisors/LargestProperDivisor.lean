/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.Divisors

/-!
# The largest proper divisor

For a natural number at least two, the maximum of its proper divisors is the
quotient by its least prime factor.

The proofs are adapted from the Formal-Math repository's formalization of Omkar Baraskar
and Ingrid Vukusic, “Bounds for Sets of Remainders,” Journal of Integer
Sequences 29 (2026), Article 26.1.4.
-/

public section

namespace Nat

/-- The largest proper divisor of `m ≥ 2` is `m / m.minFac`. -/
theorem max_properDivisors_eq_div_minFac {m : ℕ} (hm : 2 ≤ m) :
    m.properDivisors.max = ↑(m / m.minFac) := by
  have hmpos : 0 < m := lt_trans Nat.zero_lt_one hm
  apply le_antisymm
  · apply Finset.max_le
    intro d hd
    apply WithBot.coe_le_coe.mpr
    obtain ⟨q, hq, rfl⟩ := (mem_properDivisors_iff_exists hmpos.ne').mp hd
    calc
      d = d * q / q := (Nat.mul_div_cancel d (lt_trans Nat.zero_lt_one hq)).symm
      _ ≤ d * q / (d * q).minFac :=
        Nat.div_le_div_left (minFac_le_of_dvd hq (dvd_mul_left q d)) (minFac_pos _)
  · exact Finset.le_max (mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd (minFac_dvd m), Nat.div_lt_self hmpos
        (minFac_prime (ne_of_gt hm)).one_lt⟩)

/-- A natural number is the maximum of the proper divisors of `m` exactly when
`m ≥ 2` and that number is `m / m.minFac`. -/
theorem max_properDivisors_eq_coe_iff {d m : ℕ} :
    m.properDivisors.max = ↑d ↔ 2 ≤ m ∧ d = m / m.minFac := by
  constructor
  · intro h
    have hm : 2 ≤ m := one_lt_of_mem_properDivisors (Finset.mem_of_max h)
    exact ⟨hm, WithBot.coe_eq_coe.mp (h.symm.trans (max_properDivisors_eq_div_minFac hm))⟩
  · rintro ⟨hm, rfl⟩
    exact max_properDivisors_eq_div_minFac hm

/-- If `p` is prime and every prime divisor of `q` is at least `p`, then the least prime
factor of `p * q` is `p`. The disjunction accounts for the unit `q = 1`. -/
theorem minFac_mul_eq_left_of_prime {p q : ℕ} (hp : p.Prime) (hq : q = 1 ∨ p ≤ q.minFac) :
    (p * q).minFac = p := by
  have hpdvd : p ∣ p * q := dvd_mul_right p q
  have hne : p * q ≠ 1 := fun h ↦ hp.not_dvd_one (h ▸ hpdvd)
  refine le_antisymm (minFac_le_of_dvd hp.two_le hpdvd) ((le_minFac.mpr ?_).resolve_left hne)
  intro r hr hrdvd
  rcases hr.dvd_or_dvd hrdvd with hrp | hrq
  · exact le_of_eq ((prime_dvd_prime_iff_eq hr hp).mp hrp).symm
  · exact le_minFac.mp hq r hr hrq

/-- A positive `d` is the largest proper divisor of `m` exactly when `m = d * p` for
a prime `p` and every prime divisor of `d` is at least `p`. -/
theorem max_properDivisors_eq_coe_iff_exists_prime {d m : ℕ} (hd : 0 < d) :
    m.properDivisors.max = ↑d ↔
      ∃ p, p.Prime ∧ m = d * p ∧ (d = 1 ∨ p ≤ d.minFac) := by
  constructor
  · intro h
    obtain ⟨hm, rfl⟩ := max_properDivisors_eq_coe_iff.mp h
    refine ⟨m.minFac, minFac_prime (ne_of_gt hm), (Nat.div_mul_cancel (minFac_dvd m)).symm, ?_⟩
    exact le_minFac.mpr fun q hq hqd ↦
      minFac_le_of_dvd hq.two_le (hqd.trans (Nat.div_dvd_of_dvd (minFac_dvd m)))
  · rintro ⟨p, hp, rfl, hbound⟩
    have hm : 2 ≤ d * p := hp.two_le.trans (Nat.le_mul_of_pos_left p hd)
    have hmin : (d * p).minFac = p := mul_comm p d ▸ minFac_mul_eq_left_of_prime hp hbound
    rw [max_properDivisors_eq_div_minFac hm, hmin, Nat.mul_div_cancel d hp.pos]

end Nat
