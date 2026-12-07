/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence

/-!
# Ramanujan's tau function modulo 7

For a positive natural number $n$, the residue of $\tau(n+1)$ modulo $7$ is a signed,
weighted sum over nonnegative indices $m,r$ with $T_m+7T_r=n$, where $T_i=i(i+1)/2$.
In characteristic $7$, taking the seventh power of the cube of Euler's product replaces
$X$ by $X^7$. Jacobi's cube identity then gives the coefficient sum.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Theorem 8, pp. 13–14, equations (19) and (20).
  https://math.colgate.edu/~integers/y39/y39.pdf
* W. P. Reinhardt and P. L. Walker, *Theta Functions*, NIST Digital Library of Mathematical
  Functions, equations (20.2.1) and (20.4.2) (Jacobi's cube identity).
  https://dlmf.nist.gov/20
* `MathlibExt.NumberTheory.RamanujanTauModSeventeen` is the precedent for reindexing the
  convolution (`coeff_expand_pentagonal_mul`) and using `FiniteField.PowerSeries.expand_card`
  (`ramanujanTau_succ_modEq_pentagonal_tau_seven`).
* The modulo-19 proof in `MathlibExt.NumberTheory.RamanujanTauModNineteen` likewise uses
  Frobenius to reduce the coefficients and `generalizedTau_natCast` to identify them.
* The formal cube identity and its coefficient formulas are in
  `MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence`.
-/

namespace MetaMathlibExt

open PowerSeries

local notation "T[" t "]" => Nat.choose (t + 1) 2

-- Reindex the coefficient convolution by the two triangular-number indices.
private theorem coeff_jacobiCubeSeries_mul_expand_seven (n : ℕ) :
    coeff n (jacobiCubeSeries * expand 7 (by decide) jacobiCubeSeries) =
      ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if T[m] + 7 * T[r] = n then
          (-1 : ℤ) ^ (m + r) * ((2 * m + 1 : ℕ) : ℤ) * ((2 * r + 1 : ℕ) : ℤ)
        else 0 := by
  have hstep (t : ℕ) : T[t + 1] = t + 1 + T[t] := by
    rw [Nat.choose_succ_succ' (t + 1) 1, Nat.choose_one_right]
  have hmono : StrictMono (fun t : ℕ => T[t]) := by
    apply strictMono_nat_of_lt_succ
    intro t
    rw [hstep]
    omega
  have hbound (t : ℕ) : t ≤ T[t] := by
    cases t with
    | zero => exact Nat.zero_le _
    | succ t => rw [hstep]; omega
  rw [coeff_mul, ← Finset.sum_product', ← Finset.sum_filter]
  symm
  apply Finset.sum_of_injOn (fun p : ℕ × ℕ => (T[p.1], 7 * T[p.2]))
  · intro a _ b _ hab
    apply Prod.ext
    · exact hmono.injective (congrArg Prod.fst hab)
    · apply hmono.injective
      change T[a.2] = T[b.2]
      have h := congrArg Prod.snd hab
      dsimp at h
      omega
  · intro p hp
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  · rintro ⟨i, j⟩ hij hout
    by_cases hi : ∃ m : ℕ, T[m] = i
    · obtain ⟨m, rfl⟩ := hi
      by_cases hj : 7 ∣ j
      · obtain ⟨d, rfl⟩ := hj
        rw [coeff_expand_mul]
        suffices h : ∀ r : ℕ, T[r] ≠ d by rw [coeff_jacobiCubeSeries_eq_zero h, mul_zero]
        intro r hr
        subst d
        have hs : T[m] + 7 * T[r] = n := Finset.mem_antidiagonal.mp hij
        have hm : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by have := hbound m; omega)
        have hr : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by have := hbound r; omega)
        exact hout ⟨(m, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hr⟩, hs⟩, rfl⟩
      · rw [coeff_expand_of_not_dvd 7 (by decide) _ hj, mul_zero]
    · rw [coeff_jacobiCubeSeries_eq_zero (fun m hm => hi ⟨m, hm⟩), zero_mul]
  · rintro ⟨m, r⟩ _
    dsimp
    rw [coeff_expand_mul, coeff_jacobiCubeSeries_triangle, coeff_jacobiCubeSeries_triangle, pow_add]
    ring

/-- **Ramanujan's $\tau$ modulo $7$ via triangular numbers.** Let $\tau = \tau_{24}$ be Ramanujan's
tau function, where $\tau_k$ is the generalized tau function. For every integer $n \ge 1$,
$\tau(n + 1)$ is congruent modulo $7$ to the sum of $(-1)^{m + r} (2m + 1)(2r + 1)$ over all
pairs of integers $m, r \ge 0$ with $m(m + 1)/2 + 7r(r + 1)/2 = n$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 8 (`integers-2024-A39-thm-8`). -/
public theorem ramanujanTau_succ_modEq_triangular_sum_seven (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 (n + 1) ≡
      ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if m * (m + 1) / 2 + 7 * (r * (r + 1) / 2) = n then
          (-1 : ℤ) ^ (m + r) * ((2 * m + 1 : ℕ) : ℤ) * ((2 * r + 1 : ℕ) : ℤ)
        else 0 [ZMOD 7] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let f := Int.castRingHom (ZMod 7)
  let E := pentagonalSeries ℤ
  have hpow : map f ((E ^ 3) ^ 7) = map f (expand 7 (by decide) (E ^ 3)) := by
    rw [map_pow, map_expand]
    simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card (map f (E ^ 3))).symm
  have hseries :
      map f (E ^ 24) = map f (jacobiCubeSeries * expand 7 (by decide) jacobiCubeSeries) := by
    rw [show (24 : ℕ) = 3 + 3 * 7 by decide, pow_add, pow_mul, map_mul, map_mul, hpow]
    simp only [E, pentagonalSeries_pow_three]
  rw [show (24 : ℤ) = ((24 : ℕ) : ℤ) by rfl, generalizedTau_natCast, coeff_succ_X_mul]
  apply (ZMod.intCast_eq_intCast_iff _ _ 7).1
  have hc := congrArg (coeff (d + 1)) hseries
  simp only [coeff_map, f, Int.coe_castRingHom] at hc
  rw [coeff_jacobiCubeSeries_mul_expand_seven] at hc
  simpa only [show ∀ t : ℕ, T[t] = t * (t + 1) / 2 from fun t => by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (t + 1) t]] using hc

-- At a contributing index, (2m + 1)² = 8Tₘ + 1 is divisible by seven.
private theorem seven_dvd_triangle_weight {m t n : ℕ}
    (h : m * (m + 1) / 2 + 7 * t + 1 = 7 * n) : 7 ∣ 2 * m + 1 := by
  apply Nat.prime_seven.dvd_of_dvd_pow (n := 2)
  have hs : (2 * m + 1) ^ 2 = 8 * (m * (m + 1) / 2) + 1 := by
    rw [show 8 = 4 * 2 by decide, Nat.mul_assoc 4, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)]
    ring
  rw [hs]
  omega

/-- **Ramanujan's congruence modulo $7$.** Let $\tau(n) = \tau_{24}(n)$ be Ramanujan's tau
function, the generalized tau function with $k = 24$. For every positive integer $n$,
$\tau(7n) \equiv 0 \pmod 7$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Corollary 8 (`integers-2024-A39-cor-8`). -/
public theorem ramanujanTau_seven_mul_modEq_zero (n : ℕ) (hn : 0 < n) :
    generalizedTau 24 (7 * n) ≡ 0 [ZMOD 7] := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 7 * n ≠ 0 by omega)
  rw [hj]
  refine (ramanujanTau_succ_modEq_triangular_sum_seven j (by omega)).trans ?_
  apply Int.modEq_zero_iff_dvd.mpr
  refine Finset.dvd_sum fun m _ => Finset.dvd_sum fun r _ => ?_
  split_ifs with h
  · have hw := seven_dvd_triangle_weight ((congrArg Nat.succ h).trans hj.symm)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hw) _) _
  · exact dvd_zero _

end MetaMathlibExt
