/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
import MathlibExt.NumberTheory.LeastCarmichaelNumber
import Mathlib.Tactic

/-!
# A complete initial interval of Carmichael numbers

Use the least-element theorem below the first member. On the remaining finite interval,
Korselt's criterion tests the prime factor list, including its squarefreeness.
-/

namespace MetaMathlibExt

-- A composite in the interval has a prime factor at most 53. Sieve these integers with
-- the necessary base-two Fermat condition before invoking Korselt on the survivors.
private def sieve (n : ℕ) : Bool := n % 2 == 1 && 2^(n-1) % n == 1 &&
  Nat.gcd n (Nat.factorial 53) != 1

private theorem screened : ((List.range 2261).map (561 + ·)).filter sieve =
    [561,645,1105,1387,1729,1905,2047,2465,2701,2821] := by decide +kernel

set_option maxRecDepth 8192 in
/-- **The Carmichael numbers through 2821 form an explicit five-element set.**
The Carmichael numbers up to $2821$ are exactly $561$, $1105$, $1729$, $2465$ and $2821$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 12,
example following Definition 12.3, p. 2,
<https://math.mit.edu/classes/18.783/2019/LectureNotes12.pdf#page=2>.
The exhaustive check, by Korselt's criterion, is derived here. -/
public theorem carmichael_numbers_through_2821 {n : ℕ} (hn : n ≤ 2821) :
    n.IsCarmichael ↔ n ∈ ({561, 1105, 1729, 2465, 2821} : Finset ℕ) := by
  constructor
  · intro hc
    have lower := Nat.isLeast_isCarmichael.2 hc
    have hf := hc.probablePrime_of_coprime (Nat.coprime_two_left.mpr hc.odd)
    have fermat := (Nat.probablePrime_iff_modEq n (by decide : 1≤2)).mp hf
    have hm : 2^(n-1)%n=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<n)] using fermat
    have small := Nat.minFac_sq_le_self (by omega) hc.not_prime
    have mf : n.minFac ≤ 53 := by by_contra! h; nlinarith [Nat.pow_le_pow_left h 2]
    have dv := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos _) mf)
    have ng : n.gcd (Nat.factorial 53) ≠ 1 := fun h ↦
      (Nat.minFac_prime (by omega : n≠1)).not_dvd_one (h ▸ dv)
    have hs : sieve n := by simp [sieve,Nat.odd_iff.mp hc.odd,hm,ng]
    have inc : n∈((List.range 2261).map (561+·)).filter sieve := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨n-561,List.mem_range.mpr (by omega),by omega⟩,hs⟩
    rw [screened] at inc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inc
    clear lower hf fermat hm small mf dv ng hs hn
    rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact False.elim ((by rw [Nat.isCarmichael_iff_korselt_primeFactorsList]; decide +kernel :
          ¬ Nat.IsCarmichael 645) hc)
    · decide
    · exact False.elim ((by rw [Nat.isCarmichael_iff_korselt_primeFactorsList]; decide +kernel :
          ¬ Nat.IsCarmichael 1387) hc)
    · decide
    · exact False.elim ((by rw [Nat.isCarmichael_iff_korselt_primeFactorsList]; decide +kernel :
          ¬ Nat.IsCarmichael 1905) hc)
    · exact False.elim ((by rw [Nat.isCarmichael_iff_korselt_primeFactorsList]; decide +kernel :
          ¬ Nat.IsCarmichael 2047) hc)
    · decide
    · exact False.elim ((by rw [Nat.isCarmichael_iff_korselt_primeFactorsList]; decide +kernel :
          ¬ Nat.IsCarmichael 2701) hc)
    · decide
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact Nat.isCarmichael_561
    · exact Nat.isCarmichael_1105
    all_goals rw [Nat.isCarmichael_iff_korselt_primeFactorsList]; decide +kernel

end MetaMathlibExt
