/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BalancingRepdigit
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.LinearCombination

/-!
# Lucas-balancing numbers that are differences of two repdigits

This file proves `MetaMathlibExt.lucasBalancingNum_repdigitDiff`: for every natural number
$k \ge 2$, if the Lucas-balancing number $C_k$ is a difference of two repdigits, then $C_k = 3$
or $C_k = 17$.

If $C_k = A - B$ with repdigits $9A = a(10^m - 1)$ and $9B = b(10^n - 1)$, then
$9C_k = a(10^m - 1) - b(10^n - 1)$. Modulo $24640$ the sequence $9C_k$ has period $24$, and for
exponents at least $6$ the powers of ten have period $6$. A finite check over the digits and the
representatives of the exponents shows that only exponents $m, n < 6$ survive, and then $9C_k$
equals $9$, $27$ or $153$. Since $C_k \ge 3$ for $k \ge 2$, this leaves $C_k = 3$ or $C_k = 17$.

## References

* Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
  Repdigits*, INTEGERS 25 (2025), Article A15, Theorem 3.
-/

namespace MetaMathlibExt

namespace lucasBalancingNum_repdigitDiff

/-- The possible residues of nine times a Lucas-balancing number modulo $24640$. -/
private theorem scaled_residue (k : ℕ) :
    (9 * lucasBalancingNum k) % 24640 ∈
      ([9, 27, 153, 891, 3929, 5193, 5627, 12347, 13211, 17947] : List ℤ) := by
  let r : ℕ → ℤ := fun n =>
    ([27, 9, 27, 153, 891, 5193, 5627, 3929, 17947, 5193, 13211, 153,
      12347, 9, 12347, 153, 13211, 5193, 17947, 3929, 5627, 5193, 891, 153] : List ℤ)[n % 24]!
  have step : ∀ i : Fin 24, 6 * r (i.val + 1) - r i.val ≡ r (i.val + 2) [ZMOD 24640] := by
    decide +kernel
  have hr (n : ℕ) : 9 * lucasBalancingNum n ≡ r n [ZMOD 24640] := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n ih₀ ih₁ =>
      calc
        9 * lucasBalancingNum (n + 2) =
            6 * (9 * lucasBalancingNum (n + 1)) - 9 * lucasBalancingNum n := by
          rw [lucasBalancingNum]; ring
        _ ≡ 6 * r (n + 1) - r n [ZMOD 24640] := (ih₁.mul_left 6).sub ih₀
        _ ≡ r (n + 2) [ZMOD 24640] := by
          simpa only [r, Nat.add_mod, Nat.mod_mod] using
            step ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  have hlist : ∀ i : Fin 24, r i.val % 24640 ∈
      ([9, 27, 153, 891, 3929, 5193, 5627, 12347, 13211, 17947] : List ℤ) := by
    decide +kernel
  rw [(hr k).eq]
  simpa only [r, Nat.mod_mod] using hlist ⟨k % 24, Nat.mod_lt _ (by decide)⟩

/-- Nine times the difference of the repdigits with digits `a`, `b` and lengths `i`, `j`. -/
private def diff (a b i j : ℕ) : ℤ :=
  a * ((10 : ℤ) ^ i - 1) - b * ((10 : ℤ) ^ j - 1)

private theorem diff_congr {M : ℤ} {m n i j : ℕ} (a b : ℕ)
    (hi : (10 : ℤ) ^ m ≡ 10 ^ i [ZMOD M]) (hj : (10 : ℤ) ^ n ≡ 10 ^ j [ZMOD M]) :
    diff a b m n ≡ diff a b i j [ZMOD M] :=
  ((hi.sub_right 1).mul_left a).sub ((hj.sub_right 1).mul_left b)

/-- Modulo $24640$, only differences of short repdigits equal to $9$, $27$ or $153$ survive. -/
private theorem sieve :
    ∀ (a b : Fin 10) (i j : Fin 12), 0 < a.val → 0 < b.val → 0 < i.val → 0 < j.val →
      diff a b i j % 24640 ∈
        ([9, 27, 153, 891, 3929, 5193, 5627, 12347, 13211, 17947] : List ℤ) →
      i.val < 6 ∧ j.val < 6 ∧
        (diff a b i j = 9 ∨ diff a b i j = 27 ∨ diff a b i j = 153) := by
  decide +kernel

/-- From index $2$ on, the Lucas-balancing numbers are at least $3$ and nondecreasing. -/
private theorem three_le_and_le (n : ℕ) :
    3 ≤ lucasBalancingNum (n + 2) ∧ lucasBalancingNum (n + 2) ≤ lucasBalancingNum (n + 3) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 3 = n + 4 by omega]
    have e : lucasBalancingNum (n + 4) =
        6 * lucasBalancingNum (n + 3) - lucasBalancingNum (n + 2) := rfl
    exact ⟨by omega, by omega⟩

end lucasBalancingNum_repdigitDiff

open lucasBalancingNum_repdigitDiff in
/-- **Lucas-balancing numbers that are differences of two repdigits.** For every natural
number $k \ge 2$, if the Lucas-balancing number $C_k$ is a difference of two repdigits, then
$C_k = 3$ or $C_k = 17$.

Both values occur: $C_2 = 3 = 11 - 8$ and $C_3 = 17 = 22 - 5$. The hypothesis $k \ge 2$ excludes
$C_1 = 1 = 2 - 1$.

Source: Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
Repdigits*, INTEGERS 25 (2025), Article A15, Theorem 3 (`integers-2025-A15-thm-3`). -/
public theorem lucasBalancingNum_repdigitDiff (k : ℕ) (hk : 2 ≤ k)
    (h : IsRepdigitDiff (lucasBalancingNum k).toNat) :
    lucasBalancingNum k = 3 ∨ lucasBalancingNum k = 17 := by
  obtain ⟨A, B, ⟨a, m, ha, ha', hm, hA⟩, ⟨b, n, hb, hb', hn, hB⟩, hAB⟩ := h
  have h3 : 3 ≤ lucasBalancingNum k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (three_le_and_le l).1
  have eqn : 9 * lucasBalancingNum k = diff a b m n := by
    unfold diff
    have hm' : 1 ≤ (10 : ℕ) ^ m := Nat.one_le_pow _ _ (by decide)
    have hn' : 1 ≤ (10 : ℕ) ^ n := Nat.one_le_pow _ _ (by decide)
    have hA' := congrArg (Nat.cast : ℕ → ℤ) hA
    have hB' := congrArg (Nat.cast : ℕ → ℤ) hB
    have hAB' := congrArg (Nat.cast : ℕ → ℤ) hAB
    have h0 : 0 ≤ lucasBalancingNum k := by omega
    push_cast [Nat.cast_sub hm', Nat.cast_sub hn', Int.toNat_of_nonneg h0] at hA' hB' hAB'
    linear_combination hA' - hB' - 9 * hAB'
  have per : Function.Periodic (fun t : ℕ => (10 : ℤ) ^ (6 + t) % 24640) 6 := by
    intro t
    change (10 : ℤ) ^ (6 + (t + 6)) ≡ 10 ^ (6 + t) [ZMOD 24640]
    rw [show 6 + (t + 6) = 12 + t by omega, pow_add _ 12 t, pow_add _ 6 t]
    exact (show (10 : ℤ) ^ 12 ≡ 10 ^ 6 [ZMOD 24640] by decide).mul_right _
  let i := if m < 6 then m else 6 + (m - 6) % 6
  let j := if n < 6 then n else 6 + (n - 6) % 6
  have hi : i < 12 ∧ 0 < i ∧ (i < 6 → m = i) := by
    dsimp [i]
    split_ifs <;> have := Nat.mod_lt (m - 6) (by decide : 0 < 6) <;> omega
  have hj : j < 12 ∧ 0 < j ∧ (j < 6 → n = j) := by
    dsimp [j]
    split_ifs <;> have := Nat.mod_lt (n - 6) (by decide : 0 < 6) <;> omega
  have hxi : (10 : ℤ) ^ m ≡ 10 ^ i [ZMOD 24640] := by
    dsimp [i]
    split_ifs with hs
    · exact .rfl
    · have e : m = 6 + (m - 6) := by omega
      rw [e, Nat.add_sub_cancel_left]
      exact (per.map_mod_nat (m - 6)).symm
  have hxj : (10 : ℤ) ^ n ≡ 10 ^ j [ZMOD 24640] := by
    dsimp [j]
    split_ifs with hs
    · exact .rfl
    · have e : n = 6 + (n - 6) := by omega
      rw [e, Nat.add_sub_cancel_left]
      exact (per.map_mod_nat (n - 6)).symm
  have hmem := scaled_residue k
  rw [eqn, (diff_congr a b hxi hxj).eq] at hmem
  obtain ⟨hi6, hj6, hval⟩ :=
    sieve ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨i, hi.1⟩ ⟨j, hj.1⟩ ha hb hi.2.1 hj.2.1 hmem
  simp only at hi6 hj6 hval
  rw [hi.2.2 hi6, hj.2.2 hj6] at eqn
  omega

end MetaMathlibExt
