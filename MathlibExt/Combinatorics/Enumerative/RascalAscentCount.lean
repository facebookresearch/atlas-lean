/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RascalNumbers
public import MathlibExt.Combinatorics.Enumerative.RascalWords
import Mathlib.Data.Fintype.Prod
import MathlibExt.Combinatorics.Enumerative.RascalAscentEnumeration

/-!
# Rascal numbers count ascent sequences avoiding 001 and 210

For natural numbers `n` and `k`, the Rascal number `R(n, k)` counts the ascent sequences of
length `n + 1` with exactly `k` ascents that avoid both `001` and `210`. When `k ≤ n`,
the word without a drop contributes one, and each other word is uniquely specified by
its run length at `k` and the smaller letter after the drop. When `k > n`, the count is zero.

## References

* Amelia Gibbs and Brian K. Miceli, *Two Combinatorial Interpretations of Rascal Numbers*,
  Journal of Integer Sequences 27 (2024), Article 24.8.2, pp. 1–21, Lemma 16 and Theorem 17.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

/-- **Ascent sequences avoiding 001 and 210 are counted by Rascal numbers.** For all natural
numbers $n$ and $k$, the number of ascent sequences of length $n + 1$ with exactly $k$ ascents
that avoid the patterns $001$ and $210$ equals the Rascal number $R_{n,k}$, which is
$k(n-k) + 1$ when $k \le n$ and $0$ when $k > n$.

Source: Amelia Gibbs and Brian K. Miceli, "Two Combinatorial
Interpretations of Rascal Numbers", Theorem 17. -/
public theorem apkCard_succ_eq_rascalZ (n k : ℕ) :
    (apkCard (n + 1) k : ℤ) = rascalZ (n : ℤ) (k : ℤ) := by
  rw [apkCard_succ_eq_card_image]
  by_cases hkn : k ≤ n
  · let word (p : Fin (n - k) × Fin k) :=
      List.range k ++ List.replicate (p.1.val + 1) k ++
        List.replicate (n - k - p.1.val) p.2.val
    have last_word (p : Fin (n - k) × Fin k) : (word p).getLast? = some p.2.val := by
      have h := p.1.isLt
      simp [word, List.getLast?_replicate, show n - k - p.1.val ≠ 0 by omega]
    have count_word (p : Fin (n - k) × Fin k) : (word p).count k = p.1.val + 1 := by
      have h : p.2.val ≠ k := p.2.isLt.ne
      simp [word, List.count_append, List.count_replicate, h,
        List.count_eq_zero_of_not_mem (show k ∉ List.range k by simp)]
    have hinj : Function.Injective word := by
      intro p q h
      have hlast := congrArg List.getLast? h
      have hcount := congrArg (List.count k) h
      rw [last_word, last_word, Option.some.injEq] at hlast
      rw [count_word, count_word] at hcount
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext hlast)
    have hnot : List.range k ++ List.replicate (n + 1 - k) k ∉ Finset.univ.image word := by
      intro h
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
      have hlast := congrArg List.getLast? hp
      have hk : n + 1 - k ≠ 0 := by omega
      simp [last_word, List.getLast?_replicate, hk, p.2.isLt.ne] at hlast
    rw [ite_eq_left hkn]
    change ((insert _ (Finset.univ.image word)).card : ℤ) = _
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj]
    simp [rascalZ, hkn, Int.ofNat_sub hkn, mul_comm]
  · simp [rascalZ, hkn]

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
