/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import MathlibExt.Combinatorics.Words.ReverseComplementComplete
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Optimal reverse-complement-complete DNA sequences

A double-stranded DNA sequence shows every `k`-mer of one strand together with its reverse
complement on the other, so a probe library covers all `k`-mers once each `k`-mer or its reverse
complement occurs. The bases `A, C, G, T` are encoded as `0, 1, 2, 3 : Fin 4`, with the
Watson–Crick complement `BidirectedDeBruijn.dnaComplement` (`A ↔ T`, `C ↔ G`) of
`Cslib.Bioinformatics.Assembly.BidirectedDeBruijn`. A sequence with `t` windows of length `k` is
read off `u : ℕ → Fin 4` at the positions `0, …, t + k - 2`, and it is reverse-complement
complete (RC complete) of order `k` when every `k`-mer or its reverse complement is one of its
windows. `optimalLength k` is the least number of windows of such a sequence.

## Main results

* `natCard_palindromes_even`: there are `4 ^ m` palindromic `2 * m`-mers. That no `k`-mer of
  odd order is palindromic is `BidirectedDeBruijn.rc_ne_of_odd`, stated for list words.
* `four_pow_add_le_two_mul`, `four_pow_le_two_mul_optimalLength_odd`,
  `four_pow_add_le_two_mul_optimalLength_even`: an RC complete sequence has
  `4 ^ k + P ≤ 2 * t`, where `P` is the number of palindromic `k`-mers.
* `two_mul_eq_four_pow_iff`: an RC complete sequence has `2 * t = 4 ^ k` exactly when the windows
  of the sequence and of its reverse complement, two paths in the de Bruijn graph of order
  `k - 1`, are together without repetition and cover every `k`-mer.
* `two_mul_optimalLength_odd`: for odd `k`, `2 * optimalLength k = 4 ^ k`.
* `four_pow_add_lt_two_mul_optimalLength_even`, `optimalLength_two`: for even `k ≥ 4` the lower
  bound is strict, while `optimalLength 2 = 10` attains it.

The generic statements over any finite alphabet with a fixed-point-free complement are in
`MetaMathlibExt.ReverseComplement`.

Source: Y. Orenstein and R. Shamir, "Design of shortest double-stranded DNA sequences covering
all k-mers with applications to protein-binding microarrays and synthetic enhancers",
*Bioinformatics* 29 (2013), i71–i79, doi:10.1093/bioinformatics/btt230, PMC3694677: Section 2
(definitions), Section 3.1 (Proposition 1), Section 3.2 (Theorems 1 and 2), Section 3.3 and
Section 4 (Table 1).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ReverseComplementCompleteSequences

open MetaMathlibExt.ReverseComplement InfiniteWord
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn
  (dnaComplement dnaComplement_involutive dnaComplement_ne)

/-- **Optimal length of RC complete DNA sequences.** For a natural number `k`, the least number
of windows of a reverse-complement-complete DNA sequence of order `k`, with the bases
`A, C, G, T` encoded as `0, 1, 2, 3 : Fin 4` and the complement `dnaComplement`
(`A ↔ T`, `C ↔ G`): `minLength dnaComplement k`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (optimal
RC complete sequence) and Section 3.1 (Proposition 1). -/
noncomputable def optimalLength (k : ℕ) : ℕ := minLength dnaComplement k

private theorem natCard_eq (k : ℕ) :
    Nat.card {x : Fin k → Fin 4 // rc dnaComplement x = x} =
      (palindromes dnaComplement k).card := by
  rw [Nat.card_eq_fintype_card, palindromes, Fintype.card_subtype]

/-- **Number of palindromic DNA words of even length.** For every natural number `m`, there are
exactly `4 ^ m` DNA words of length `2 * m` that equal their reverse complement under
`dnaComplement`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1, proof of
Proposition 1. -/
theorem natCard_palindromes_even (m : ℕ) :
    Nat.card {x : Fin (2 * m) → Fin 4 // rc dnaComplement x = x} = 4 ^ m := by
  rw [natCard_eq, card_palindromes_even dnaComplement_involutive, Fintype.card_fin]

/-- **Lower bound for RC complete DNA sequences.** Let `k` and `t` be natural numbers and
`u : ℕ → Fin 4`. If the DNA sequence with `t` windows of length `k` read off `u` is
reverse-complement complete, then `4 ^ k + P ≤ 2 * t`, where `P` is the number of DNA words of
length `k` that equal their reverse complement.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1,
Proposition 1, Eq. (1). -/
theorem four_pow_add_le_two_mul {k t : ℕ} {u : ℕ → Fin 4}
    (h : IsRCComplete dnaComplement k t u) :
    4 ^ k + Nat.card {x : Fin k → Fin 4 // rc dnaComplement x = x} ≤ 2 * t := by
  rw [natCard_eq]
  have := card_pow_add_card_palindromes_le dnaComplement_involutive h
  rwa [Fintype.card_fin] at this

private theorem optimalLength_mem (k : ℕ) :
    ∃ u : ℕ → Fin 4, IsRCComplete dnaComplement k (optimalLength k) u := by
  obtain ⟨t, u, h⟩ := exists_isRCComplete dnaComplement k
  exact Nat.sInf_mem (s := {t | ∃ u : ℕ → Fin 4, IsRCComplete dnaComplement k t u}) ⟨t, u, h⟩

/-- **Lower bound on the optimal DNA length, odd order.** For every natural number `m`,
`4 ^ (2 * m + 1) ≤ 2 * optimalLength (2 * m + 1)`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1,
Proposition 1, Eq. (1). -/
theorem four_pow_le_two_mul_optimalLength_odd (m : ℕ) :
    4 ^ (2 * m + 1) ≤ 2 * optimalLength (2 * m + 1) := by
  obtain ⟨u, hu⟩ := optimalLength_mem (2 * m + 1)
  have := four_pow_add_le_two_mul hu
  omega

/-- **Lower bound on the optimal DNA length, even order.** For every natural number `m`,
`4 ^ (2 * m) + 4 ^ m ≤ 2 * optimalLength (2 * m)`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1,
Proposition 1, Eq. (1). -/
theorem four_pow_add_le_two_mul_optimalLength_even (m : ℕ) :
    4 ^ (2 * m) + 4 ^ m ≤ 2 * optimalLength (2 * m) := by
  obtain ⟨u, hu⟩ := optimalLength_mem (2 * m)
  have := four_pow_add_le_two_mul hu
  rwa [natCard_palindromes_even] at this

/-- **The DNA sequences that attain the bound are the covering pairs of paths.** Let `k` and `t`
be natural numbers and `u : ℕ → Fin 4` such that the DNA sequence with `t` windows of length `k`
read off `u` is reverse-complement complete. Then `2 * t = 4 ^ k` exactly when the windows of the
sequence and the windows of its reverse complement, two paths in the de Bruijn graph of order
`k - 1`, form together a list without repetition that contains every DNA word of length `k`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2,
Theorem 1. -/
theorem two_mul_eq_four_pow_iff {k t : ℕ} {u : ℕ → Fin 4}
    (h : IsRCComplete dnaComplement k t u) :
    2 * t = 4 ^ k ↔
      (windows k t u ++ windows k t (rcSeq dnaComplement k t u)).Nodup ∧
        ∀ x, x ∈ windows k t u ++ windows k t (rcSeq dnaComplement k t u) := by
  have := two_mul_eq_card_pow_iff dnaComplement_involutive h
  rwa [Fintype.card_fin] at this

/-- **Optimal DNA length for odd order.** For every natural number `m`, the optimal length of
the reverse-complement-complete DNA sequences of order `2 * m + 1` satisfies
`2 * optimalLength (2 * m + 1) = 4 ^ (2 * m + 1)`: the lower bound `4 ^ k / 2` is attained.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1
(Proposition 1) and Section 3.2 (Theorem 2). -/
theorem two_mul_optimalLength_odd (m : ℕ) :
    2 * optimalLength (2 * m + 1) = 4 ^ (2 * m + 1) := by
  have := two_mul_minLength_odd dnaComplement_involutive dnaComplement_ne m
  rw [Fintype.card_fin] at this
  exact this

/-- **Strict DNA bound for even order at least four.** For every natural number `m ≥ 2`,
`4 ^ (2 * m) + 4 ^ m < 2 * optimalLength (2 * m)`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1 (remark
after Proposition 1), Section 3.3 (opening) and Section 4 (Table 1). -/
theorem four_pow_add_lt_two_mul_optimalLength_even {m : ℕ} (hm : 2 ≤ m) :
    4 ^ (2 * m) + 4 ^ m < 2 * optimalLength (2 * m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨u, hu⟩ := optimalLength_mem (2 * (n + 1))
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hu ⊢
  have := card_pow_add_lt_two_mul_even dnaComplement_involutive dnaComplement_ne
    (x := 0) (y := 1) (by decide) (by decide) (n := n) (by omega) hu
  rwa [Fintype.card_fin] at this

/-- **Optimal DNA length for order two.** The optimal length of the
reverse-complement-complete DNA sequences of order `2` is `optimalLength 2 = 10`, which attains
the lower bound `(4 ^ 2 + 4) / 2`; the sequence `AACAGCCGATA`, with `10` windows of length `2`,
is reverse-complement complete.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 4 (Table 1,
column `k = 2`). -/
theorem optimalLength_two : optimalLength 2 = 10 := by
  have hlow := four_pow_add_le_two_mul_optimalLength_even 1
  simp only [Nat.mul_one, Nat.pow_one, Nat.reducePow] at hlow
  have hup : optimalLength 2 ≤ 10 := by
    apply Nat.sInf_le
    refine ⟨fun n => ([0, 0, 1, 0, 2, 1, 1, 2, 0, 3, 0] : List (Fin 4)).getD n 0, ?_⟩
    unfold IsRCComplete
    decide
  omega

end Domains.Biology.ComputationalBiology.ReverseComplementCompleteSequences
