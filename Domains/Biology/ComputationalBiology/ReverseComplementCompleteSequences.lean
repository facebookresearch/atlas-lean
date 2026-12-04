/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ArrayDNASynthesis
public import MathlibExt.Combinatorics.Words.ReverseComplementComplete
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Optimal reverse-complement-complete DNA sequences

A double-stranded DNA sequence shows every `k`-mer of one strand together with its reverse
complement on the other, so a probe library covers all `k`-mers once each `k`-mer or its reverse
complement occurs. Over the bases `A, C, G, T` (`ArrayDNASynthesis.Base`) with the complement
`A ↔ T`, `C ↔ G`, a sequence with `t` windows of length `k` is read off `u : ℕ → Base` at the
positions `0, …, t + k - 2`, and it is reverse-complement complete (RC complete) of order `k` when
every `k`-mer or its reverse complement is one of its windows. `optimalLength k` is the least
number of windows of such a sequence.

## Main results

* `natCard_palindromes_odd`, `natCard_palindromes_even`: there is no palindromic `k`-mer for odd
  `k`, and there are `4 ^ m` palindromic `2 * m`-mers.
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
open ArrayDNASynthesis (Base)

/-- **Optimal length of RC complete DNA sequences.** For a natural number `k`, the least number
of windows of a reverse-complement-complete DNA sequence of order `k` under the base complement
`A ↔ T`, `C ↔ G`: `minLength Base.complement k`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (optimal
RC complete sequence) and Section 3.1 (Proposition 1). -/
noncomputable def optimalLength (k : ℕ) : ℕ := minLength Base.complement k

private instance instFintypeBase : Fintype Base :=
  ⟨{.A, .C, .G, .T}, fun b => by cases b <;> simp⟩

private instance : Nonempty Base := ⟨.A⟩

private theorem card_base : Fintype.card Base = 4 := rfl

private theorem complement_ne (b : Base) : b.complement ≠ b := by
  cases b <;> decide

private theorem natCard_eq (k : ℕ) :
    Nat.card {x : Fin k → Base // rc Base.complement x = x} =
      (palindromes Base.complement k).card := by
  rw [Nat.card_eq_fintype_card, palindromes, Fintype.card_subtype]

/-- **No palindromic DNA word of odd length.** For every natural number `m`, no DNA word of length
`2 * m + 1` equals its reverse complement under the base complement.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1, proof of
Proposition 1. -/
theorem natCard_palindromes_odd (m : ℕ) :
    Nat.card {x : Fin (2 * m + 1) → Base // rc Base.complement x = x} = 0 := by
  rw [natCard_eq, card_palindromes_odd complement_ne]

/-- **Number of palindromic DNA words of even length.** For every natural number `m`, there are
exactly `4 ^ m` DNA words of length `2 * m` that equal their reverse complement under the base
complement.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1, proof of
Proposition 1. -/
theorem natCard_palindromes_even (m : ℕ) :
    Nat.card {x : Fin (2 * m) → Base // rc Base.complement x = x} = 4 ^ m := by
  rw [natCard_eq, card_palindromes_even Base.complement_involutive, card_base]

/-- **Lower bound for RC complete DNA sequences.** Let `k` and `t` be natural numbers and
`u : ℕ → Base`. If the DNA sequence with `t` windows of length `k` read off `u` is
reverse-complement complete, then `4 ^ k + P ≤ 2 * t`, where `P` is the number of DNA words of
length `k` that equal their reverse complement.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1,
Proposition 1, Eq. (1). -/
theorem four_pow_add_le_two_mul {k t : ℕ} {u : ℕ → Base}
    (h : IsRCComplete Base.complement k t u) :
    4 ^ k + Nat.card {x : Fin k → Base // rc Base.complement x = x} ≤ 2 * t := by
  rw [natCard_eq, ← card_base]
  exact card_pow_add_card_palindromes_le Base.complement_involutive h

private theorem optimalLength_mem (k : ℕ) :
    ∃ u : ℕ → Base, IsRCComplete Base.complement k (optimalLength k) u := by
  obtain ⟨t, u, h⟩ := exists_isRCComplete Base.complement k
  exact Nat.sInf_mem (s := {t | ∃ u : ℕ → Base, IsRCComplete Base.complement k t u}) ⟨t, u, h⟩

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
be natural numbers and `u : ℕ → Base` such that the DNA sequence with `t` windows of length `k`
read off `u` is reverse-complement complete. Then `2 * t = 4 ^ k` exactly when the windows of the
sequence and the windows of its reverse complement, two paths in the de Bruijn graph of order
`k - 1`, form together a list without repetition that contains every DNA word of length `k`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2,
Theorem 1. -/
theorem two_mul_eq_four_pow_iff {k t : ℕ} {u : ℕ → Base}
    (h : IsRCComplete Base.complement k t u) :
    2 * t = 4 ^ k ↔
      (windows k t u ++ windows k t (rcSeq Base.complement k t u)).Nodup ∧
        ∀ x, x ∈ windows k t u ++ windows k t (rcSeq Base.complement k t u) := by
  rw [← card_base]
  exact two_mul_eq_card_pow_iff Base.complement_involutive h

/-- **Optimal DNA length for odd order.** For every natural number `m`, the optimal length of
the reverse-complement-complete DNA sequences of order `2 * m + 1` satisfies
`2 * optimalLength (2 * m + 1) = 4 ^ (2 * m + 1)`: the lower bound `4 ^ k / 2` is attained.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1
(Proposition 1) and Section 3.2 (Theorem 2). -/
theorem two_mul_optimalLength_odd (m : ℕ) :
    2 * optimalLength (2 * m + 1) = 4 ^ (2 * m + 1) := by
  rw [← card_base]
  exact two_mul_minLength_odd Base.complement_involutive complement_ne m

/-- **Strict DNA bound for even order at least four.** For every natural number `m ≥ 2`,
`4 ^ (2 * m) + 4 ^ m < 2 * optimalLength (2 * m)`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1 (remark
after Proposition 1), Section 3.3 (opening) and Section 4 (Table 1). -/
theorem four_pow_add_lt_two_mul_optimalLength_even {m : ℕ} (hm : 2 ≤ m) :
    4 ^ (2 * m) + 4 ^ m < 2 * optimalLength (2 * m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨u, hu⟩ := optimalLength_mem (2 * (n + 1))
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hu ⊢
  have := card_pow_add_lt_two_mul_even Base.complement_involutive complement_ne
    (x := .A) (y := .C) (by decide) (by decide) (n := n) (by omega) hu
  rwa [card_base] at this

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
    refine ⟨fun n => [Base.A, .A, .C, .A, .G, .C, .C, .G, .A, .T, .A].getD n .A, ?_⟩
    unfold IsRCComplete
    decide
  omega

end Domains.Biology.ComputationalBiology.ReverseComplementCompleteSequences
