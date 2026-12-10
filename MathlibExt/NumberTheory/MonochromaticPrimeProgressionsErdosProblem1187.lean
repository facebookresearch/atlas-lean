/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Monochromatic progressions of primes (Erdős Problem 1187)

Erdős Problem 1187: let `k ≥ 3`. In any finite colouring of the integers, are there monochromatic
arithmetic progressions of primes of length `k`? Are there monochromatic arithmetic progressions of
length `k` whose common difference is a prime?
-/

module

import MathlibExt.NumberTheory.GreenTao
public import MathlibExt.Combinatorics.AP.Basic

@[expose] public section

namespace MathlibExt.NumberTheory.MonochromaticPrimeProgressionsErdosProblem1187Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1187, https://www.erdosproblems.com/1187 (status
SOLVED). UnsolvedMath record UM-30007228 (`EP-1187`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A finite colouring is a map `ℤ → Fin r`. A `k`-term progression is a set of `k` integers in
arithmetic progression (MathlibExt's `Set.IsAPOfLength`); the first question is read for every `k ≥
3`. Only the first question is stated: the source calls the answer to the second trivially no
(colour by residue modulo `4`; no two integers at a prime distance share a colour), so it is not a
wanted theorem. Compared with the formal-conjectures statement `ErdosProblems/1187.lean` (equivalent
to `erdos_1187.parts.i`; no code imported).
-/

/-- Erdős Problem 1187, first question: for every `k ≥ 3`, every colouring of the integers with
finitely many colours has a monochromatic `k`-term arithmetic progression of primes
(`Set.IsAPOfLength`: a set of `k` integers `a, a + d, …, a + (k - 1) d`). -/
def monochromaticPrimeProgressions : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (r : ℕ) (c : ℤ → Fin r), ∃ S : Set ℤ, S.IsAPOfLength k ∧
    (∀ n ∈ S, ∃ p : ℕ, p.Prime ∧ (p : ℤ) = n) ∧ ∃ γ : Fin r, ∀ n ∈ S, c n = γ

/--
**Every finite colouring has monochromatic progressions of primes.** For every $k \ge 3$ and every
colouring of the integers with finitely many colours there is a monochromatic set of $k$ primes in
arithmetic progression.

This resolves
[Erdős Problem 1187 (monochromatic progressions of primes)](monochromatic-prime-progressions.md),
the statement recorded as a proposition, in the affirmative; the resolution is due to Green and Tao
(2008), cited under Sources.

The statement above is proved in the library and was checked independently by the maintainers on
10 December 2026 (all checks passed).

Source: T. F. Bloom, Erdős Problems, Problem #1187, https://www.erdosproblems.com/1187.

Source: B. Green and T. Tao, The primes contain arbitrarily long arithmetic progressions, Ann. of
Math. (2) 167 (2008), 481–547, Theorem 1.2, https://doi.org/10.4007/annals.2008.167.481.
-/
public theorem monochromaticPrimeProgressions_holds : monochromaticPrimeProgressions := by
  intro k _hk r c
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (c 0).isLt (Nat.not_lt_zero _)
  obtain ⟨a, d, hd, γ, h⟩ :=
    MathlibExt.NumberTheory.GreenTao.green_tao_monochromatic k hr (fun n : ℕ => c n)
  have hcast : ∀ n : ℕ, ((a + n * d : ℕ) : ℤ) = (a : ℤ) + n • (d : ℤ) := by
    intro n
    simp
  have hinj : Function.Injective (fun n : Fin k => (a : ℤ) + (n : ℕ) • (d : ℤ)) := by
    intro x y hxy
    simp only [nsmul_eq_mul] at hxy
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hd' (add_left_cancel hxy))
  refine ⟨{(a : ℤ) + n • (d : ℤ) | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))},
    ⟨(a : ℤ), (d : ℤ), ?_, rfl⟩, ?_, γ, ?_⟩
  · have hS : {(a : ℤ) + n • (d : ℤ) | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} =
        Set.range (fun n : Fin k => (a : ℤ) + (n : ℕ) • (d : ℤ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_range, Nat.cast_lt]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hn⟩, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n, n.isLt, rfl⟩
    rw [hS, ENat.card_congr (Equiv.ofInjective _ hinj).symm, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  · rintro x ⟨n, hn, rfl⟩
    exact ⟨a + n * d, (h n (by exact_mod_cast hn)).1, hcast n⟩
  · rintro x ⟨n, hn, rfl⟩
    rw [← hcast n]
    exact (h n (by exact_mod_cast hn)).2

end MathlibExt.NumberTheory.MonochromaticPrimeProgressionsErdosProblem1187Wanted
