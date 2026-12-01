/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors

/-!
# Weighted perfect numbers

Ross allows a weight from a fixed set of integers on each proper divisor greater than one.
A presentation remains valid when its weight set is enlarged, giving inclusions for arbitrary
unions and intersections of weight sets (also for negative integers in the signed definition).

## References

* Tyler Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*,
  Journal of Integer Sequences 27 (2024), Article 24.7.5, §1 (p. 2), Examples 1–2 (pp. 2–3),
  and Propositions 3–4 (pp. 3–4, Proposition 4 on p. 4).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf
-/

namespace MetaMathlibExt

@[expose] public section

/-- An integer `n` with `|n| > 1` is `S`-perfect (of the first kind) if
`n = 1 + ∑ λ_d * d`, the sum over the positive divisors `d` of `n` with
`1 < d < |n|`, with every weight `λ_d ∈ S`. The set `𝒫(S)` of the paper is
`{n | IsSPerfect S n}`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Section 1 (definition of `S`-perfect numbers of the first
kind). -/
public def IsSPerfect (S : Set ℤ) (n : ℤ) : Prop :=
  1 < n.natAbs ∧ ∃ lam : ℕ → ℤ, (∀ d ∈ n.natAbs.properDivisors.erase 1, lam d ∈ S) ∧
    n = 1 + ∑ d ∈ n.natAbs.properDivisors.erase 1, lam d * d

/-- Characteristic example: `6 = 1 + 2 + 3` is `{1}`-perfect (an ordinary
perfect number).

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Example 2 (`S = {1}`). -/
public theorem isSPerfect_one_six : IsSPerfect {1} 6 := by
  refine ⟨by decide, fun _ => 1, fun _ _ => rfl, ?_⟩
  decide

/-- Characteristic example: `12 = 1 - 2 + 3 + 4 + 6` is `{-1, 1}`-perfect.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Example 2 (`S = {-1, 1}`). -/
public theorem isSPerfect_neg_one_one_twelve : IsSPerfect {-1, 1} 12 := by
  refine ⟨by decide, fun d => if d = 2 then -1 else 1, ?_, ?_⟩
  · intro d _
    by_cases h : d = 2 <;> simp [h]
  · decide

/-- Characteristic non-example: a prime `p` is not `S`-perfect for any `S`,
since the defining sum is empty.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Proposition 3 (the prime-power case with exponent one). -/
public theorem not_isSPerfect_prime (S : Set ℤ) {p : ℕ} (hp : p.Prime) :
    ¬ IsSPerfect S p := by
  rintro ⟨-, lam, -, h⟩
  have : (p : ℤ).natAbs.properDivisors.erase 1 = ∅ := by
    rw [Int.natAbs_natCast, Nat.Prime.properDivisors hp]
    simp
  rw [this, Finset.sum_empty] at h
  have := hp.two_le
  omega

/-- Monotonicity of `𝒫(S)` under unions and intersections of weight sets.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Proposition 4 (`jis-2024-24.7.5-prop-4`). -/
public theorem iUnion_setOf_isSPerfect_subset_and_setOf_isSPerfect_iInter_subset
    {ι : Type*} (S : ι → Set ℤ) :
    (⋃ i, {n : ℤ | IsSPerfect (S i) n}) ⊆ {n : ℤ | IsSPerfect (⋃ i, S i) n} ∧
    {n : ℤ | IsSPerfect (⋂ i, S i) n} ⊆ ⋂ i, {n : ℤ | IsSPerfect (S i) n} := by
  constructor
  · intro n hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
    obtain ⟨h, lam, hmem, hsum⟩ := hi
    exact ⟨h, lam, fun d hd => Set.mem_iUnion.mpr ⟨i, hmem d hd⟩, hsum⟩
  · intro n hn
    obtain ⟨h, lam, hmem, hsum⟩ := hn
    exact Set.mem_iInter.mpr fun i => ⟨h, lam, fun d hd => Set.mem_iInter.mp (hmem d hd) i, hsum⟩

end

end MetaMathlibExt
