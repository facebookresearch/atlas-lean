/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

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

/-! ## Doubling signed perfect numbers

For a `{-1, 1}`-perfect integer `n`, including negative `n`, the presentation can be rewritten
as a zero sum over all divisors of `|n|`. The coefficient of `1` is `1`, and the coefficient of
`|n|` is `-sign n`. Doubling preserves such a signed sum and the required endpoint coefficients.

## References

* Tyler Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*,
  Journal of Integer Sequences 27 (2024), Article 24.7.5, pp. 1–11, Section 1 (definition on p. 2,
  Example 2 and Proposition 3 on p. 3), and Lemmas 13–14 (p. 9).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf
-/

private theorem sum_divisors_eq_endpoints {N : ℕ} (hN : 1 < N) (c : ℕ → ℤ) :
    ∑ d ∈ N.divisors, c d * (d : ℤ) =
      c N * (N : ℤ) + (c 1 + ∑ d ∈ N.properDivisors.erase 1, c d * (d : ℤ)) := by
  have h1 := Nat.one_mem_properDivisors_iff_one_lt.mpr hN
  rw [← Nat.cons_self_properDivisors (by omega : N ≠ 0), Finset.sum_cons,
    ← Finset.add_sum_erase _ _ h1, Nat.cast_one, mul_one]

/-- **Zero signed divisor sum for `{-1, 1}`-perfect numbers.** An integer with `|n| > 1` is
`{-1, 1}`-perfect exactly when its positive divisors admit coefficients `-1` or `1` whose
weighted sum is zero, with coefficient `1` at `1` and `-sign n` at `|n|`. -/
public theorem isSPerfect_neg_one_one_iff_signed_divisor_sum_zero (n : ℤ) :
    IsSPerfect {-1, 1} n ↔ 1 < n.natAbs ∧ ∃ c : ℕ → ℤ,
      (∀ d ∈ n.natAbs.divisors, c d = -1 ∨ c d = 1) ∧
      c 1 = 1 ∧ c n.natAbs = -n.sign ∧ ∑ d ∈ n.natAbs.divisors, c d * (d : ℤ) = 0 := by
  constructor
  · rintro ⟨hN, lam, hmem, hsum⟩
    let c (d : ℕ) : ℤ := if d = 1 then 1 else if d = n.natAbs then -n.sign else lam d
    have hc1 : c 1 = 1 := by simp [c]
    have hcN : c n.natAbs = -n.sign := by simp [c, (ne_of_gt hN)]
    have hn : n ≠ 0 := by
      intro hn
      simp [hn] at hN
    refine ⟨hN, c, ?_, hc1, hcN, ?_⟩
    · intro d hd
      by_cases hd1 : d = 1
      · exact Or.inr (hd1 ▸ hc1)
      by_cases hdN : d = n.natAbs
      · rw [hdN, hcN]
        rcases lt_or_gt_of_ne hn with hn | hn
        · exact Or.inr (by simp [Int.sign_eq_neg_one_of_neg hn])
        · exact Or.inl (by simp [Int.sign_eq_one_of_pos hn])
      have hproper := Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mem_divisors hd, lt_of_le_of_ne (Nat.divisor_le hd) hdN⟩
      simpa only [c, ite_eq_right hd1, ite_eq_right hdN, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hmem d (Finset.mem_erase.mpr ⟨hd1, hproper⟩)
    · have hmiddle : (∑ d ∈ n.natAbs.properDivisors.erase 1, c d * (d : ℤ)) =
          ∑ d ∈ n.natAbs.properDivisors.erase 1, lam d * (d : ℤ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hd1, hd⟩ := Finset.mem_erase.mp hd
        simp only [c, ite_eq_right hd1, ite_eq_right (Nat.mem_properDivisors.mp hd).2.ne]
      rw [sum_divisors_eq_endpoints hN, hc1, hcN, neg_mul, Int.sign_mul_natAbs, hmiddle, ← hsum,
        neg_add_cancel]
  · rintro ⟨hN, c, hc, hc1, hcN, hs⟩
    refine ⟨hN, c, ?_, ?_⟩
    · intro d hd
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        hc d (Nat.properDivisors_subset_divisors (Finset.mem_erase.mp hd).2)
    · rw [sum_divisors_eq_endpoints hN, hc1, hcN, neg_mul, Int.sign_mul_natAbs] at hs
      omega

-- Only the divisors that do not already divide N must be paired with their halves.
private theorem signed_divisor_sum_double {N : ℕ} (hN : 1 < N) (c : ℕ → ℤ)
    (hc : ∀ d ∈ N.divisors, c d = -1 ∨ c d = 1) (hc1 : c 1 = 1)
    (hs : ∑ d ∈ N.divisors, c d * (d : ℤ) = 0) :
    ∃ b : ℕ → ℤ, (∀ d ∈ (2 * N).divisors, b d = -1 ∨ b d = 1) ∧
      b 1 = 1 ∧ b (2 * N) = c N ∧ ∑ d ∈ (2 * N).divisors, b d * (d : ℤ) = 0 := by
  let D := N.divisors
  let T := D.filter fun d => 2 * d ∉ D
  have hNz : N ≠ 0 := by omega
  have hEz : 2 * N ≠ 0 := by omega
  have hT : T ⊆ D := Finset.filter_subset _ _
  have hDE : D ⊆ (2 * N).divisors := Nat.divisors_subset_of_dvd hEz ⟨2, Nat.mul_comm 2 N⟩
  have hUnion : (2 * N).divisors = D ∪ T.image (2 * ·) := by
    ext d
    constructor
    · intro hd
      by_cases hdD : d ∈ D
      · exact Finset.mem_union_left _ hdD
      have hdvd := Nat.dvd_of_mem_divisors hd
      have htwo : 2 ∣ d := by
        by_contra ho
        have hco := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm
        exact hdD (Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_left hdvd, hNz⟩)
      obtain ⟨e, rfl⟩ := htwo
      have he := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he, hNz⟩, hdD⟩, rfl⟩)
    · intro hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hDE hd
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (hT he)), hEz⟩
  have hDis : Disjoint D (T.image (2 * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hdD hdT
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hdT
    exact (Finset.mem_filter.mp he).2 hdD
  -- Keep the old coefficients in the odd case; negate just those paired in the even case.
  let s : ℤ := if 2 ∣ N then -1 else 1
  let b (d : ℕ) := if d ∈ D then (if d ∈ T then s * c d else c d) else c (d / 2)
  have hb_new (d : ℕ) (hdT : d ∈ T) : b (2 * d) = c d := by
    simp only [b, ite_eq_right (Finset.mem_filter.mp hdT).2,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h1 : 1 ∈ D := Nat.one_mem_divisors.mpr hNz
  have hN' : N ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_divisors_self _ hNz, fun h => by
    have := Nat.divisor_le h
    omega⟩
  refine ⟨b, ?_, ?_, hb_new N hN', ?_⟩
  · intro d hd
    rw [hUnion] at hd
    rcases Finset.mem_union.mp hd with hd | hd
    · by_cases hdT : d ∈ T
      · rcases hc d hd with h | h <;> by_cases h2 : 2 ∣ N <;> simp [b, hd, hdT, s, h2, h]
      · simpa only [b, ite_eq_left hd, ite_eq_right hdT] using hc d hd
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rw [hb_new e he]
      exact hc e (hT he)
  · by_cases h2 : 2 ∣ N
    · have h2D : 2 ∈ D := Nat.mem_divisors.mpr ⟨h2, hNz⟩
      have h1T : 1 ∉ T := fun h => (Finset.mem_filter.mp h).2 (by simpa using h2D)
      simp [b, h1, h1T, hc1]
    · simp [b, h1, s, h2, hc1]
  · have hfilter : D.filter (· ∈ T) = T := by
      ext d
      exact Finset.mem_filter.trans ⟨And.right, fun hd => ⟨hT hd, hd⟩⟩
    have hold : (∑ d ∈ D, b d * (d : ℤ)) =
        (∑ d ∈ D, c d * (d : ℤ)) + (s - 1) * ∑ d ∈ T, c d * (d : ℤ) := by
      calc
        _ = ∑ d ∈ D, (c d * (d : ℤ) + if d ∈ T then (s - 1) * (c d * d) else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          by_cases hdT : d ∈ T
          · simp only [b, ite_eq_left hd, ite_eq_left hdT]
            ring
          · simp [b, hd, hdT]
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter, Finset.mul_sum]
    have hnew : (∑ d ∈ T.image (2 * ·), b d * (d : ℤ)) = 2 * ∑ d ∈ T, c d * (d : ℤ) := by
      rw [Finset.sum_image (fun x _ y _ hxy => by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hb_new d hd]
      push_cast
      ring
    rw [hUnion, Finset.sum_union hDis, hold, hnew]
    change (∑ d ∈ D, c d * (d : ℤ)) = 0 at hs
    rw [hs, zero_add, ← add_mul]
    by_cases h2 : 2 ∣ N
    · simp [s, h2]
    · have hTD : T = D := by
        refine Finset.Subset.antisymm hT fun d hd => Finset.mem_filter.mpr ⟨hd, fun h => ?_⟩
        exact h2 ((dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h))
      rw [hTD, hs, mul_zero]

/-- If `n` is `{-1, 1}`-perfect, then so is `2 n`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Lemma 14 (`jis-2024-24.7.5-lem-14`). The paper treats positive inputs (p. 2);
this formalization also proves the result for negative integers. -/
public theorem isSPerfect_neg_one_one_two_mul (n : ℤ) (h : IsSPerfect {-1, 1} n) :
    IsSPerfect {-1, 1} (2 * n) := by
  rw [isSPerfect_neg_one_one_iff_signed_divisor_sum_zero] at h ⊢
  obtain ⟨hN, c, hc, hc1, hcN, hs⟩ := h
  obtain ⟨b, hb, hb1, hbN, hbs⟩ := signed_divisor_sum_double hN c hc hc1 hs
  have hAbs : (2 * n).natAbs = 2 * n.natAbs := by simp [Int.natAbs_mul]
  have hSign : (2 * n).sign = n.sign := by
    simp [Int.sign_eq_one_of_pos (by decide : 0 < (2 : ℤ))]
  rw [hAbs, hSign]
  exact ⟨by omega, b, hb, hb1, hbN.trans hcN, hbs⟩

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
