/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe

/-!
# Level counts for bounded lunar factorizations

Nonmembership in the bounded-factor $d$-Hoeffding extremal set is equivalent to two
absolute-deviation bounds of size $d/2$ holding at every level $1 \le i \le b - 1$: one on
the string's level count and one on the sum of the level counts in every factorization into
strings of the same length. For one-digit strings, the level count is one exactly when the
digit reaches the level, and two strings multiply to a third exactly when its digit is the
minimum of the two inputs.

## References

* Benjamin Baily, Justine Dell, Henry L. Fleischmann, Faye Jackson, Ethan Pesikoff,
  Steven J. Miller and Luke Reifenberg, *Indecomposability Over the Max-Min Semiring*,
  Journal of Integer Sequences 28 (2025), Article 25.2.7, pp. 1–12;
  Definition 23 (p. 7) and Lemma 25 (p. 8).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Jackson/jackson5.html
-/

namespace MetaMathlibExt

/-- **Nonextremality bounds both level deviations.** A base-$b$ lunar string of length $n + 1$
is outside the bounded-factor $d$-Hoeffding extremal set if and only if, at every level
$1 \le i \le b - 1$, its level count is within $d/2$ of $(b-i)n/b$ and every factorization
into strings of the same length has total level count within $d/2$ of $(b-i)(n+1)/b$. -/
public theorem not_mem_lunarHoeffdingExtremalSet_iff {b n : ℕ} {d : ℝ}
    {h : Fin (n + 1) → Fin b} :
    h ∉ lunarHoeffdingExtremalSet b n d ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ b - 1 →
        |(lunarLevelCount i h : ℝ) - ((b : ℝ) - i) * n / b| ≤ d / 2 ∧
          ∀ f g : Fin (n + 1) → Fin b, maxMinMul (digitSeq f) (digitSeq g) = digitSeq h →
            |(lunarLevelCount i f : ℝ) + lunarLevelCount i g -
              ((b : ℝ) - i) * (n + 1) / b| ≤ d / 2 := by
  constructor
  · intro hH i hi hib
    refine ⟨le_of_not_gt fun hdev => hH ⟨i, hi, hib, Or.inl hdev⟩, ?_⟩
    intro f g hfg
    exact le_of_not_gt fun hdev => hH ⟨i, hi, hib, Or.inr ⟨f, g, hfg, by
      simpa only [Nat.cast_add] using hdev⟩⟩
  · rintro hbound ⟨i, hi, hib, hdev | ⟨f, g, hfg, hdev⟩⟩
    · exact (not_lt_of_ge (hbound i hi hib).1) hdev
    · exact (not_lt_of_ge ((hbound i hi hib).2 f g hfg)) (by
        simpa only [Nat.cast_add] using hdev)

/-- **Level count of a one-digit string.** Its count is one when the digit is at least the
level and zero otherwise. -/
public theorem lunarLevelCount_singleton {b : ℕ} (i : ℕ) (f : Fin 1 → Fin b) :
    lunarLevelCount i f = if i ≤ (f 0 : ℕ) then 1 else 0 := by
  change (Finset.univ.filter fun k : Fin 1 => i ≤ (f k : ℕ)).card = _
  rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.filter_singleton]
  split <;> simp_all

/-- **Max-min product of one-digit strings.** Two such strings multiply to a third one
exactly when the third digit is the minimum of the two input digits. -/
public theorem maxMinMul_digitSeq_singleton_eq_iff {b : ℕ} (f g h : Fin 1 → Fin b) :
    maxMinMul (digitSeq f) (digitSeq g) = digitSeq h ↔ min (f 0 : ℕ) (g 0 : ℕ) = (h 0 : ℕ) := by
  constructor
  · intro hfg
    simpa [maxMinMul_zero, digitSeq] using congrFun hfg 0
  · intro hfg
    funext k
    cases k with
    | zero => simpa [maxMinMul_zero, digitSeq] using hfg
    | succ k =>
      rw [digitSeq_of_le _ (Nat.succ_le_succ (Nat.zero_le k)), maxMinMul]
      refine le_antisymm (Finset.sup_le fun p hp => ?_) (Nat.zero_le _)
      have hsum := Finset.mem_antidiagonal.mp hp
      by_cases hp₁ : 1 ≤ p.1
      · simp [digitSeq_of_le f hp₁]
      · have hp₂ : 1 ≤ p.2 := by omega
        simp [digitSeq_of_le g hp₂]

end MetaMathlibExt
