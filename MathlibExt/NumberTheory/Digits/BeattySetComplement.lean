/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.GeneralizedHofstadterGoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# Removing the lower Wythoff subsequence

Rayleigh's theorem partitions the positive indices into lower and upper Wythoff numbers.
Since each step of the generalized Beatty sequence is positive, the two images are disjoint.
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized Beatty sequence.** Let $\varphi$ be the golden ratio. For integers $p, q, r$, the
generalized Beatty sequence $V(p, q, r)$ is the integer sequence defined for every natural number
$n$, including $n = 0$, by $V(p, q, r)(n) = p\lfloor n\varphi \rfloor + qn + r$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 5. -/
noncomputable def generalizedBeatty (p q r : ℤ) (n : ℕ) : ℤ :=
  p * ⌊(n : ℝ) * φ⌋ + q * n + r

/-- **Terms of a generalized Beatty sequence.** For integers $p$, $q$ and $r$, this is the set of
integers $p \lfloor n\varphi \rfloor + qn + r$ for natural numbers $n \ge 1$, where $\varphi$ is
the golden ratio: the set of terms $V(p, q, r)(n)$, $n \ge 1$, of the generalized Beatty
sequence $V(p, q, r)$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 5. -/
def beattySet (p q r : ℤ) : Set ℤ :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ x = generalizedBeatty p q r n}

/-- **Complement of the lower Wythoff part of a generalized Beatty sequence.** Let $\varphi$ be the
golden ratio and, for integers $a$, $b$, $c$, let $V(a, b, c)$ be the set of integers
$a \lfloor n\varphi \rfloor + bn + c$ for natural numbers $n \ge 1$. Let $p$, $q$, $r$ be
integers with $p + q > 0$ and $2p + q > 0$. If $U$ and $W$ are disjoint sets of integers with
$U \cup W = V(p, q, r)$ and $U = V(p + q, p, r - p)$, then $W = V(2p + q, p + q, r)$.

This is the converse of the composition lemma. The hypotheses $p + q > 0$ and $2p + q > 0$ say
that the sequence $n \mapsto p \lfloor n\varphi \rfloor + qn + r$ is increasing, as the paper's
sequences are.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 4 (`integers-2024-A24-lem-4`). -/
theorem beattySet_complement_of_lowerWythoff (p q r : ℤ) (hpq : 0 < p + q)
    (h2pq : 0 < 2 * p + q) (U W : Set ℤ) (hdisj : Disjoint U W)
    (hunion : U ∪ W = beattySet p q r) (hU : U = beattySet (p + q) p (r - p)) :
    W = beattySet (2 * p + q) (p + q) r := by
  have hφ := Real.goldenRatio_pos
  have hmono : StrictMono (generalizedBeatty p q r) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hstep : ⌊((n : ℝ) + 1) * φ⌋ = ⌊(n : ℝ) * φ⌋ + 1 ∨
        ⌊((n : ℝ) + 1) * φ⌋ = ⌊(n : ℝ) * φ⌋ + 2 := by
      rw [add_mul, one_mul]
      have hlo := Int.floor_mono (add_le_add_right Real.one_lt_goldenRatio.le ((n : ℝ) * φ))
      have hhi := Int.floor_mono (add_le_add_right Real.goldenRatio_lt_two.le ((n : ℝ) * φ))
      rw [Int.floor_add_one] at hlo
      rw [← one_add_one_eq_two, ← add_assoc, Int.floor_add_one, Int.floor_add_one] at hhi
      omega
    simp only [generalizedBeatty, Nat.cast_add, Nat.cast_one]
    rcases hstep with h | h <;> rw [h] <;> linarith
  let A := fun n : ℕ ↦ ⌊(n : ℝ) * φ⌋₊
  let B := fun n : ℕ ↦ ⌊(n : ℝ) * φ ^ 2⌋₊
  have floorA (n : ℕ) : ⌊(n : ℝ) * φ⌋ = (A n : ℤ) :=
    (Int.natCast_floor_eq_floor (by positivity)).symm
  have lower (n : ℕ) (hn : 1 ≤ n) :
      generalizedBeatty p q r (A n) = generalizedBeatty (p + q) p (r - p) n := by
    have h : A (A n) + 1 = A n + n :=
      (floor_floor_mul_goldenRatio_mul_goldenRatio hn).1.trans (floor_mul_goldenRatio_sq n)
    have he : (A (A n) : ℤ) = A n + (n : ℤ) - 1 := by omega
    simp only [generalizedBeatty, floorA, he]
    ring
  have upper (n : ℕ) :
      generalizedBeatty p q r (B n) = generalizedBeatty (2 * p + q) (p + q) r n := by
    have hB : B n = A n + n := floor_mul_goldenRatio_sq n
    -- The fractional part of B(n)φ is (2 - φ) times that of nφ.
    have he : ⌊(B n : ℝ) * φ⌋ = 2 * (A n : ℤ) + n := by
      have hf : (n : ℝ) * φ - A n ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)), sub_lt_iff_lt_add'.mpr
          (Nat.lt_floor_add_one _)⟩
      have heq : (B n : ℝ) * φ = 2 * A n + n + (2 - φ) * (n * φ - A n) := by
        rw [hB, Nat.cast_add]
        linear_combination (n : ℝ) * Real.goldenRatio_sq
      rw [Int.floor_eq_iff, heq]
      push_cast
      have hpos := sub_pos.mpr Real.goldenRatio_lt_two
      have hle : 2 - φ ≤ 1 := by linarith [Real.one_lt_goldenRatio]
      exact ⟨le_add_of_nonneg_right (mul_nonneg hpos.le hf.1),
        add_lt_add_right ((mul_le_of_le_one_left hf.1 hle).trans_lt hf.2) _⟩
    rw [generalizedBeatty, he, hB, Nat.cast_add, generalizedBeatty, floorA]
    ring
  ext x
  constructor
  · intro hx
    have hx' : x ∈ beattySet p q r := hunion ▸ (show x ∈ U ∪ W from Or.inr hx)
    obtain ⟨m, hm, rfl⟩ := hx'
    rcases xor_exists_floor_mul_goldenRatio hm with ⟨⟨n, hn, rfl⟩, _⟩ | ⟨⟨n, hn, rfl⟩, _⟩
    · exact (Set.disjoint_left.mp hdisj (hU.symm ▸ ⟨n, hn, lower n hn⟩) hx).elim
    · exact ⟨n, hn, upper n⟩
  · rintro ⟨n, hn, rfl⟩
    rw [← upper n]
    have hB : 0 < B n := by rw [show B n = A n + n from floor_mul_goldenRatio_sq n]; omega
    have hx : generalizedBeatty p q r (B n) ∈ U ∪ W := by
      rw [hunion]
      exact ⟨B n, hB, rfl⟩
    refine hx.resolve_left fun h ↦ ?_
    rw [hU] at h
    obtain ⟨m, hm, he⟩ := h
    have hAB : A m = B n := hmono.injective ((lower m hm).trans he.symm)
    rcases xor_exists_floor_mul_goldenRatio hB with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot ⟨n, hn, rfl⟩
    · exact hnot ⟨m, hm, hAB⟩

end

end MetaMathlibExt
