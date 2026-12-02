/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith

/-!
# A two-coloring avoiding six-term progressions with Fibonacci gaps

We color each positive integer by the half of $[0,1)$ containing the fractional part of
its product with $(2+\psi)/5$, where $\psi$ is the golden conjugate. A positive Fibonacci
number times this scale is more than $1/10$ from every integer, by a recurrence modulo $5$.
In a monochromatic progression with that gap, every fractional-part step must be the same:
its value is determined by the gap modulo $1$ and by lying strictly between $-1/2$ and $1/2$.
Five such steps cannot fit inside one half-interval.

## References

* Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
  Proposition 1, pp. 9–10. The coloring proof here uses a different scale.
* Sohail Farhangi and Jarosław Grytczuk, *Distance Graphs and Arithmetic Progressions*,
  INTEGERS 21A (2021), Article A11, pp. 1–6, Theorem 2 (the distance-to-coloring argument).
* Bernard Host, Bryna Kra, and Alejandro Maass, *Variations on topological recurrence*,
  Monatsh. Math. 179 (2016), 57–89, Lemma 7.4 (the qualitative precursor cited by Quester).
* `MathlibExt.Combinatorics.EvenFibonacciAccessibility`, `scaled_gap`: the golden-conjugate
  identity and power estimate used there for even Fibonacci gaps.
-/

namespace MetaMathlibExt

private noncomputable def fibGapScale : ℝ := (2 + Real.goldenConj) / 5

private def fibResidue (n : ℕ) : ℤ := 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n

-- Each successive residue is three times its predecessor modulo five.
private lemma five_not_dvd_fibResidue (n : ℕ) : ¬ (5 : ℤ) ∣ fibResidue n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec : fibResidue (n + 1) =
        3 * fibResidue n + 5 * ((Nat.fib n : ℤ) - Nat.fib (n + 1)) := by
      simp only [fibResidue, Nat.fib_add_two, Nat.cast_add]
      ring
    intro h
    rw [hrec] at h
    exact ih (by omega)

private lemma fibGapScale_separated {d : ℕ} (hd : d ∈ positiveFibonacciSet) (z : ℤ) :
    (1 / 10 : ℝ) < |fibGapScale * d - z| := by
  obtain ⟨j, hj, rfl⟩ := (mem_positiveFibonacciSet_iff d).mp hd
  cases j with
  | zero => omega
  | succ n =>
    have hscale : 5 * (fibGapScale * Nat.fib (n + 1) - (z : ℝ)) =
        ((fibResidue n - 5 * z : ℤ) : ℝ) + Real.goldenConj ^ (n + 1) := by
      rw [← Real.goldenConj_mul_fib_succ_add_fib n]
      simp only [fibGapScale, fibResidue, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      ring
    have hψ : |Real.goldenConj| ≤ 2 / 3 := by
      rw [abs_of_neg Real.goldenConj_neg, Real.goldenConj]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have hp : |Real.goldenConj ^ (n + 1)| < 1 / 2 := calc
      _ = |Real.goldenConj| ^ (n + 1) := abs_pow ..
      _ ≤ |Real.goldenConj| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) (hψ.trans (by norm_num)) hj
      _ ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hψ _
      _ < _ := by norm_num
    have hn : fibResidue n - 5 * z ≠ 0 := by
      intro hz
      exact five_not_dvd_fibResidue n ⟨z, by omega⟩
    have hsign : fibResidue n - 5 * z ≤ -1 ∨ 1 ≤ fibResidue n - 5 * z := by omega
    by_contra! h
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    obtain ⟨hplo, hphi⟩ := abs_lt.mp hp
    rcases hsign with hneg | hpos
    · have hneg' : ((fibResidue n - 5 * z : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hneg
      linarith only [hscale, hlo, hphi, hneg']
    · have hpos' : (1 : ℝ) ≤ ((fibResidue n - 5 * z : ℤ) : ℝ) := by exact_mod_cast hpos
      linarith only [hscale, hhi, hplo, hpos']

/-- **A 2-coloring with no monochromatic 6-term progression with positive Fibonacci gap.** There
is a coloring of the positive integers with two colors such that no 6-term arithmetic progression
$a, a + d, \dots, a + 5d$ of positive integers whose gap $d$ is a positive Fibonacci number is
monochromatic.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Proposition 1 (coloring claim). -/
public theorem fibonacci_two_coloring_avoids_six_term_AP :
    ∃ c : ℕ+ → Fin 2,
      ¬ ∃ x : Fin 6 → ℕ+,
        IsMonochromatic c x ∧ IsDAP positiveFibonacciSet 6 x := by
  let phase (v : ℕ+) := Int.fract (fibGapScale * (v : ℕ))
  let color (v : ℕ+) : Fin 2 := if phase v < 1 / 2 then 0 else 1
  refine ⟨color, ?_⟩
  rintro ⟨x, hmono, hap⟩
  obtain ⟨a, d, hd, hx⟩ := (isDAP_iff _ _ _).mp hap
  have near (i j : Fin 6) : phase (x i) - phase (x j) < 1 / 2 := by
    have hc : color (x i) = color (x j) := hmono i j
    dsimp only [color] at hc
    by_cases hi : phase (x i) < 1 / 2
    · linarith only [hi, Int.fract_nonneg (fibGapScale * (x j : ℕ))]
    · have hj : ¬ phase (x j) < 1 / 2 := by
        intro hj
        rw [ite_eq_right hi, ite_eq_left hj] at hc
        exact (by decide : (1 : Fin 2) ≠ 0) hc
      linarith only [not_lt.mp hj, Int.fract_lt_one (fibGapScale * (x i : ℕ))]
  let t := Int.fract (fibGapScale * (d : ℝ))
  let s := if t < 1 / 2 then t else t - 1
  -- The short representative of the fixed gap is the same for each adjacent pair.
  have step (i : Fin 5) : phase (x i.succ) - phase (x i.castSucc) = s := by
    have hnat : (x i.succ : ℕ) = (x i.castSucc : ℕ) + d := by
      rw [hx i.succ, hx i.castSucc, Fin.val_succ, Fin.val_castSucc, add_mul, one_mul,
        Nat.add_assoc]
    have hreal : ((x i.succ : ℕ) : ℝ) = (x i.castSucc : ℕ) + (d : ℝ) := by
      exact_mod_cast hnat
    have hadd := Int.fract_add_eq_or (fibGapScale * (x i.castSucc : ℕ)) (fibGapScale * (d : ℝ))
    rw [← mul_add, ← hreal] at hadd
    change phase (x i.succ) = phase (x i.castSucc) + t ∨
      phase (x i.succ) = phase (x i.castSucc) + t - 1 at hadd
    rcases hadd with h | h
    · have ht : t < 1 / 2 := by linarith only [h, near i.succ i.castSucc]
      rw [show s = t from ite_eq_left ht]
      linarith only [h]
    · have ht : ¬ t < 1 / 2 := by linarith only [h, near i.castSucc i.succ]
      rw [show s = t - 1 from ite_eq_right ht]
      linarith only [h]
  have hs : (1 / 10 : ℝ) < |s| := by
    by_cases ht : t < 1 / 2
    · rw [show s = t from ite_eq_left ht]
      exact fibGapScale_separated hd ⌊fibGapScale * (d : ℝ)⌋
    · have hs' : s = fibGapScale * (d : ℝ) - ((⌊fibGapScale * (d : ℝ)⌋ + 1 : ℤ) : ℝ) := by
        rw [show s = t - 1 from ite_eq_right ht]
        simp only [t, Int.fract, Int.cast_add, Int.cast_one]
        ring
      rw [hs']
      exact fibGapScale_separated hd _
  have drift (i : Fin 6) : phase (x i) - phase (x 0) = (i.val : ℝ) * s := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [step i, ih]
  have hwidth : |phase (x (Fin.last 5)) - phase (x 0)| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith only [near 0 (Fin.last 5)], near (Fin.last 5) 0⟩
  rw [drift, Fin.val_last, Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    at hwidth
  linarith only [hwidth, hs]

/-- **The positive Fibonacci set is not 2-large.** Let $F_n$ denote the $n$-th Fibonacci number,
with $F_0 = 0$ and $F_1 = 1$. The positive Fibonacci set
$\{F_n : n \ge 2\} = \{1, 2, 3, 5, 8, \dots\}$ is not $2$-large.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Proposition 1 (consequence). -/
public theorem fibonacci_not_two_large :
    ¬ IsRLarge 2 positiveFibonacciSet := by
  intro hlarge
  obtain ⟨c, hc⟩ := fibonacci_two_coloring_avoids_six_term_AP
  exact hc (((isRLarge_iff _ _).mp hlarge).2.2 c 6 (by decide))

end MetaMathlibExt
