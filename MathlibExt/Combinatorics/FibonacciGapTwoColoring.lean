/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith

/-!
# Two-colorings avoiding arithmetic progressions with separated gaps

If $D$ is a set of positive integers and $\varepsilon > 0$ separates every $\alpha d$ with
$d \in D$ from the integers, color each positive integer by the half of $[0, 1)$ containing
its fractional part after multiplication by $\alpha$. A monochromatic progression with gap
in $D$ has constant fractional-part step: its value is determined by the gap modulo $1$ and
by lying strictly between $-1/2$ and $1/2$. There is no room in one half-interval for
$\lceil 1/(2\varepsilon) \rceil$ such steps.

The proof generalizes this module's earlier `fibonacci_two_coloring_avoids_six_term_AP`.
For positive Fibonacci gaps we take $\alpha = (2+\psi)/5$, where $\psi$ is the golden
conjugate. A positive Fibonacci number times this scale is more than $1/10$ from every
integer, by a recurrence modulo $5$, so five steps cannot fit in one half-interval.

## References

* Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
  Theorem 7 (p. 4) and Proposition 1 (pp. 9–10). The Fibonacci case uses a different scale.
  <https://math.colgate.edu/~integers/z64/z64.pdf>
* Sohail Farhangi and Jarosław Grytczuk, *Distance Graphs and Arithmetic Progressions*,
  INTEGERS 21A (2021), Article A11, pp. 1–6, Theorem 2 (p. 3).
  <https://math.colgate.edu/~integers/graham11/graham11.pdf>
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

/-- **Two-colorings avoiding long $D$-progressions.** Let $D$ be a set of positive integers,
let $\alpha$ be a real number and let $\varepsilon > 0$ be such that
$\lVert \alpha d \rVert \ge \varepsilon$ for every $d \in D$, where $\lVert t \rVert$ denotes the
distance from $t$ to the nearest integer. Then there is a $2$-coloring of the positive integers
with no monochromatic $D$-arithmetic progression of length $\lceil 1/(2\varepsilon) \rceil + 1$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 7. -/
public theorem two_coloring_avoids_long_DAP (D : Set ℕ)
    (hD : D ⊆ Set.Ioi 0) (α ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ d ∈ D, ε ≤ |α * (d : ℝ) - round (α * (d : ℝ))|) :
    ∃ c : ℕ+ → Fin 2,
      ¬ ∃ x : Fin (Nat.ceil ((2 * ε)⁻¹) + 1) → ℕ+,
        IsMonochromatic c x ∧ IsDAP D (Nat.ceil ((2 * ε)⁻¹) + 1) x := by
  let m := Nat.ceil ((2 * ε)⁻¹)
  let phase (v : ℕ+) := Int.fract (α * (v : ℕ))
  let color (v : ℕ+) : Fin 2 := if phase v < 1 / 2 then 0 else 1
  refine ⟨color, ?_⟩
  rintro ⟨x, hmono, hap⟩
  obtain ⟨a, d, hd, hx⟩ := (isDAP_iff _ _ _).mp hap
  by_cases hd₀ : d = 0
  · exact (Nat.ne_of_gt (hD hd)) hd₀
  have near (i j : Fin (m + 1)) : phase (x i) - phase (x j) < 1 / 2 := by
    have hc := hmono.color_eq i j
    dsimp only [color] at hc
    by_cases hi : phase (x i) < 1 / 2
    · linarith only [hi, Int.fract_nonneg (α * (x j : ℕ))]
    · have hj : ¬ phase (x j) < 1 / 2 := by
        intro hj
        rw [ite_eq_right hi, ite_eq_left hj] at hc
        exact (by decide : (1 : Fin 2) ≠ 0) hc
      linarith only [not_lt.mp hj, Int.fract_lt_one (α * (x i : ℕ))]
  let t := Int.fract (α * (d : ℝ))
  let s := if t < 1 / 2 then t else t - 1
  -- The two possible lifts of the gap differ by one, so only one fits in a single color.
  have step (i : Fin m) : phase (x i.succ) - phase (x i.castSucc) = s := by
    have hnat : (x i.succ : ℕ) = (x i.castSucc : ℕ) + d := by
      rw [hx i.succ, hx i.castSucc, Fin.val_succ, Fin.val_castSucc, add_mul, one_mul,
        Nat.add_assoc]
    have hreal : ((x i.succ : ℕ) : ℝ) = (x i.castSucc : ℕ) + (d : ℝ) := by
      exact_mod_cast hnat
    have hadd := Int.fract_add_eq_or (α * (x i.castSucc : ℕ)) (α * (d : ℝ))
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
  have hround := hsep d hd
  rw [abs_sub_round_eq_min] at hround
  change ε ≤ min t (1 - t) at hround
  have hs : ε ≤ |s| := by
    obtain ⟨ht, ht'⟩ := le_min_iff.mp hround
    by_cases h : t < 1 / 2
    · rw [show s = t from ite_eq_left h]
      exact ht.trans (le_abs_self _)
    · rw [show s = t - 1 from ite_eq_right h, ← abs_neg, neg_sub]
      exact ht'.trans (le_abs_self _)
  have drift (i : Fin (m + 1)) : phase (x i) - phase (x 0) = (i.val : ℝ) * s := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [step i, ih]
  have hwidth : |phase (x (Fin.last m)) - phase (x 0)| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith only [near 0 (Fin.last m)], near (Fin.last m) 0⟩
  rw [drift, Fin.val_last, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hwidth
  have hceil : (1 : ℝ) / (2 * ε) ≤ (m : ℝ) := by
    simpa only [one_div] using (Nat.le_ceil ((2 * ε)⁻¹))
  have hhalf := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hceil
  have hbound := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
  linarith only [hwidth, hhalf, hbound]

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
  have hD : positiveFibonacciSet ⊆ Set.Ioi 0 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := (mem_positiveFibonacciSet_iff d).mp hd
    exact Nat.fib_pos.2 (by omega)
  have hceil : Nat.ceil ((2 * (1 / 10 : ℝ))⁻¹) = 5 := by
    rw [show (2 * (1 / 10 : ℝ))⁻¹ = ((5 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have h := two_coloring_avoids_long_DAP positiveFibonacciSet hD fibGapScale
    (1 / 10) (by norm_num) (fun d hd => (fibGapScale_separated hd _).le)
  rwa [hceil] at h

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
