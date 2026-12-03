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

The five-term bound uses the same scale but cuts the unit interval at $1/\sqrt5$.

## References

* William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*,
  INTEGERS 25 (2025), Article A29, pp. 1–16, Theorem 2 (pp. 2–3) and §3.2 (pp. 9–13).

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

private lemma fibGapScale_mul_fib_succ (n : ℕ) :
    5 * (fibGapScale * Nat.fib (n + 1)) = (fibResidue n : ℝ) + Real.goldenConj ^ (n + 1) := by
  rw [← Real.goldenConj_mul_fib_succ_add_fib n]
  simp only [fibGapScale, fibResidue, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  ring

private lemma abs_goldenConj_le_two_thirds : |Real.goldenConj| ≤ 2 / 3 := by
  rw [abs_of_neg Real.goldenConj_neg, Real.goldenConj]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

private lemma fibGapScale_separated {d : ℕ} (hd : d ∈ positiveFibonacciSet) (z : ℤ) :
    (1 / 10 : ℝ) < |fibGapScale * d - z| := by
  obtain ⟨j, hj, rfl⟩ := (mem_positiveFibonacciSet_iff d).mp hd
  cases j with
  | zero => omega
  | succ n =>
    have hscale : 5 * (fibGapScale * Nat.fib (n + 1) - (z : ℝ)) =
        ((fibResidue n - 5 * z : ℤ) : ℝ) + Real.goldenConj ^ (n + 1) := by
      rw [Int.cast_sub, Int.cast_mul]
      norm_num
      linarith only [fibGapScale_mul_fib_succ n]
    have hp : |Real.goldenConj ^ (n + 1)| < 1 / 2 := calc
      _ = |Real.goldenConj| ^ (n + 1) := abs_pow ..
      _ ≤ |Real.goldenConj| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) (abs_goldenConj_le_two_thirds.trans (by norm_num)) hj
      _ ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) abs_goldenConj_le_two_thirds _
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

-- The signed lift of the scaled gap must be short enough that shifting it by a nonzero
-- integer puts it outside the range of differences within either color interval.
private lemma exists_int_abs_sub_fibGapScale_bounds {d : ℕ} (hd : d ∈ positiveFibonacciSet) :
    ∃ z : ℤ, (7 / 50 : ℝ) < |fibGapScale * d - z| ∧ |fibGapScale * d - z| ≤ √5 / 5 := by
  obtain ⟨j, hj, rfl⟩ := (mem_positiveFibonacciSet_iff d).mp hd
  have hlo : (11 / 5 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √5 < (9 / 4 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hscale : fibGapScale = (5 - √5) / 10 := by
    rw [fibGapScale, Real.goldenConj]
    ring
  rcases Nat.lt_or_ge j 4 with h | h
  · interval_cases j
    · refine ⟨0, ?_⟩
      norm_num [hscale, show Nat.fib 2 = 1 by decide]
      rw [abs_of_pos (by linarith only [hhi])]
      constructor <;> linarith only [hlo, hhi]
    · refine ⟨1, ?_⟩
      norm_num [hscale, show Nat.fib 3 = 2 by decide]
      rw [abs_of_neg (by linarith only [hlo])]
      constructor <;> linarith only [hlo]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    -- Center the residue modulo five in [-2, 2]; it cannot be zero.
    let z := (fibResidue n + 2) / 5
    let r := fibResidue n - 5 * z
    have hr : -2 ≤ r ∧ r ≤ 2 := by
      dsimp only [r, z]
      omega
    have hr₀ : r ≠ 0 := by
      intro hzero
      exact five_not_dvd_fibResidue n ⟨z, by dsimp only [r] at hzero; omega⟩
    have hcast : (r : ℝ) = (fibResidue n : ℝ) - 5 * (z : ℝ) := by simp [r]
    have heq : 5 * (fibGapScale * Nat.fib (n + 1) - (z : ℝ)) =
        (r : ℝ) + Real.goldenConj ^ (n + 1) := by
      linarith only [fibGapScale_mul_fib_succ n, hcast]
    have hp : |Real.goldenConj ^ (n + 1)| ≤ (2 / 3 : ℝ) ^ 4 := by
      rw [abs_pow]
      exact (pow_le_pow_of_le_one (abs_nonneg _) (by linarith [abs_goldenConj_le_two_thirds])
        h).trans (pow_le_pow_left₀ (abs_nonneg _) abs_goldenConj_le_two_thirds _)
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
    have hr₁ : (-2 : ℝ) ≤ r := by exact_mod_cast hr.1
    have hr₂ : (r : ℝ) ≤ 2 := by exact_mod_cast hr.2
    refine ⟨z, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
    · rcases (show r ≤ -1 ∨ 1 ≤ r by omega) with hneg | hpos
      · have hneg' : (r : ℝ) ≤ -1 := by exact_mod_cast hneg
        rw [abs_of_neg (by linarith only [hneg', hp₂, heq])]
        linarith only [hneg', hp₂, heq]
      · have hpos' : (1 : ℝ) ≤ r := by exact_mod_cast hpos
        rw [abs_of_pos (by linarith only [hpos', hp₁, heq])]
        linarith only [hpos', hp₁, heq]
    · linarith only [hr₁, hp₁, heq, hlo]
    · linarith only [hr₂, hp₂, heq, hlo]

/-- **Arithmetic progressions with Fibonacci gaps are not $2$-regular.** There is a coloring of the
positive integers with two colors that admits no monochromatic $5$-term arithmetic progression
with gap in the positive Fibonacci set $\{1, 2, 3, 5, 8, \dots\}$, that is, no positive integers
$x_0, \dots, x_4$ of one color with $x_i = a + i d$ for all $i < 5$, for a positive integer $a$ and
a positive Fibonacci number $d$. Moreover, the positive Fibonacci set is $1$-large, and it is not
$r$-large for any natural number $r \ge 2$.

Source: William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other
Sequences*, INTEGERS 25 (2025), Article A29, Theorem 2 (`integers-2025-A29-thm-2`). -/
public theorem fibonacci_gap_progressions_not_two_regular :
    (∃ c : ℕ+ → Fin 2, ¬ ∃ x : Fin 5 → ℕ+,
      IsMonochromatic c x ∧ IsDAP positiveFibonacciSet 5 x) ∧
    IsRLarge 1 positiveFibonacciSet ∧ ∀ r, 2 ≤ r → ¬ IsRLarge r positiveFibonacciSet := by
  have hcut : √5 / 5 < (1 / 2 : ℝ) := by
    have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 9 / 4)).mpr (by norm_num : 5 < (9 / 4 : ℝ)^2)
    linarith
  let phase (v : ℕ+) := Int.fract (fibGapScale * (v : ℕ))
  let color (v : ℕ+) : Fin 2 := if phase v < √5 / 5 then 0 else 1
  have avoids : ¬ ∃ x : Fin 5 → ℕ+, IsMonochromatic color x ∧ IsDAP positiveFibonacciSet 5 x := by
    rintro ⟨x, hmono, hap⟩
    obtain ⟨_, d, hd, hx⟩ := (isDAP_iff _ _ _).mp hap
    obtain ⟨z, hstep, hshort⟩ := exists_int_abs_sub_fibGapScale_bounds hd
    let s := fibGapScale * (d : ℕ) - (z : ℝ)
    have near (i j : Fin 5) : phase (x i) - phase (x j) < 1 - √5 / 5 := by
      have hc := hmono.color_eq i j
      dsimp only [color] at hc
      by_cases hi : phase (x i) < √5 / 5
      · linarith only [hi, hcut, Int.fract_nonneg (fibGapScale * (x j : ℕ))]
      · have hj : ¬ phase (x j) < √5 / 5 := by
          intro hj
          rw [ite_eq_right hi, ite_eq_left hj] at hc
          exact (by decide : (1 : Fin 2) ≠ 0) hc
        linarith only [not_lt.mp hj, Int.fract_lt_one (fibGapScale * (x i : ℕ))]
    have step (i : Fin 4) : phase (x i.succ) - phase (x i.castSucc) = s := by
      have hnat : (x i.succ : ℕ) = (x i.castSucc : ℕ) + d := by
        simp only [hx, Fin.val_succ, Fin.val_castSucc, add_mul, one_mul, Nat.add_assoc]
      have hreal : ((x i.succ : ℕ) : ℝ) = (x i.castSucc : ℕ) + (d : ℝ) := by
        exact_mod_cast hnat
      let k : ℤ := z + ⌊fibGapScale * (x i.castSucc : ℕ)⌋ - ⌊fibGapScale * (x i.succ : ℕ)⌋
      have hk : phase (x i.succ) - phase (x i.castSucc) = s + k := by
        simp only [phase, k, s, Int.fract, Int.cast_add, Int.cast_sub]
        rw [hreal, mul_add]
        ring
      obtain ⟨hs₁, hs₂⟩ := abs_le.mp hshort
      have hk₁ : (-1 : ℝ) < k := by linarith only [hk, near i.castSucc i.succ, hs₂]
      have hk₂ : (k : ℝ) < 1 := by linarith only [hk, near i.succ i.castSucc, hs₁]
      have hk₁' : (-1 : ℤ) < k := by exact_mod_cast hk₁
      have hk₂' : k < (1 : ℤ) := by exact_mod_cast hk₂
      simpa only [show k = 0 by omega, Int.cast_zero, add_zero] using hk
    have hend : phase (x 4) - phase (x 0) = 4 * s := by
      have h01 : phase (x 1) - phase (x 0) = s := step 0
      have h12 : phase (x 2) - phase (x 1) = s := step 1
      have h23 : phase (x 3) - phase (x 2) = s := step 2
      have h34 : phase (x 4) - phase (x 3) = s := step 3
      linarith only [h01, h12, h23, h34]
    have hw : |phase (x 4) - phase (x 0)| < 1 - √5 / 5 :=
      abs_lt.mpr ⟨by linarith only [near 0 4], near 4 0⟩
    rw [hend, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hw
    have hs : (7 / 50 : ℝ) < |s| := hstep
    have hlo : (11 / 5 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith only [hw, hs, hlo]
  refine ⟨⟨color, avoids⟩, ?_, ?_⟩
  · refine (isRLarge_iff _ _).mpr ⟨?_, le_rfl, fun c k _ => ?_⟩
    · intro d hd
      obtain ⟨n, hn, rfl⟩ := (mem_positiveFibonacciSet_iff d).mp hd
      exact Nat.fib_pos.mpr (by omega)
    · let x (i : Fin k) : ℕ+ := ⟨1 + i.val, by omega⟩
      refine ⟨x, IsMonochromatic.of_color_eq (fun i => Subsingleton.elim (c (x i)) 0),
        (isDAP_iff _ _ _).mpr ⟨1, 1, ?_, fun i => by simp [x]⟩⟩
      exact (mem_positiveFibonacciSet_iff _).mpr ⟨2, le_rfl, by decide⟩
  · intro r hr hlarge
    let e := Fin.castLEEmb hr
    obtain ⟨x, hmono, hap⟩ := (isRLarge_iff _ _).mp hlarge |>.2.2 (e ∘ color) 5 (by decide)
    exact avoids ⟨x, IsMonochromatic.of_color_eq (fun i => e.injective (hmono.color_eq i 0)), hap⟩

end MetaMathlibExt
