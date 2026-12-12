/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Function.Iterate
public import PhyslibExt.Mechanics.HarmonicMechanics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Störmer–Verlet integration of the harmonic oscillator

The velocity Störmer–Verlet step for `q'' = -ω² q`: its matrix, its invariant quadratic form,
its stability limit `hω < 2`, and the energy bounds below that limit.

## i. Overview

For frequency `ω > 0` and step size `h > 0`, put `κ = 1 - h²ω²/4`, `a = 1 - h²ω²/2` and
`c = ω²κ`. The velocity Störmer–Verlet step sends `(q, v)` to `(a q + h v, -h c q + a v)`, a
linear map whose determinant is `a² + h²c = 1`, and it preserves `I(q, v) = v² + c q²`.

* If `hω < 2`, then `c > 0`, so `I` bounds both coordinates, every orbit is bounded, and the
  inequalities `κ E ≤ I / 2 ≤ E` for the unit-mass oscillator energy `E(q, v) = v²/2 + ω²q²/2`
  bound the energy along every orbit by `κ` and `κ⁻¹` times its initial value.
* If `hω = 2`, then `a = -1` and `c = 0`, and the orbit of `(0, 1)` is
  `((-1)ⁿ⁺¹ n h, (-1)ⁿ)`, which grows linearly.
* If `hω > 2`, then `a < -1`, and with `s = √(a² - 1)` the vector `(h, -s)` is an eigenvector
  for the eigenvalue `a - s`, whose absolute value `s - a` exceeds `1`.

The step is that of `MathlibExt.Analysis.Numerical.stormerVerlet` for the acceleration
`q ↦ -ω² q`; the tests check this.

## ii. Key results

* `WantedExt.Physics.stormer_verlet_harmonic_oscillator`: the matrix and determinant of the
  step, the invariance of `I`, boundedness of all orbits exactly when `hω < 2`, linear growth at
  `hω = 2`, exponential growth beyond it, and the energy bounds below it.

## iii. Table of contents

* A. The Störmer–Verlet step for the harmonic oscillator.

## iv. References

* E. Hairer, C. Lubich and G. Wanner, *Geometric numerical integration illustrated by the
  Störmer–Verlet method*, Acta Numerica 12 (2003), 399–450.
-/

@[expose] public section

open scoped Matrix

namespace WantedExt.Physics

/-! ## A. The Störmer–Verlet step for the harmonic oscillator. -/

/-- For frequency `ω > 0` and step size `h > 0`, velocity Störmer–Verlet for
`q'' = -ω² q` has matrix `[[a, h], [-h * c, a]]`, where
`a = 1 - h²ω²/2` and `c = ω²(1 - h²ω²/4)`, and determinant one. It preserves
`I(q, v) = v² + c q²` for every positive step size. All forward orbits are bounded
if and only if `hω < 2`. At `hω = 2` some orbit grows linearly, and at `hω > 2`
some orbit grows exponentially: growth means positive upper and lower bounds
on the state norm by multiples of `n + 1` or `ρ ^ n`, respectively, with `ρ > 1`.
In the stable regime `κ = 1 - h²ω²/4 ∈ (0, 1)`, and the unit-mass oscillator
energy at every iterate lies between `κ` and `κ⁻¹` times its initial value.

Source: derived here, for Example 3.4 of E. Hairer, C. Lubich and G. Wanner,
*Geometric numerical integration illustrated by the Störmer–Verlet method*, Acta
Numerica 12 (2003), 399–450, https://doi.org/10.1017/S0962492902000144, numbering of the
accepted version (the version read), which states the matrix of the step acting on
$(v, \omega q)$ (written $(p, \omega q)$ there), its characteristic polynomial
$\lambda^2 - (2 - h^2\omega^2)\lambda + 1$ in $\lambda$, and that its eigenvalues have
modulus one exactly when $|h\omega| \le 2$. -/
theorem stormer_verlet_harmonic_oscillator (ω h : ℝ)
    (hω : 0 < ω) (hh : 0 < h) :
    let step : ℝ × ℝ → ℝ × ℝ := fun z =>
      let vHalf := z.2 - (h / 2) * ω ^ 2 * z.1
      let qNext := z.1 + h * vHalf
      (qNext, vHalf - (h / 2) * ω ^ 2 * qNext)
    let orbit : ℝ × ℝ → ℕ → ℝ × ℝ := fun z n => step^[n] z
    let κ : ℝ := 1 - h ^ 2 * ω ^ 2 / 4
    let a : ℝ := 1 - h ^ 2 * ω ^ 2 / 2
    let c : ℝ := ω ^ 2 * κ
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, h; -h * c, a]
    let I : ℝ × ℝ → ℝ := fun z => z.2 ^ 2 + c * z.1 ^ 2
    let E : ℝ × ℝ → ℝ := fun z =>
      PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy 1 (ω ^ 2) z.1 z.2
    ((∀ z : ℝ × ℝ, ![(step z).1, (step z).2] = M *ᵥ ![z.1, z.2]) ∧
      M.det = 1) ∧
    (∀ z : ℝ × ℝ, I (step z) = I z) ∧
    ((∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range (orbit z))) ↔ h * ω < 2) ∧
    (h * ω = 2 → ∃ (z : ℝ × ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ((n : ℝ) + 1) ≤ ‖orbit z n‖ ∧
        ‖orbit z n‖ ≤ B * ((n : ℝ) + 1)) ∧
    (2 < h * ω → ∃ (z : ℝ × ℝ) (ρ A B : ℝ), 1 < ρ ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ρ ^ n ≤ ‖orbit z n‖ ∧ ‖orbit z n‖ ≤ B * ρ ^ n) ∧
    (h * ω < 2 → 0 < κ ∧ κ < 1 ∧ ∀ (z : ℝ × ℝ) (n : ℕ),
      κ * E z ≤ E (orbit z n) ∧ E (orbit z n) ≤ κ⁻¹ * E z) := by
  intro step orbit κ a c M I E
  -- The step in closed form, its determinant identity, and the orbit recursion.
  have hdet : a ^ 2 + h ^ 2 * c = 1 := by
    simp only [a, c, κ]
    ring
  have hstep : ∀ z : ℝ × ℝ, step z = (a * z.1 + h * z.2, -h * c * z.1 + a * z.2) := by
    intro z
    simp only [step, a, c, κ, Prod.mk.injEq]
    constructor <;> ring
  have horbit : ∀ z n, orbit z (n + 1) = step (orbit z n) := fun z n =>
    Function.iterate_succ_apply' step n z
  have hI : ∀ z, I (step z) = I z := by
    intro z
    rw [hstep z]
    simp only [I]
    linear_combination (z.2 ^ 2 + c * z.1 ^ 2) * hdet
  have hIorbit : ∀ z n, I (orbit z n) = I z := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih => rw [horbit, hI, ih]
  -- Linear growth at the stability limit.
  have hcrit : h * ω = 2 → ∃ (z : ℝ × ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ((n : ℝ) + 1) ≤ ‖orbit z n‖ ∧ ‖orbit z n‖ ≤ B * ((n : ℝ) + 1) := by
    intro h2
    have hsq : h ^ 2 * ω ^ 2 = 4 := by
      rw [← mul_pow, h2]
      norm_num
    have ha : a = -1 := by
      simp only [a]
      linarith
    have hc : c = 0 := by
      simp only [c, κ]
      rw [hsq]
      ring
    have horb : ∀ n : ℕ, orbit (0, 1) n = ((-1) ^ (n + 1) * (n : ℝ) * h, (-1) ^ n) := by
      intro n
      induction n with
      | zero => simp [orbit]
      | succ n ih =>
        rw [horbit, ih, hstep, ha, hc]
        simp only [Prod.mk.injEq]
        constructor <;> push_cast <;> ring
    refine ⟨(0, 1), min h 1 / 2, max h 1, by positivity, by positivity, fun n => ?_⟩
    have hn : ‖orbit (0, 1) n‖ = max ((n : ℝ) * h) 1 := by
      rw [horb]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, Nat.abs_cast, abs_of_pos hh]
    rw [hn]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) * min h 1 ≤ n * h := mul_le_mul_of_nonneg_left (min_le_left _ _) hn0
    have h2 : (n : ℝ) * h ≤ n * max h 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hn0
    have h3 : (n : ℝ) ≤ n * max h 1 := le_mul_of_one_le_right hn0 (le_max_right _ _)
    have h4 := min_le_right h 1
    have h5 := le_max_right h 1
    have h6 := le_max_left ((n : ℝ) * h) 1
    have h7 := le_max_right ((n : ℝ) * h) 1
    refine ⟨by linarith, max_le (by linarith) (by linarith)⟩
  -- Exponential growth beyond the stability limit.
  have hunst : 2 < h * ω → ∃ (z : ℝ × ℝ) (ρ A B : ℝ), 1 < ρ ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, A * ρ ^ n ≤ ‖orbit z n‖ ∧ ‖orbit z n‖ ≤ B * ρ ^ n := by
    intro h2
    have hpos := mul_pos hh hω
    have hsq : 4 < h ^ 2 * ω ^ 2 := by nlinarith
    have ha : a < -1 := by
      simp only [a]
      linarith
    obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = a ^ 2 - 1 :=
      ⟨Real.sqrt (a ^ 2 - 1), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
    have horb : ∀ n : ℕ, orbit (h, -s) n = ((a - s) ^ n * h, (a - s) ^ n * -s) := by
      intro n
      induction n with
      | zero => simp [orbit]
      | succ n ih =>
        rw [horbit, ih, hstep]
        simp only [Prod.mk.injEq]
        constructor
        · ring
        · linear_combination (-(a - s) ^ n) * hs2 + (-(a - s) ^ n) * hdet
    have hρ : 1 < s - a := by linarith
    refine ⟨(h, -s), s - a, max h s, max h s, hρ, lt_max_of_lt_left hh, lt_max_of_lt_left hh,
      fun n => ?_⟩
    have hn : ‖orbit (h, -s) n‖ = (s - a) ^ n * max h s := by
      rw [horb]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hh,
        abs_of_nonneg hs0]
      rw [abs_of_neg (by linarith : a - s < 0), neg_sub,
        ← mul_max_of_nonneg _ _ (pow_nonneg (by linarith) n)]
    rw [hn]
    exact ⟨(mul_comm _ _).le, (mul_comm _ _).le⟩
  -- Energy bounds below the stability limit.
  have hstab : h * ω < 2 → 0 < κ ∧ κ < 1 ∧ ∀ (z : ℝ × ℝ) (n : ℕ),
      κ * E z ≤ E (orbit z n) ∧ E (orbit z n) ≤ κ⁻¹ * E z := by
    intro h2
    have hpos := mul_pos hh hω
    have hκ0 : 0 < κ := by
      simp only [κ]
      nlinarith
    have hκ1 : κ < 1 := by
      simp only [κ]
      nlinarith
    have hlow : ∀ z, κ * E z ≤ I z / 2 := by
      intro z
      have hz : I z / 2 - κ * E z = (1 - κ) * z.2 ^ 2 / 2 := by
        simp only [I, E, c, PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy]
        ring
      have := mul_nonneg (sub_nonneg.mpr hκ1.le) (sq_nonneg z.2)
      linarith
    have hup : ∀ z, I z / 2 ≤ E z := by
      intro z
      have hz : E z - I z / 2 = (1 - κ) * (ω * z.1) ^ 2 / 2 := by
        simp only [I, E, c, PhyslibExt.Mechanics.HarmonicMechanics.oscillatorEnergy]
        ring
      have := mul_nonneg (sub_nonneg.mpr hκ1.le) (sq_nonneg (ω * z.1))
      linarith
    refine ⟨hκ0, hκ1, fun z n => ⟨?_, ?_⟩⟩
    · calc κ * E z ≤ I z / 2 := hlow z
        _ = I (orbit z n) / 2 := by rw [hIorbit]
        _ ≤ E (orbit z n) := hup _
    · rw [inv_mul_eq_div, le_div_iff₀ hκ0]
      have := hlow (orbit z n)
      rw [hIorbit] at this
      linarith [hup z]
  -- Bounded orbits exactly below the stability limit.
  have hbdd : (∀ z : ℝ × ℝ, Bornology.IsBounded (Set.range (orbit z))) ↔ h * ω < 2 := by
    constructor
    · intro hb
      rcases lt_or_ge (h * ω) 2 with hlt | hge
      · exact hlt
      exfalso
      rcases hge.eq_or_lt with heq | hgt
      · obtain ⟨z, A, B, hA, -, hz⟩ := hcrit heq.symm
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb z)
        obtain ⟨n, hn⟩ := exists_nat_gt (C / A)
        have h1 := (hz n).1
        have h2 := hC _ (Set.mem_range_self n)
        have h3 := (div_lt_iff₀ hA).mp hn
        linarith
      · obtain ⟨z, ρ, A, B, hρ, hA, -, hz⟩ := hunst hgt
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb z)
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / A) hρ
        have h1 := (hz n).1
        have h2 := hC _ (Set.mem_range_self n)
        have h3 := (div_lt_iff₀ hA).mp hn
        linarith
    · intro h2 z
      have hc0 : 0 < c := mul_pos (pow_pos hω 2) (hstab h2).1
      have hIz : 0 ≤ I z := add_nonneg (sq_nonneg _) (mul_nonneg hc0.le (sq_nonneg _))
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1 + I z + I z / c, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hIn := hIorbit z n
      have hw2 : (orbit z n).2 ^ 2 ≤ I z := by
        rw [← hIn]
        simp only [I]
        nlinarith [mul_nonneg hc0.le (sq_nonneg (orbit z n).1)]
      have hw1 : (orbit z n).1 ^ 2 ≤ I z / c := by
        rw [le_div_iff₀ hc0, ← hIn]
        simp only [I]
        nlinarith [sq_nonneg (orbit z n).2]
      have hIc : 0 ≤ I z / c := div_nonneg hIz hc0.le
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · nlinarith [abs_nonneg (orbit z n).1, sq_abs (orbit z n).1,
          sq_nonneg (|(orbit z n).1| - 1)]
      · nlinarith [abs_nonneg (orbit z n).2, sq_abs (orbit z n).2,
          sq_nonneg (|(orbit z n).2| - 1)]
  refine ⟨⟨fun z => ?_, ?_⟩, hI, hbdd, hcrit, hunst, hstab⟩
  · rw [hstep z]
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [M]
    rw [Matrix.det_fin_two_of]
    linear_combination hdet

end WantedExt.Physics
