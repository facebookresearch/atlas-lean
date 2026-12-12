/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-!
# The Sommerfeld free-electron Fermi sphere and density of states

For a non-interacting spin-`1/2` free-electron gas in three dimensions with parabolic dispersion
`ε(k) = ħ² |k|² / (2m)` and number density `n > 0`, the zero-temperature ground state fills the
ball of wavevectors of radius `k_F = (3π² n)^(1/3)`, the density of states per unit volume is
`g(E) = (2m/ħ²)^(3/2) √E / (2π²)` for `E > 0`, and `g(E_F) = m k_F / (π² ħ²) = 3n / (2 E_F)` with
ground-state kinetic energy density `(3/5) n E_F`.

## Main results

- `PhyslibExt.Physics.sommerfeld_fermiSphere` : the sphere count fixing `k_F`, the density of
  states as the derivative of the state count, its value at the Fermi energy and the
  ground-state kinetic energy density.

## References

* A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*,
  Zeitschrift für Physik 47, 1–32 (1928), https://doi.org/10.1007/BF01391052 (as cited on the
  page).
* N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (1976), Chapter 2 (as cited on the page).
* C. Kittel, *Introduction to Solid State Physics*, 8th ed. (2005), Chapter 6 (as cited on the
  page).
-/

namespace PhyslibExt.Physics

open MeasureTheory Real

/-- The number of wavevectors per unit volume, counting both spin states, in the ball of
radius `k ≥ 0`. -/
private lemma stateCount_eq (k : ℝ) (hk : 0 ≤ k) :
    2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) k)).toReal / (2 * π) ^ 3
      = k ^ 3 / (3 * π ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

private lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma rpow_five_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
    ← Real.sqrt_eq_rpow]
  norm_cast

/-- **The Sommerfeld free-electron Fermi sphere.** Let `ħ > 0`, the electron mass `m > 0` and
the conduction-electron number density `n > 0` be real numbers, for a non-interacting spin-`1/2`
free-electron gas in three dimensions with dispersion `ε(k) = ħ² |k|² / (2m)`, wavevectors
counted per unit volume in the thermodynamic limit of periodic box quantization, so that the
wavevectors in a region `R ⊆ ℝ³`, both spin states counted, number `2 vol(R) / (2π)³`. Put
`k_F = (3π² n)^(1/3)` (the real power of a positive number), `E_F = ħ² k_F² / (2m)`, let
`N(k) = 2 vol(B(0, k)) / (2π)³` be the number of states with wavevector of norm less than `k`,
where `B(0, k)` is the open ball of radius `k` in Euclidean `ℝ³` and `vol` is Lebesgue measure,
and let `g(E) = (2m/ħ²)^(3/2) √E / (2π²)` for `E > 0` and `g(E) = 0` for `E ≤ 0`. Then:

1. the ground state filling the ball of radius `k_F` holds the density `n`: `N(k_F) = n`, and
   `n = k_F³ / (3π²)`;
2. `g` is the density of states per unit volume: for every `E > 0`, the number
   `N(√(2mE) / ħ)` of states of energy less than `E` has derivative `g(E)` with respect to `E`,
   and `g(E) = 0` for `E ≤ 0`;
3. `g(E_F) = m k_F / (π² ħ²)` and `g(E_F) = 3n / (2 E_F)`;
4. the ground-state kinetic energy per unit volume is `∫₀^{E_F} E g(E) dE = (3/5) n E_F`.

The Fermi velocity `ħ k_F / m` and the Fermi temperature `E_F / k_B`, which the page names as
abbreviations with no further statement attached, are not introduced here.

Sources: A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*,
Zeitschrift für Physik 47, 1–32 (1928), https://doi.org/10.1007/BF01391052; N. W. Ashcroft and
N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 2,
Eqs. (2.21)–(2.64), pp. 35–46; C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley,
2005), Chapter 6, pp. 136–142 (all as cited on the page). -/
public theorem sommerfeld_fermiSphere (ħ m n : ℝ) (hħ : 0 < ħ) (hm : 0 < m) (hn : 0 < n) :
    let kF : ℝ := (3 * π ^ 2 * n) ^ (1 / 3 : ℝ)
    let EF : ℝ := ħ ^ 2 * kF ^ 2 / (2 * m)
    let N : ℝ → ℝ := fun k =>
      2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) k)).toReal / (2 * π) ^ 3
    let g : ℝ → ℝ := fun E =>
      if 0 < E then (2 * m / ħ ^ 2) ^ (3 / 2 : ℝ) * √E / (2 * π ^ 2) else 0
    N kF = n ∧ n = kF ^ 3 / (3 * π ^ 2) ∧
      (∀ E, 0 < E → HasDerivAt (fun E' => N (√(2 * m * E') / ħ)) (g E) E) ∧
      (∀ E, E ≤ 0 → g E = 0) ∧
      g EF = m * kF / (π ^ 2 * ħ ^ 2) ∧ g EF = 3 * n / (2 * EF) ∧
      ∫ E in (0 : ℝ)..EF, E * g E = 3 / 5 * n * EF := by
  intro kF EF N g
  have hπ : 0 < π := Real.pi_pos
  have hkF : 0 < kF := Real.rpow_pos_of_pos (by positivity) _
  have hkF3 : kF ^ 3 = 3 * π ^ 2 * n := by
    simp only [kF]
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hn' : n = kF ^ 3 / (3 * π ^ 2) := by
    rw [hkF3]; field_simp
  have hEF : 0 < EF := by positivity
  set C : ℝ := (2 * m / ħ ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2) with hC
  have hgpos : ∀ E, 0 < E → g E = C * √E := by
    intro E hE
    simp only [g, hE, ↓reduceIte, C]
    ring
  have hsqrt : √(2 * m / ħ ^ 2) = √(2 * m) / ħ := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hħ.le]
  have hgEF : g EF = m * kF / (π ^ 2 * ħ ^ 2) := by
    rw [hgpos EF hEF, hC, rpow_three_halves _ (by positivity)]
    have h1 : √EF = ħ * kF / √(2 * m) := by
      rw [show EF = (ħ * kF / √(2 * m)) ^ 2 by
        simp only [EF]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h1, hsqrt]
    have h3 : 0 < √(2 * m) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  refine ⟨?_, hn', ?_, ?_, hgEF, ?_, ?_⟩
  · simp only [N]
    rw [stateCount_eq _ hkF.le, ← hn']
  · intro E hE
    have hev : (fun E' => N (√(2 * m * E') / ħ)) =ᶠ[nhds E]
        fun E' => (2 * m / ħ ^ 2) ^ (3 / 2 : ℝ) / (3 * π ^ 2) * E' ^ (3 / 2 : ℝ) := by
      filter_upwards [lt_mem_nhds hE] with E' hE'
      simp only [N]
      rw [stateCount_eq _ (by positivity), rpow_three_halves _ (by positivity),
        rpow_three_halves _ hE'.le, hsqrt, Real.sqrt_mul (by positivity)]
      have h4 : (√(m * 2)) ^ 2 = m * 2 := Real.sq_sqrt (by positivity)
      have h5 : (√E') ^ 2 = E' := Real.sq_sqrt hE'.le
      field_simp
      ring_nf
      rw [h4, h5]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd := (Real.hasDerivAt_rpow_const (x := E) (p := (3 / 2 : ℝ)) (Or.inl hE.ne')).const_mul
      ((2 * m / ħ ^ 2) ^ (3 / 2 : ℝ) / (3 * π ^ 2))
    convert hd using 1
    rw [hgpos E hE, hC, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    field_simp
  · intro E hE
    simp only [g, not_lt.mpr hE, ↓reduceIte]
  · rw [hgEF]
    simp only [EF]
    rw [hn']
    field_simp
  · have hint : ∀ E ∈ Set.uIcc (0 : ℝ) EF, E * g E = C * E ^ (3 / 2 : ℝ) := by
      intro E hE
      rw [Set.uIcc_of_le hEF.le] at hE
      rcases hE.1.eq_or_lt with h0 | hpos
      · subst h0; simp
      · rw [hgpos E hpos, rpow_three_halves _ hpos.le]; ring
    rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, Real.zero_rpow (by norm_num),
      rpow_five_halves _ hEF.le]
    have hCs : C * √EF = 3 * n / (2 * EF) := by
      rw [← hgpos EF hEF, hgEF, hn']
      simp only [EF]
      field_simp
    calc C * ((EF ^ 2 * √EF - 0) / (5 / 2)) = (C * √EF) * EF ^ 2 * (2 / 5) := by ring
      _ = 3 / 5 * n * EF := by rw [hCs]; field_simp

end PhyslibExt.Physics
