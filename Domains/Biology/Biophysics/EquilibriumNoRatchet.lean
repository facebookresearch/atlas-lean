/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.OverdampedSmoluchowski
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Zero steady current at thermal equilibrium

`WantedExt.Biology.EquilibriumNoRatchetWanted.partitionFunction` and
`WantedExt.Biology.EquilibriumNoRatchetWanted.boltzmannDensity` define the partition function
and normalized Boltzmann density.

## Main results

- `WantedExt.Biology.EquilibriumNoRatchetWanted.equilibrium_no_ratchet`: for positive period,
  friction, Boltzmann constant and temperature, Einstein diffusivity, a `C²` periodic potential
  and a normalized `C¹` periodic density with constant current at zero force, the current
  vanishes, the partition function is positive and the density is Boltzmann. Rolle's theorem
  applied to the periodic product `exp(U / (kB T)) * P` of the integrating factor and the
  density, whose derivative is `-exp(U / (kB T)) * j / D`, gives zero current; the product
  is then constant, and normalization identifies the density.

Sources: H. Risken, *The Fokker–Planck Equation*, 2nd ed. (1989), Ch. 11, §11.2,
https://doi.org/10.1007/978-3-642-61544-3; F. Jülicher, A. Ajdari and J. Prost,
*Modeling molecular motors*, Reviews of Modern Physics 69(4) (1997), Sec. II,
https://doi.org/10.1103/RevModPhys.69.1269; P. Reimann, *Brownian motors: noisy transport far
from equilibrium*, Physics Reports 361 (2002), Sec. 2.4, Eqs. (2.31)–(2.33),
https://doi.org/10.1016/S0370-1573(01)00081-3.
-/

@[expose] public section

namespace WantedExt.Biology.EquilibriumNoRatchetWanted

open MeasureTheory
open WantedExt.Biology.OverdampedSmoluchowskiWanted

noncomputable def partitionFunction (L kB T : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ y in 0..L, Real.exp (-U y / (kB * T))

noncomputable def boltzmannDensity (L kB T : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-U x / (kB * T)) / partitionFunction L kB T U

/-- **Equilibrium no-ratchet theorem: zero steady current and Boltzmann density.**
For positive period `L`, friction `γ`, Boltzmann constant `kB` and temperature `T`, set
`D = kB T / γ`. For any `C²`, `L`-periodic potential `U` and zero external force, a `C¹`,
`L`-periodic normalized stationary density with spatially constant probability current `j`
has `j = 0`, a strictly positive partition function `Z = ∫₀ᴸ exp(-U(y)/(kB T)) dy > 0`,
and equals the periodic Boltzmann density `P(x) = exp(-U(x)/(kB T)) / Z`. The current is the
prerequisite `probabilityCurrent` evaluated on the time-independent extension `Q(x, t) = P(x)`
at `t = 1`. In particular, broken spatial inversion symmetry of `U` alone cannot generate
directed transport at thermal equilibrium. Sources: H. Risken, *The Fokker–Planck Equation*,
2nd ed. (1989), Ch. 11, §11.2, https://doi.org/10.1007/978-3-642-61544-3; F. Jülicher,
A. Ajdari and J. Prost, *Modeling molecular motors*, Reviews of Modern Physics 69(4) (1997),
Sec. II, https://doi.org/10.1103/RevModPhys.69.1269; P. Reimann, *Brownian motors: noisy
transport far from equilibrium*, Physics Reports 361 (2002), Sec. 2.4, Eqs. (2.31)–(2.33),
https://doi.org/10.1016/S0370-1573(01)00081-3. -/
public theorem equilibrium_no_ratchet (L γ kB T D : ℝ) (hL : 0 < L) (hγ : 0 < γ)
    (hkB : 0 < kB) (hT : 0 < T) (hD : D = kB * T / γ)
    (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U) (hperiod : Function.Periodic U L)
    (P : ℝ → ℝ) (hP1 : ContDiff ℝ 1 P)
    (hPperiod : Function.Periodic P L)
    (hnorm : (∫ x in 0..L, P x) = 1)
    (j : ℝ) (hstat : ∀ x, probabilityCurrent γ D 0 U (fun x _ => P x) x 1 = j) :
    j = 0 ∧ 0 < partitionFunction L kB T U ∧ ∀ x, P x = boltzmannDensity L kB T U x
    := by
  have ha : 0 < kB * T := mul_pos hkB hT
  have hDpos : 0 < D := hD ▸ div_pos ha hγ
  have hUd : Differentiable ℝ U := hU.differentiable (by decide)
  have hPd : Differentiable ℝ P := hP1.differentiable (by decide)
  let W : ℝ → ℝ := fun x => Real.exp (U x / (kB * T)) * P x
  have hWd : ∀ x, HasDerivAt W
      (Real.exp (U x / (kB * T)) * (deriv U x / (kB * T)) * P x +
        Real.exp (U x / (kB * T)) * deriv P x) x := by
    intro x
    exact (((hUd x).hasDerivAt.div_const (kB * T)).exp).mul (hPd x).hasDerivAt
  have hWc : Continuous W := by
    exact (Real.continuous_exp.comp (hU.continuous.div_const (kB * T))).mul hP1.continuous
  have hidentity : ∀ x, D * deriv W x = -Real.exp (U x / (kB * T)) * j := by
    intro x
    rw [(hWd x).deriv, ← hstat x]
    unfold probabilityCurrent
    rw [hD]
    simp only [sub_zero]
    field_simp
    ring
  have hWL : W L = W 0 := by
    dsimp [W]
    have hUL : U L = U 0 := by simpa using hperiod 0
    have hPL : P L = P 0 := by simpa using hPperiod 0
    rw [hUL, hPL]
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hL hWc.continuousOn hWL.symm
  have hj : j = 0 := by
    have hz : -Real.exp (U c / (kB * T)) * j = 0 := by
      rw [← hidentity c, hc, mul_zero]
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (Real.exp_ne_zero _))
  have hWzero : ∀ x, deriv W x = 0 := by
    intro x
    have hz : D * deriv W x = 0 := by rw [hidentity x, hj, mul_zero]
    exact (mul_eq_zero.mp hz).resolve_left hDpos.ne'
  have hconst : ∀ x, W x = W 0 :=
    fun x => is_const_of_deriv_eq_zero (fun y => (hWd y).differentiableAt) hWzero x 0
  have hweight : Continuous (fun x => Real.exp (-U x / (kB * T))) :=
    Real.continuous_exp.comp (hU.continuous.neg.div_const (kB * T))
  have hZ : 0 < partitionFunction L kB T U :=
    intervalIntegral.intervalIntegral_pos_of_pos (hweight.intervalIntegrable 0 L)
      (fun x => Real.exp_pos _) hL
  have hcancel : ∀ x, Real.exp (U x / (kB * T)) *
      Real.exp (-U x / (kB * T)) = 1 := by
    intro x
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  have hform : ∀ x, P x = W 0 * Real.exp (-U x / (kB * T)) := by
    intro x
    calc
      P x = W x * Real.exp (-U x / (kB * T)) := by
        dsimp [W]
        rw [mul_right_comm, hcancel, one_mul]
      _ = W 0 * Real.exp (-U x / (kB * T)) := by rw [hconst x]
  have hnormalized : W 0 * partitionFunction L kB T U = 1 := by
    rw [partitionFunction, ← intervalIntegral.integral_const_mul]
    simpa only [← hform] using hnorm
  refine ⟨hj, hZ, fun x => ?_⟩
  rw [boltzmannDensity, hform x]
  have hscale : W 0 = 1 / partitionFunction L kB T U :=
    (eq_div_iff hZ.ne').mpr hnormalized
  rw [hscale]
  ring

end WantedExt.Biology.EquilibriumNoRatchetWanted
