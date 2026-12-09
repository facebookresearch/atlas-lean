/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.OverdampedSmoluchowski
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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
public theorem_wanted equilibrium_no_ratchet (L γ kB T D : ℝ) (hL : 0 < L) (hγ : 0 < γ)
    (hkB : 0 < kB) (hT : 0 < T) (hD : D = kB * T / γ)
    (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U) (hperiod : Function.Periodic U L)
    (P : ℝ → ℝ) (hP1 : ContDiff ℝ 1 P)
    (hPperiod : Function.Periodic P L)
    (hnorm : (∫ x in 0..L, P x) = 1)
    (j : ℝ) (hstat : ∀ x, probabilityCurrent γ D 0 U (fun x _ => P x) x 1 = j) :
    j = 0 ∧ 0 < partitionFunction L kB T U ∧ ∀ x, P x = boltzmannDensity L kB T U x

end WantedExt.Biology.EquilibriumNoRatchetWanted
