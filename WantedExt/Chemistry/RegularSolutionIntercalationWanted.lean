/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Algebra.Order.Field
public import PhyslibExt.Chemistry.Thermodynamics.Entropy

/-! # Regular-solution model of an intercalation host -/

open Filter Set Topology

namespace WantedExt.Chemistry

/-- For a homogeneous host with equivalent sites, let `x ∈ [0, 1]` be the filling fraction,
`T > 0` the absolute temperature, `kB > 0` the per-site Boltzmann constant and `Ω : ℝ` the
mean-field interaction parameter. After removing a reference term linear in `x`, the free
energy per site is the interaction energy minus `T` times the ideal binary mixing entropy,
using `entropyOfMixing_binary` with `n = 1` and `R = kB`:
`g x = Ω * x * (1 - x) + kB * T * (x * log x + (1 - x) * log (1 - x))`.

The convention `0 * log 0 = 0` gives a continuous extension to `[0, 1]` with `g 0 = g 1 = 0`.
On `(0, 1)`, the chemical potential relative to its standard value is the derivative of `g`,
`μ x = Ω * (1 - 2 * x) + kB * T * log (x / (1 - x))`, equivalently
`Ω * (1 - 2 * x) + 2 * kB * T * artanh (2 * x - 1)`.
For `Ω = 0`, the interaction term vanishes and the ideal lattice gas has
`μ x = kB * T * log (a x)`, with activity `a x = x / (1 - x)` and activity coefficient
`γ x = 1 / (1 - x)` relative to `x`, so `a x = x * γ x`. As `x → 1⁻`, `γ x → +∞`.

The chemical potential has domain `(0, 1)`. The total functions `g`, `a` and `γ` are used
physically only on `[0, 1]` for `g` and `(0, 1)` for `a` and `γ`.

Sources: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014,
Lecture 11, Eqs. (1)–(3), and Lecture 8, Section 1, Eqs. (8)–(9);
*Theory of chemical kinetics and charge transfer based on nonequilibrium thermodynamics*,
Accounts of Chemical Research 46 (2013), 1144–1160, arXiv:1208.1587v5, Eqs. (59)–(60),
https://doi.org/10.1021/ar300145c. -/
public theorem_wanted regularSolution_intercalation (Ω kB T : ℝ)
    (_hkB : 0 < kB) (_hT : 0 < T) :
    let g : ℝ → ℝ := fun x => Ω * x * (1 - x) -
      T * _root_.Chemistry.Thermodynamics.entropyOfMixing 1 kB (![x, 1 - x] : Fin 2 → ℝ)
    let μ : Ioo (0 : ℝ) 1 → ℝ := fun x =>
      Ω * (1 - 2 * (x : ℝ)) + kB * T * Real.log ((x : ℝ) / (1 - (x : ℝ)))
    let a : ℝ → ℝ := fun x => x / (1 - x)
    let γ : ℝ → ℝ := fun x => 1 / (1 - x)
    (∀ x ∈ Icc (0 : ℝ) 1,
      g x = Ω * x * (1 - x) +
        kB * T * (x * Real.log x + (1 - x) * Real.log (1 - x))) ∧
    (0 : ℝ) * Real.log 0 = 0 ∧
    ContinuousOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 0 ∧
    (∀ x : Ioo (0 : ℝ) 1, HasDerivAt g (μ x) (x : ℝ) ∧
      μ x = Ω * (1 - 2 * (x : ℝ)) + 2 * kB * T * Real.artanh (2 * (x : ℝ) - 1)) ∧
    (Ω = 0 → ∀ x : Ioo (0 : ℝ) 1,
      g x = kB * T * ((x : ℝ) * Real.log x + (1 - (x : ℝ)) * Real.log (1 - (x : ℝ))) ∧
      μ x = kB * T * Real.log ((x : ℝ) / (1 - (x : ℝ))) ∧
      μ x = kB * T * Real.log (a x) ∧ a x = (x : ℝ) * γ x) ∧
    Tendsto γ (𝓝[<] (1 : ℝ)) atTop

end WantedExt.Chemistry
