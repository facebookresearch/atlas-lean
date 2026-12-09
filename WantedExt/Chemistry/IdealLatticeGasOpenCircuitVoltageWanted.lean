/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace WantedExt.Chemistry

open Set
open scoped ContDiff
open Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

/-- Equilibrium (Nernst) voltage of an ideal lattice-gas intercalation electrode:
`V(x) = V₀ - μ(x) / e`, with `μ` the relative chemical potential
(`RegularSolutionIntercalation.chemPot`) at `Ω = 0` and `V₀` the voltage at half filling
(activities of the other reactants held fixed). -/
noncomputable def nernstVoltage (V₀ k_B T e : ℝ) (x : ℝ) : ℝ :=
  V₀ - chemPot 0 k_B T x / e

/-- Fermi-function filling fraction: the site filling `x` at voltage `V`,
`x(V) = 1 / (1 + exp (e * (V - V₀) / (k_B * T)))`. -/
noncomputable def fermiFilling (V₀ k_B T e : ℝ) (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (e * (V - V₀) / (k_B * T)))

/-- **Open-circuit voltage of an ideal lattice-gas electrode.** Let the electrode's equilibrium
(Nernst) voltage be `V(x) = V₀ - μ(x) / e`, with `μ` the relative chemical potential of the
regular-solution intercalation model (`RegularSolutionIntercalation.chemPot`) at `Ω = 0` and
`V₀` the voltage at half filling (activities of the other reactants held fixed). For
`k_B > 0`, `T > 0` and `e > 0`:

On `(0, 1)`, `V(x) = V₀ - (k_B * T / e) * log (x / (1 - x))`. `V` is smooth
(`ContDiffOn ℝ ∞`), strictly decreasing, and a bijection `(0, 1) → ℝ`, with `V (1/2) = V₀`.
Its inverse is the Fermi function `x(V) = 1 / (1 + exp (e * (V - V₀) / (k_B * T)))`, which
equals `(1 / 2) * (1 - tanh (e * (V - V₀) / (2 * k_B * T)))`. `V` is antisymmetric about half
filling: `V (1 - x) - V₀ = -(V x - V₀)`.

Source: M. Z. Bazant, MIT 10.626, Spring 2014, Lecture 14, “Linear Sweep Voltammetry”,
section “Ideal Solution/Lattice Gas Model for Lithium Ion Intercalation”: the Nernst voltage
and its inversion in tanh form. [Lecture PDF](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/984202229edbf449848905003e62262a_MIT10_626_S14_Lec14_HW6.pdf).

Source: M. Z. Bazant, MIT 10.626, Spring 2014, Lecture 11, “Reconstitution Electrodes”,
§1.2, equations (2) and (4): relative chemical potential and open-circuit voltage.
[Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec11.pdf). -/
public theorem_wanted idealLatticeGas_openCircuitVoltage
    (V₀ k_B T e : ℝ) (hk : 0 < k_B) (hT : 0 < T) (he : 0 < e) :
    let V := nernstVoltage V₀ k_B T e
    let fill := fermiFilling V₀ k_B T e
    (∀ x ∈ Ioo (0 : ℝ) 1, V x = V₀ - (k_B * T / e) * Real.log (x / (1 - x))) ∧
    ContDiffOn ℝ ∞ V (Ioo 0 1) ∧
    StrictAntiOn V (Ioo 0 1) ∧
    BijOn V (Ioo 0 1) univ ∧
    V (1 / 2) = V₀ ∧
    (∀ U : ℝ, fill U = 1 / 2 * (1 - Real.tanh (e * (U - V₀) / (2 * k_B * T)))) ∧
    (∀ U : ℝ, fill U ∈ Ioo (0 : ℝ) 1 ∧ V (fill U) = U) ∧
    (∀ y ∈ Ioo (0 : ℝ) 1, fill (V y) = y) ∧
    (∀ y : ℝ, V (1 - y) - V₀ = -(V y - V₀))

end WantedExt.Chemistry
