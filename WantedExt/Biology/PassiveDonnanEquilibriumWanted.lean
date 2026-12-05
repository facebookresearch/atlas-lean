/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Passive Donnan equilibrium of the two-compartment pump–leak model -/

@[expose] public section

namespace WantedExt.Biology.PassiveDonnanEquilibriumWanted

open scoped BigOperators

/-- Compartments 0, 1 are A, B; ions 0, 1, 2 are sodium, potassium, chloride;
pathways 0, 1, 2 are eA, AB, eB. The bath potential is the reference zero.
The pump rate is the sodium–potassium pump rate in each compartment. -/
structure Parameters where
  R : ℝ
  T : ℝ
  F : ℝ
  bath : Fin 3 → ℝ
  Y : ℝ
  zY : ℝ
  O : ℝ
  X : Fin 2 → ℝ
  z : Fin 2 → ℝ
  g : Fin 3 → Fin 3 → ℝ
  ν : Fin 3 → ℝ
  pumpRate : Fin 2 → ℝ

/-- In each compartment the state records volume, ion concentrations, and potential.
Its distance is the standard finite-product distance. -/
abbrev State := Fin 2 → ℝ × (Fin 3 → ℝ) × ℝ

/-- Compartment volume. -/
def volume (s : State) (j : Fin 2) : ℝ := (s j).1

/-- Ion concentration. -/
def concentration (s : State) (j : Fin 2) (i : Fin 3) : ℝ := (s j).2.1 i

/-- Membrane potential relative to the bath. -/
def potential (s : State) (j : Fin 2) : ℝ := (s j).2.2

/-- Sodium and potassium have valence +1; chloride has valence −1. -/
def ionValence (i : Fin 3) : ℝ := if i = 2 then -1 else 1

/-- Compartment osmolarity, including the fixed impermeant solute. -/
noncomputable def osmolarity (p : Parameters) (s : State) (j : Fin 2) : ℝ :=
  (∑ i, concentration s j i) + p.X j / volume s j

/-- Positive volumes and concentrations, with electroneutrality in each compartment. -/
def Physical (p : Parameters) (s : State) : Prop :=
  (∀ j, 0 < volume s j) ∧ (∀ j i, 0 < concentration s j i) ∧
    ∀ j, (∑ i, ionValence i * concentration s j i) +
      p.z j * (p.X j / volume s j) = 0

/-- At least two of three pathway coefficients are strictly positive. -/
def TwoPositive (a : Fin 3 → ℝ) : Prop :=
  (0 < a 0 ∧ 0 < a 1) ∨ (0 < a 0 ∧ 0 < a 2) ∨ (0 < a 1 ∧ 0 < a 2)

/-- Assumption 1: zero pumps and nonnegative, connected ion and water pathways. -/
def Passive (p : Parameters) : Prop :=
  (∀ j, p.pumpRate j = 0) ∧ (∀ i k, 0 ≤ p.g i k) ∧
    (∀ i, TwoPositive (p.g i)) ∧ (∀ k, 0 ≤ p.ν k) ∧ TwoPositive p.ν

/-- Nernst potential for an oriented pathway from concentration c₁ to c₂.
Physical hypotheses restrict concentrations and thermodynamic constants to be positive. -/
noncomputable def nernst (p : Parameters) (i : Fin 3) (c₁ c₂ : ℝ) : ℝ :=
  p.R * p.T / (p.F * ionValence i) * Real.log (c₂ / c₁)

/-- Oriented molar ion flux: electrical current divided by the ion's charge. -/
noncomputable def ionFlux (p : Parameters) (s : State) (i k : Fin 3) : ℝ :=
  let c₁ := if k = 1 then concentration s 0 i else p.bath i
  let c₂ := if k = 0 then concentration s 0 i else concentration s 1 i
  let V₁ := if k = 1 then potential s 0 else 0
  let V₂ := if k = 0 then potential s 0 else potential s 1
  p.g i k / (p.F * ionValence i) * (V₁ - V₂ - nernst p i c₁ c₂)

/-- Net rate of ion amount, with pump stoichiometry −3 sodium, +2 potassium.
Pathway AB carries positive flux from A to B. -/
noncomputable def amountRate (p : Parameters) (s : State) (j : Fin 2) (i : Fin 3) : ℝ :=
  (if j = 0 then ionFlux p s i 0 - ionFlux p s i 1
    else ionFlux p s i 2 + ionFlux p s i 1) +
      (if i = 0 then -3 else if i = 1 then 2 else 0) * p.pumpRate j

/-- Water flows towards higher osmolarity. The positive factor RT can equivalently
be absorbed into the water permeabilities. -/
noncomputable def volumeRate (p : Parameters) (s : State) (j : Fin 2) : ℝ :=
  p.R * p.T *
    (if j = 0 then
      p.ν 0 * (osmolarity p s 0 - p.O) +
        p.ν 1 * (osmolarity p s 0 - osmolarity p s 1)
    else
      p.ν 2 * (osmolarity p s 1 - p.O) +
        p.ν 1 * (osmolarity p s 1 - osmolarity p s 0))

/-- Physical initial data with zero net current, as required by the time derivative
of electroneutrality. This algebraic constraint determines the membrane potentials. -/
def Compatible (p : Parameters) (s : State) : Prop :=
  Physical p s ∧ ∀ j, (∑ i, ionValence i * amountRate p s j i) = 0

/-- A continuous solution of the electroneutral pump–leak equations on I.
Ion amounts are volume times concentration; derivatives at endpoints are within I. -/
def IsSolutionOn (p : Parameters) (s : ℝ → State) (I : Set ℝ) : Prop :=
  ContinuousOn s I ∧ ∀ t ∈ I, Compatible p (s t) ∧
    (∀ j, HasDerivWithinAt (fun u => volume (s u) j)
      (volumeRate p (s t) j) I t) ∧
    ∀ j i, HasDerivWithinAt (fun u => volume (s u) j * concentration (s u) j i)
      (amountRate p (s t) j i) I t

/-- A physical equilibrium has zero water and ion-amount rates. -/
def IsEquilibrium (p : Parameters) (s : State) : Prop :=
  Physical p s ∧ (∀ j, volumeRate p s j = 0) ∧ ∀ j i, amountRate p s j i = 0

/-- Lyapunov stability relative to compatible physical data, including existence
of global forward solutions near the equilibrium. Every solution on a finite forward
interval stays close, so the stability clause does not presuppose global existence. -/
def Stable (p : Parameters) (sEq : State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    (∀ s₀ : State, Compatible p s₀ → dist s₀ sEq < δ →
      ∃ s : ℝ → State, s 0 = s₀ ∧ IsSolutionOn p s (Set.Ici 0)) ∧
    ∀ b : ℝ, 0 < b → ∀ s : ℝ → State,
      IsSolutionOn p s (Set.Icc 0 b) → dist (s 0) sEq < δ →
        ∀ t ∈ Set.Icc 0 b, dist (s t) sEq < ε

/-- The page's C_eq², without taking a square root. -/
noncomputable def ceqSq (p : Parameters) : ℝ := p.bath 2 * (p.bath 0 + p.bath 1)

/-- Equilibrium impermeant-solute concentration; the exceptional branch includes
both valences +1 and −1. -/
noncomputable def xi (p : Parameters) (j : Fin 2) : ℝ :=
  if p.z j ^ 2 = 1 then (p.O ^ 2 - 4 * ceqSq p) / (2 * p.O)
  else (p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) /
    (1 - p.z j ^ 2)

/-- The common denominator in the equilibrium concentration formulas. -/
noncomputable def denominator (p : Parameters) (j : Fin 2) : ℝ :=
  p.O + (p.z j - 1) * xi p j

/-- The passive two-compartment pump–leak system has a stable Donnan equilibrium
with impermeant-solute concentrations xi, the stated sodium, potassium, chloride,
volume and potential formulas, and 4 C_eq² < O_e². Stability is Lyapunov stability
on the electroneutral, current-balanced physical state space, with forward solution
existence near the equilibrium. The bath's osmolarity and electroneutrality are explicit.
Positive fixed solute amounts and positive R, T, F make the physical parameter
domain explicit; membrane potentials use bath potential zero.

Source: K. Tarrant, A. R. Kay, Z. Aminzare, "Stability and Robustness of a Generalized
Pump-Leak Model for Epithelial Vesicles", Bulletin of Mathematical Biology (2026),
Assumption 1, Lemma 1, Proposition 1 and Equations (9)–(17),
https://doi.org/10.1007/s11538-026-01683-7. -/
public theorem_wanted passive_donnan_equilibrium (p : Parameters)
    (hR : 0 < p.R) (hT : 0 < p.T) (hF : 0 < p.F)
    (hBath : ∀ i, 0 < p.bath i) (hY : 0 < p.Y)
    (hBathNeutral : (∑ i, ionValence i * p.bath i) + p.zY * p.Y = 0)
    (hOsmolarity : p.O = (∑ i, p.bath i) + p.Y)
    (hX : ∀ j, 0 < p.X j) (hPassive : Passive p) :
    4 * ceqSq p < p.O ^ 2 ∧ (∀ j, 0 < xi p j) ∧
      ∃ sEq : State, IsEquilibrium p sEq ∧ Stable p sEq ∧
        ∀ j : Fin 2,
          0 < denominator p j ∧
          p.X j / volume sEq j = xi p j ∧
          concentration sEq j 2 = denominator p j / 2 ∧
          concentration sEq j 0 = 2 * p.bath 0 * p.bath 2 / denominator p j ∧
          concentration sEq j 1 = 2 * p.bath 1 * p.bath 2 / denominator p j ∧
          volume sEq j = p.X j / xi p j ∧
          potential sEq j = p.R * p.T / p.F *
            Real.log (denominator p j / (2 * p.bath 2))

end WantedExt.Biology.PassiveDonnanEquilibriumWanted
