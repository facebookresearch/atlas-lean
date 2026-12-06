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

/-- Parameters of the two-compartment pump–leak model. Compartments `j = 0, 1` are A, B;
ions `i = 0, 1, 2` are sodium, potassium, chloride; pathways `k = 0, 1, 2` are eA, AB, eB.
`R`, `T`, `F` are the gas constant, the temperature and the Faraday constant; `bath i` is
the bath concentration `[i]_e`; `Y` and `zY` are the bath's impermeant-solute concentration
`[Y]_e` and valence; `O` is the bath osmolarity `O_e`; `X j` and `z j` are the fixed amount
and the valence of compartment `j`'s impermeant solute; `g i k` is the conductance of ion `i`
on pathway `k`; `ν k` is the water permeability of pathway `k`; `pumpRate j` is the
sodium–potassium pump rate `p_j` in compartment `j`. The bath potential is the reference zero. -/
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

/-- The osmolarity of compartment `j`: `Osm_j = c_{j,0} + c_{j,1} + c_{j,2} + X_j / w_j`, the sum
of its ion concentrations `c_{j,i}` and of its impermeant-solute concentration, where `w_j` is
its volume. -/
noncomputable def osmolarity (p : Parameters) (s : State) (j : Fin 2) : ℝ :=
  (∑ i, concentration s j i) + p.X j / volume s j

/-- A physical state: `w_j > 0` and `c_{j,i} > 0` for every compartment `j` and ion `i`, and
each compartment is electroneutral, `∑ᵢ zᵢ c_{j,i} + z_j X_j / w_j = 0`, where `zᵢ` is
`ionValence i` and `z_j`, `X_j` are the valence and the amount of the impermeant solute. -/
def Physical (p : Parameters) (s : State) : Prop :=
  (∀ j, 0 < volume s j) ∧ (∀ j i, 0 < concentration s j i) ∧
    ∀ j, (∑ i, ionValence i * concentration s j i) +
      p.z j * (p.X j / volume s j) = 0

/-- At least two of three pathway coefficients are strictly positive. -/
def TwoPositive (a : Fin 3 → ℝ) : Prop :=
  (0 < a 0 ∧ 0 < a 1) ∨ (0 < a 0 ∧ 0 < a 2) ∨ (0 < a 1 ∧ 0 < a 2)

/-- Assumption 1 (passive system): `p_j = 0` for both compartments, `g_{i,k} ≥ 0` for every
ion and pathway, for each ion `i` at least two of `g_{i,eA}, g_{i,AB}, g_{i,eB}` are positive
(`TwoPositive`), `ν_k ≥ 0` for every pathway, and at least two of `ν_eA, ν_AB, ν_eB` are
positive. -/
def Passive (p : Parameters) : Prop :=
  (∀ j, p.pumpRate j = 0) ∧ (∀ i k, 0 ≤ p.g i k) ∧
    (∀ i, TwoPositive (p.g i)) ∧ (∀ k, 0 ≤ p.ν k) ∧ TwoPositive p.ν

/-- The Nernst potential of ion `i` for a pathway from a side at concentration `c₁` to a side
at concentration `c₂`: `E = RT / (F zᵢ) · log (c₂ / c₁)`, with `zᵢ = ionValence i`. It is
the potential difference `V₁ − V₂` between the two sides at which the ion's flux
`ionFlux` vanishes. -/
noncomputable def nernst (p : Parameters) (i : Fin 3) (c₁ c₂ : ℝ) : ℝ :=
  p.R * p.T / (p.F * ionValence i) * Real.log (c₂ / c₁)

/-- The molar flux of ion `i` on pathway `k`, oriented from side 1 to side 2 (eA: bath to A,
AB: A to B, eB: bath to B): `J_{i,k} = g_{i,k} / (F zᵢ) · (V₁ − V₂ − E)`, where `c₁, V₁` and
`c₂, V₂` are the ion's concentration and the potential on sides 1 and 2, the bath has
potential `0`, and `E = nernst p i c₁ c₂`. -/
noncomputable def ionFlux (p : Parameters) (s : State) (i k : Fin 3) : ℝ :=
  let c₁ := if k = 1 then concentration s 0 i else p.bath i
  let c₂ := if k = 0 then concentration s 0 i else concentration s 1 i
  let V₁ := if k = 1 then potential s 0 else 0
  let V₂ := if k = 0 then potential s 0 else potential s 1
  p.g i k / (p.F * ionValence i) * (V₁ - V₂ - nernst p i c₁ c₂)

/-- The rate of change of the amount of ion `i` in compartment `j`: `J_{i,eA} − J_{i,AB}` in A
and `J_{i,eB} + J_{i,AB}` in B, plus the pump term: `−3 p_j` for sodium, `+2 p_j` for
potassium and `0` for chloride, with `J = ionFlux` and `p_j = pumpRate j`. -/
noncomputable def amountRate (p : Parameters) (s : State) (j : Fin 2) (i : Fin 3) : ℝ :=
  (if j = 0 then ionFlux p s i 0 - ionFlux p s i 1
    else ionFlux p s i 2 + ionFlux p s i 1) +
      (if i = 0 then -3 else if i = 1 then 2 else 0) * p.pumpRate j

/-- The rate of change of the volume of compartment `j`, with water flowing towards higher
osmolarity: `RT (ν_eA (Osm_A − O_e) + ν_AB (Osm_A − Osm_B))` for A and
`RT (ν_eB (Osm_B − O_e) + ν_AB (Osm_B − Osm_A))` for B, where `Osm_j = osmolarity p s j`. -/
noncomputable def volumeRate (p : Parameters) (s : State) (j : Fin 2) : ℝ :=
  p.R * p.T *
    (if j = 0 then
      p.ν 0 * (osmolarity p s 0 - p.O) +
        p.ν 1 * (osmolarity p s 0 - osmolarity p s 1)
    else
      p.ν 2 * (osmolarity p s 1 - p.O) +
        p.ν 1 * (osmolarity p s 1 - osmolarity p s 0))

/-- Compatible data: a physical state with zero net current in each compartment,
`∑ᵢ zᵢ · amountRate p s j i = 0` for `j = A, B`, the condition that the time derivative of
electroneutrality imposes. -/
def Compatible (p : Parameters) (s : State) : Prop :=
  Physical p s ∧ ∀ j, (∑ i, ionValence i * amountRate p s j i) = 0

/-- `s` solves the electroneutral pump–leak equations on `I`: it is continuous on `I` and, at
every `t ∈ I`, `s t` is compatible, `d w_j / dt = volumeRate p (s t) j` and
`d (w_j c_{j,i}) / dt = amountRate p (s t) j i` for every compartment `j` and ion `i`,
the derivatives taken within `I`. -/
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

/-- `C_eq² = [Cl]_e ([Na]_e + [K]_e)`, written without taking a square root. -/
noncomputable def ceqSq (p : Parameters) : ℝ := p.bath 2 * (p.bath 0 + p.bath 1)

/-- `ξ_j = (O_e − √(4 (1 − z_j²) C_eq² + z_j² O_e²)) / (1 − z_j²)` when `z_j² ≠ 1`, and
`ξ_j = (O_e² − 4 C_eq²) / (2 O_e)` when `z_j² = 1`, for compartment `j` with
impermeant-solute valence `z_j`. -/
noncomputable def xi (p : Parameters) (j : Fin 2) : ℝ :=
  if p.z j ^ 2 = 1 then (p.O ^ 2 - 4 * ceqSq p) / (2 * p.O)
  else (p.O - Real.sqrt (4 * (1 - p.z j ^ 2) * ceqSq p + p.z j ^ 2 * p.O ^ 2)) /
    (1 - p.z j ^ 2)

/-- `D_j = O_e + (z_j − 1) ξ_j`, the common denominator in the equilibrium concentration
formulas. -/
noncomputable def denominator (p : Parameters) (j : Fin 2) : ℝ :=
  p.O + (p.z j - 1) * xi p j

/-- Let `R, T, F > 0`, let the bath have positive ion concentrations `[i]_e` and
impermeant-solute concentration `Y > 0`, be electroneutral (`∑ᵢ zᵢ [i]_e + z_Y Y = 0`) and have
osmolarity `O_e = ∑ᵢ [i]_e + Y`, let `X_j > 0`, and assume Assumption 1 (`Passive`). Then
`4 C_eq² < O_e²` and `ξ_j > 0`, and there is an equilibrium, stable in the sense of `Stable`
(Lyapunov stability on the compatible states, with forward solutions near it), at which, for
`j = A, B` and `D_j = O_e + (z_j − 1) ξ_j`: `D_j > 0`, `X_j / w_j = ξ_j`, `[Cl]_j = D_j / 2`,
`[Na]_j = 2 [Na]_e [Cl]_e / D_j`, `[K]_j = 2 [K]_e [Cl]_e / D_j`, `w_j = X_j / ξ_j` and
`V_j = (RT / F) log (D_j / (2 [Cl]_e))`, potentials being measured from the bath's zero.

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
